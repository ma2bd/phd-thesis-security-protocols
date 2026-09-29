import Procedure.Main
import Procedure.Equations
import Procedure.Initial
import Procedure.Marking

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

/-! ## Derivations -/

section Derivations

variable [Kinds S] [DecidableEq (Sigma α)]

/-- One step of the procedure: a rule of Table 4.1 that produces a system, or a rule of
Table 4.2. `Fail` is left out — its target is `⊥`, not a system, and Proposition 4.12 says nothing
about it. -/
inductive XTrans (R : Rules S α) : XSystem S α ι → XSystem S α ι → Prop
  | /-- A pre-resolution rule. -/
    pre {Γ Γ' : XSystem S α ι} (h : XStep Γ (some Γ')) : XTrans R Γ Γ'
  | /-- A main rule. -/
    main {Γ Γ' : XSystem S α ι} (h : XMainStep R Γ Γ') : XTrans R Γ Γ'

/-- `Σ ⟹* Σ'`: a derivation, of any length and following no strategy. -/
abbrev XTransStar (R : Rules S α) : XSystem S α ι → XSystem S α ι → Prop :=
  Relation.ReflTransGen (XTrans R)

end Derivations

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
    (h : XSol E R true Y θ (xSubstSo (oneSubst X₂ (Term.var X₁))
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)))) :
    XSol E R true Y θ (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) := by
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
    (h : XSol E R true Y θ (xSubstSo (oneSubst X (.app f hf fun i => .var (Xs i)))
      (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (.app f hf fun i => .var (Xs i)) :: Γ₂))) :
    XSol E R true Y θ (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂) := by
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
    (h : XSol E R true Y θ
      (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)))) :
    XSol E R true Y θ (Γ₁ ++ XItem.ded X v :: Γ₂) := by
  obtain ⟨rc, lv, hrc, hsat, hlink⟩ := h
  have hMρ : M.subst (oneSubst X M) = M :=
    Term.subst_eq_self_of_eq_var fun p hp => oneSubst_of_ne _ _ _ fun hc => hXM (hc ▸ hp)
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
    (h : XSol E R true Y θ (xSubstFo μ (Γ' ++ xNorms (ι := ι) ρ))) :
    XSol E R true Y θ Γ := by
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
    (h : XSol E R true Y θ (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]))) :
    XSol E R true Y θ (Γ₁ ++ XItem.eq u v :: Γ₂) := by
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

/-! ## The invariant of Proposition 4.12

Definition 4.10 asks the rules and the equations of a system to be *correct with respect to* the
initial frame `Φ₀`: under every weak solution, each environment rule computes in `Φ₀λ` what it says,
and each equation is valid there. Proposition 4.12 carries that along a derivation together with the
soundness itself.

The thesis' second conclusion is that a weak solution `θ,λ` of a reachable system gives one of `Σ₀`,
"où `λ₀ = θ ⊎ λ|var¹(Σ₀)`". Here the records of `σ` keep the assignment fixed along the derivation,
so the invariant can be stated with the very same `λ` — and the `θ` half then follows once, at the
end, from Lemma 4.11(3), instead of being threaded through the induction. -/

section Invariant

variable {E : Rules S α}

/-- A first-order substitution does not touch the equations. -/
theorem mem_xSubstSo_of_substFo {μ rc : Subst S α α} {Θ : XSystem S α ι} {Zs : List (Sigma α)}
    {υ : S.Srt} {M N : Term S α υ} (h : XItem.eqn Zs M N ∈ xSubstSo rc (xSubstFo μ Θ)) :
    XItem.eqn Zs M N ∈ xSubstSo rc Θ := by
  obtain ⟨it, hit, heq⟩ := List.mem_map.mp h
  obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hit
  have hEqn : XItem.IsEqn it₀ := by
    cases it₀ with
    | eqn Zs' M' N' => trivial
    | _ => exact absurd heq (by simp [XItem.substSo, XItem.substFo])
  have hid : XItem.substFo μ it₀ = it₀ := by
    cases it₀ with
    | eqn Zs' M' N' => rfl
    | _ => exact absurd hEqn (by simp [XItem.IsEqn])
  rw [hid] at heq
  exact List.mem_map.mpr ⟨it₀, hit₀, heq⟩

/-- A frame contained in another is `=ᴱ`-equal to it. -/
theorem XFactsEqv.of_subset {F F' : Set (XFact S α ι)} (h : F ⊆ F') : XFactsEqv E F F' :=
  fun p hp => ⟨p.2.2, h hp, Val.Eqv.refl _⟩

/-- And `=ᴱ`-equality of frames composes. -/
theorem XFactsEqv.trans {F F' F'' : Set (XFact S α ι)} (h : XFactsEqv E F F')
    (h' : XFactsEqv E F' F'') : XFactsEqv E F F'' := by
  intro p hp
  obtain ⟨u, hu, heqv⟩ := h p hp
  obtain ⟨u', hu', heqv'⟩ := h' ⟨p.1, p.2.1, u⟩ hu
  exact ⟨u', hu', Val.Eqv.trans heqv heqv'⟩

/-- Replacing an item that offers no environment rule leaves the frame no bigger. -/
theorem xFacts_subset_of_replace {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    {Γ₁ Γ₂ : XSystem S α ι} {it it' : XItem S α ι} (h : XItem.fact rc lv it' = none) :
    xFacts rc lv (Γ₁ ++ it' :: Γ₂) ⊆ xFacts rc lv (Γ₁ ++ it :: Γ₂) := by
  intro F hF
  obtain ⟨j, hj, hfact⟩ := List.mem_map.mp hF
  rcases List.mem_append.mp hj with h1 | h1
  · exact List.mem_map.mpr ⟨j, List.mem_append.mpr (Or.inl h1), hfact⟩
  · rcases List.mem_cons.mp h1 with rfl | h1
    · rw [h] at hfact
      exact absurd hfact (by simp)
    · exact List.mem_map.mpr ⟨j, List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h1)), hfact⟩

/-- Replacing an item that publishes nothing by another such item leaves the parameters. -/
theorem xPars_eq_of_replace {Γ₁ Γ₂ : XSystem S α ι} {it it' : XItem S α ι}
    (h : XItem.par it = XItem.par it') :
    xPars (Γ₁ ++ it :: Γ₂) = xPars (Γ₁ ++ it' :: Γ₂) := by
  rw [show Γ₁ ++ it :: Γ₂ = Γ₁ ++ [it] ++ Γ₂ from by simp,
    show Γ₁ ++ it' :: Γ₂ = Γ₁ ++ [it'] ++ Γ₂ from by simp, xPars_append, xPars_append,
    xPars_append, xPars_append, xPars_eq_of_par_eq h]

/-- An item that publishes nothing does not add a parameter. -/
theorem xPars_cons_of_par_none {it : XItem S α ι} (h : XItem.par it = none)
    (Γ : XSystem S α ι) : xPars (it :: Γ) = xPars Γ := by
  rw [xPars_cons, xPars_eq_empty (Γ := [it]) (by simpa using h), Set.empty_union]

/-- And inserting a block that publishes nothing leaves them too. -/
theorem xPars_eq_of_insert {Γ₁ Δ Γ₂ : XSystem S α ι} (h : xPars Δ = ∅) :
    xPars (Γ₁ ++ Δ ++ Γ₂) = xPars (Γ₁ ++ Γ₂) := by
  rw [xPars_append, xPars_append, xPars_append, h, Set.union_empty]

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α} {Γ₀ : CSystem S α ι}
  {Γ Γ' : XSystem S α ι}

/-- **Definition 4.10**: the rules and the equations of `Γ` are correct with respect to the initial
frame of `Γ₀`. -/
def XPhiOk (E R : Rules S α) (Γ₀ : CSystem S α ι) (Γ : XSystem S α ι) : Prop :=
  ∀ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ), RcOk rc Γ →
    XSatBy E R true rc lv Γ →
      (∀ F ∈ xFacts rc lv Γ, Val.Eqv E (xEval (ofCSystem Γ₀) lv F.2.1) F.2.2) ∧
      ∀ (Zs : List (Sigma α)) (υ : S.Srt) (M N : Term S α υ), XItem.eqn Zs M N ∈ xSubstSo rc Γ →
        Val.Eqv E (xEval (ofCSystem Γ₀) lv M) (xEval (ofCSystem Γ₀) lv N)

/-- What Proposition 4.12 carries along a derivation. -/
structure XReach (E R : Rules S α) (Γ₀ : CSystem S α ι) (Γ : XSystem S α ι) : Prop where
  /-- The rules and the equations are `Φ₀`-correct. -/
  phiOk : XPhiOk E R Γ₀ Γ
  /-- And every weak solution is one of the initial system, with the same assignment. -/
  sound : ∀ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ), RcOk rc Γ →
    XSatBy E R true rc lv Γ → XSatBy E R true rc lv (ofCSystem Γ₀)

/-- The four obligations a rule has to meet for the invariant to survive it. -/
theorem XReach.step (hreach : XReach E R Γ₀ Γ)
    (hsound : ∀ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ), RcOk rc Γ' →
      XSatBy E R true rc lv Γ' → XSatBy E R true rc lv Γ)
    (hrcOk : ∀ rc : Subst S α α, RcOk rc Γ' → RcOk rc Γ)
    (hfacts : ∀ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ), RcOk rc Γ' →
      XSatBy E R true rc lv Γ' → XFactsEqv E (xFacts rc lv Γ') (xFacts rc lv Γ))
    (heqns : ∀ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ), RcOk rc Γ' →
      XSatBy E R true rc lv Γ' → ∀ (Zs : List (Sigma α)) (υ : S.Srt) (M N : Term S α υ),
        XItem.eqn Zs M N ∈ xSubstSo rc Γ' →
          Val.Eqv E (xEval (ofCSystem Γ₀) lv M) (xEval (ofCSystem Γ₀) lv N)) :
    XReach E R Γ₀ Γ' where
  phiOk := by
    intro rc lv hrc hsat
    refine ⟨fun F hF => ?_, heqns rc lv hrc hsat⟩
    obtain ⟨hfa, -⟩ := hreach.phiOk rc lv (hrcOk rc hrc) (hsound rc lv hrc hsat)
    obtain ⟨u, hu, heqv⟩ := hfacts rc lv hrc hsat F hF
    exact Val.Eqv.trans (hfa ⟨F.1, F.2.1, u⟩ hu) (Val.Eqv.symm heqv)
  sound := fun rc lv hrc hsat =>
    hreach.sound rc lv (hrcOk rc hrc) (hsound rc lv hrc hsat)

/-- The equations of the new system are valid where the old one's are, as soon as every equation of
`Σ'λ` is one of `Σλ`. -/
theorem xEqns_of_mem (hreach : XReach E R Γ₀ Γ)
    (hsound : ∀ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ), RcOk rc Γ' →
      XSatBy E R true rc lv Γ' → XSatBy E R true rc lv Γ)
    (hrcOk : ∀ rc : Subst S α α, RcOk rc Γ' → RcOk rc Γ)
    (hmem : ∀ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ), RcOk rc Γ' →
      XSatBy E R true rc lv Γ' → ∀ (Zs : List (Sigma α)) (υ : S.Srt) (M N : Term S α υ),
        XItem.eqn Zs M N ∈ xSubstSo rc Γ' → XItem.eqn Zs M N ∈ xSubstSo rc Γ)
    (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (hrc : RcOk rc Γ')
    (hsat : XSatBy E R true rc lv Γ') (Zs : List (Sigma α)) (υ : S.Srt) (M N : Term S α υ)
    (hmemE : XItem.eqn Zs M N ∈ xSubstSo rc Γ') :
    Val.Eqv E (xEval (ofCSystem Γ₀) lv M) (xEval (ofCSystem Γ₀) lv N) := by
  obtain ⟨-, hfb⟩ := hreach.phiOk rc lv (hrcOk rc hrc) (hsound rc lv hrc hsat)
  exact hfb Zs υ M N (hmem rc lv hrc hsat Zs υ M N hmemE)

/-- **The initial system meets the invariant.** Its only environment rules are the frame's, which
computes in itself what it says, and it has no equation. -/
theorem xReach_ofCSystem (hwf : SysWF Γ₀) : XReach E R Γ₀ (ofCSystem Γ₀) where
  phiOk := by
    intro rc lv _ _
    refine ⟨fun F hF => ?_, fun Zs υ M N hmem => ?_⟩
    · obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hF
      obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hit
      cases it₀ with
      | pub w t =>
        have hf : some (⟨_, (Term.var w, Val.isubst lv t)⟩ : XFact S α ι) = some F := hfact
        cases Option.some.inj hf
        have hmem : XItem.pub w t ∈ ofCSystem Γ₀ := List.mem_map.mpr ⟨_, hit₀, rfl⟩
        rw [xEval, dsubst_var, xFrame_pub (xFrameFun_ofCSystem hwf) hmem]
        exact Val.Eqv.refl _
      | _ => exact absurd hfact (by simp [ofItem, XItem.fact])
    · obtain ⟨it, hit, heq⟩ := List.mem_map.mp hmem
      cases it with
      | eqn Zs' M' N' => exact absurd hit (noEqn_ofCSystem Γ₀ Zs' _ M' N')
      | _ => exact absurd heq (by simp [XItem.substSo])
  sound := fun _ _ _ hsat => hsat

end Invariant

/-! ## The invariant survives each rule

For the five rules that add no equation, the equations of the new system are the old ones and the
frames agree up to `=ᴱ` — which for the three that unify is exactly what their records say. -/

section Steps2

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {Γ₀ : CSystem S α ι}

/-- **Coalesce preserves the invariant.** -/
theorem xReach_coalesce {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ} {t : Val S α ι τ}
    (hne : (⟨τ, X₁⟩ : Sigma α) ≠ ⟨τ, X₂⟩)
    (hreach : XReach E R Γ₀ (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))) :
    XReach E R Γ₀ (xSubstSo (oneSubst X₂ (Term.var X₁))
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) := by
  have hS0 : Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)
      = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃ := by simp
  have hS1 : Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)
      = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.ded X₂ t :: Γ₃ := by simp
  have hMρ : (Term.var X₁).subst (oneSubst X₂ (Term.var X₁)) = Term.var X₁ := by
    rw [Term.subst_var, oneSubst_of_ne _ _ _ hne]
  have hrcOk : ∀ rc : Subst S α α, RcOk rc (xSubstSo (oneSubst X₂ (Term.var X₁))
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) →
      RcOk rc (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) := fun rc hrc =>
    RcOk.mono (by
      rw [xPars_substSo, hS0, hS1]
      exact (xPars_eq_of_replace (it := XItem.ded X₂ t)
        (it' := XItem.solSo X₂ (Term.var X₁)) rfl).subset) hrc
  have hmem : ∀ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ),
      RcOk rc (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) →
      XSatBy E R true rc lv (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) →
      ∀ (Zs : List (Sigma α)) (υ : S.Srt) (M N : Term S α υ),
        XItem.eqn Zs M N ∈ xSubstSo rc (xSubstSo (oneSubst X₂ (Term.var X₁))
          (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) →
        XItem.eqn Zs M N ∈ xSubstSo rc (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) := by
    intro rc lv _ hsat Zs υ M N hmemE
    have hX : rc τ X₂ = (Term.var X₁).subst rc := solSo_rc hMρ (by rw [← hS0]; exact hsat)
    rw [xSubstSo_substSo (soClosed_oneSubst hX)] at hmemE
    obtain ⟨it₀, hit₀, heq⟩ := List.mem_map.mp hmemE
    refine List.mem_map.mpr ⟨it₀, ?_, heq⟩
    have hEqn : XItem.IsEqn it₀ := by
      cases it₀ with
      | eqn Zs' M' N' => trivial
      | _ => exact absurd heq (by simp [XItem.substSo])
    rcases List.mem_append.mp hit₀ with h1 | h1
    · exact List.mem_append.mpr (Or.inl h1)
    · rcases List.mem_cons.mp h1 with rfl | h1
      · exact List.mem_append.mpr (Or.inr (List.mem_cons_self ..))
      · rcases List.mem_append.mp h1 with h2 | h2
        · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _
            (List.mem_append.mpr (Or.inl h2))))
        · rcases List.mem_cons.mp h2 with rfl | h2
          · exact absurd hEqn (by simp [XItem.IsEqn])
          · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _
              (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h2)))))
  refine hreach.step (fun rc lv _ hsat => coalesce_sound hne hsat) hrcOk (fun rc lv _ hsat => ?_)
    (xEqns_of_mem hreach (fun rc lv _ hsat => coalesce_sound hne hsat) hrcOk hmem)
  have hX : rc τ X₂ = (Term.var X₁).subst rc := solSo_rc hMρ (by rw [← hS0]; exact hsat)
  rw [xFacts_substSo (soClosed_oneSubst hX), hS0, hS1]
  exact XFactsEqv.of_subset (xFacts_subset_of_replace (by simp [XItem.fact]))

/-- **Imitate preserves the invariant.** -/
theorem xReach_imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} (hpub : Kinds.Pub f) {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hXs : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ≠ ⟨τ, X⟩)
    (hreach : XReach E R Γ₀ (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂)) :
    XReach E R Γ₀ (xSubstSo (oneSubst X (.app f hf fun i => .var (Xs i)))
      (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (.app f hf fun i => .var (Xs i)) :: Γ₂)) := by
  set M : Term S α τ := .app f hf fun i => .var (Xs i) with hM
  set D : XSystem S α ι := List.ofFn fun i => XItem.ded (Xs i) (ts i) with hD
  have hMρ : M.subst (oneSubst X M) = M := by
    rw [hM, Term.subst_app]
    exact congrArg _ (funext fun i => by
      rw [Term.subst_var, oneSubst_of_ne _ _ _ (hXs i)])
  have hsound : ∀ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ),
      RcOk rc (xSubstSo (oneSubst X M) (Γ₁ ++ D ++ XItem.solSo X M :: Γ₂)) →
      XSatBy E R true rc lv (xSubstSo (oneSubst X M) (Γ₁ ++ D ++ XItem.solSo X M :: Γ₂)) →
      XSatBy E R true rc lv (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂) :=
    fun rc lv _ hsat => imitate_sound hpub hXs hsat
  have hrcOk : ∀ rc : Subst S α α,
      RcOk rc (xSubstSo (oneSubst X M) (Γ₁ ++ D ++ XItem.solSo X M :: Γ₂)) →
      RcOk rc (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂) := by
    intro rc hrc
    refine RcOk.mono ?_ hrc
    rw [xPars_substSo, xPars_eq_of_insert (by rw [hD]; exact xPars_ofFn_ded Xs ts),
      xPars_eq_of_replace (it := XItem.solSo X M)
        (it' := XItem.ded X (fun j => Term.app f hf fun i => ts i j)) rfl]
  refine hreach.step hsound hrcOk (fun rc lv _ hsat => ?_)
    (xEqns_of_mem hreach hsound hrcOk fun rc lv _ hsat Zs υ M' N hmemE => ?_)
  · rw [xFacts_substSo (soClosed_oneSubst (solSo_rc hMρ hsat))]
    refine XFactsEqv.of_subset fun F hF => ?_
    obtain ⟨j, hj, hfact⟩ := List.mem_map.mp hF
    refine List.mem_map.mpr ⟨j, ?_, hfact⟩
    rcases List.mem_append.mp hj with h1 | h1
    · rcases List.mem_append.mp h1 with h2 | h2
      · exact List.mem_append.mpr (Or.inl h2)
      · rw [hD] at h2
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h2
        exact absurd hfact (by simp [XItem.fact])
    · rcases List.mem_cons.mp h1 with rfl | h1
      · exact absurd hfact (by simp [XItem.fact])
      · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h1))
  · rw [xSubstSo_substSo (soClosed_oneSubst (solSo_rc hMρ hsat))] at hmemE
    obtain ⟨it₀, hit₀, heq⟩ := List.mem_map.mp hmemE
    refine List.mem_map.mpr ⟨it₀, ?_, heq⟩
    have hEqn : XItem.IsEqn it₀ := by
      cases it₀ with
      | eqn Zs' M'' N'' => trivial
      | _ => exact absurd heq (by simp [XItem.substSo])
    rcases List.mem_append.mp hit₀ with h1 | h1
    · rcases List.mem_append.mp h1 with h2 | h2
      · exact List.mem_append.mpr (Or.inl h2)
      · rw [hD] at h2
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h2
        exact absurd hEqn (by simp [XItem.IsEqn])
    · rcases List.mem_cons.mp h1 with rfl | h1
      · exact absurd hEqn (by simp [XItem.IsEqn])
      · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h1))

/-- **Project preserves the invariant.** -/
theorem xReach_project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {t v : Val S α ι τ}
    {M : Term S α τ} {μ : Subst S α α} {xs : List (Sigma α)}
    (hrule : XRule (Γ₁ ++ XItem.solSo X M :: Γ₂) M t) (hleg : XRecipeOpen Γ₁ M)
    (hXM : (⟨τ, X⟩ : Sigma α) ∉ M.varFinset)
    (hunif : Val.isubst (diag μ) t = Val.isubst (diag μ) v)
    (hμ : FoOk μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = .var p.2)
    (hreach : XReach E R Γ₀ (Γ₁ ++ XItem.ded X v :: Γ₂)) :
    XReach E R Γ₀ (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
      xRecordsFo xs μ) := by
  have hMρ : M.subst (oneSubst X M) = M :=
    Term.subst_eq_self_of_eq_var fun p hp => oneSubst_of_ne _ _ _ fun hc => hXM (hc ▸ hp)
  have hrcOk : ∀ rc : Subst S α α,
      RcOk rc (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
        xRecordsFo xs μ) → RcOk rc (Γ₁ ++ XItem.ded X v :: Γ₂) := by
    intro rc hrc
    have hp : xPars (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
        xRecordsFo xs μ) = xPars (Γ₁ ++ XItem.ded X v :: Γ₂) := by
      rw [xPars_append, xPars_xRecordsFo, Set.union_empty, xPars_substFo, xPars_substSo,
        xPars_eq_of_replace (it := XItem.solSo X M) (it' := XItem.ded X v) rfl]
    exact RcOk.mono hp.symm.subset hrc
  have hsound : ∀ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ),
      RcOk rc (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
        xRecordsFo xs μ) →
      XSatBy E R true rc lv (xSubstFo μ (xSubstSo (oneSubst X M)
        (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++ xRecordsFo xs μ) →
      XSatBy E R true rc lv (Γ₁ ++ XItem.ded X v :: Γ₂) :=
    fun rc lv hrc hsat =>
      project_sound_records hrule hleg hXM hunif hμ (hrcOk rc hrc) hsupp hsat
  refine hreach.step hsound hrcOk (fun rc lv _ hsat => ?_)
    (xEqns_of_mem hreach hsound hrcOk fun rc lv _ hsat Zs υ M' N hmemE => ?_)
  · have hlv : ∀ (τ' : S.Srt) (x : α τ'), Val.Eqv E (compFo μ lv τ' x) (lv τ' x) :=
      eqv_compFo_of_records hsupp hsat
    have hX : rc τ X = M.subst rc := solSo_rc hMρ ((XSatBy_substFo hμ).mp
      (XSatBy.erase_tail xPars_xRecordsFo xFacts_xRecordsFo hsat))
    rw [xFacts_append, xFacts_xRecordsFo, Set.union_empty, xFacts_substFo,
      xFacts_substSo (soClosed_oneSubst hX)]
    exact (xFactsEqv_of_eqv hlv _).trans
      (XFactsEqv.of_subset (xFacts_subset_of_replace (by simp [XItem.fact])))
  · have hX : rc τ X = M.subst rc := solSo_rc hMρ ((XSatBy_substFo hμ).mp
      (XSatBy.erase_tail xPars_xRecordsFo xFacts_xRecordsFo hsat))
    rw [xSubstSo, List.map_append] at hmemE
    rcases List.mem_append.mp hmemE with h1 | h1
    · have h2 : XItem.eqn Zs M' N ∈ xSubstSo rc (xSubstSo (oneSubst X M)
          (Γ₁ ++ XItem.solSo X M :: Γ₂)) := mem_xSubstSo_of_substFo h1
      rw [xSubstSo_substSo (soClosed_oneSubst hX)] at h2
      obtain ⟨it₀, hit₀, heq⟩ := List.mem_map.mp h2
      refine List.mem_map.mpr ⟨it₀, ?_, heq⟩
      have hEqn : XItem.IsEqn it₀ := by
        cases it₀ with
        | eqn Zs' M'' N'' => trivial
        | _ => exact absurd heq (by simp [XItem.substSo])
      rcases List.mem_append.mp hit₀ with h3 | h3
      · exact List.mem_append.mpr (Or.inl h3)
      · rcases List.mem_cons.mp h3 with rfl | h3
        · exact absurd hEqn (by simp [XItem.IsEqn])
        · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h3))
    · obtain ⟨it₀, hit₀, heq⟩ := List.mem_map.mp h1
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hit₀
      exact absurd heq (by simp [XItem.substSo])

/-- **Constrain preserves the invariant.** -/
theorem xReach_constrain {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {u v : Val S α ι τ}
    {μ : Subst S α α} {xs : List (Sigma α)}
    (hunif : Val.isubst (diag μ) u = Val.isubst (diag μ) v)
    (hμ : FoOk μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = .var p.2)
    (hreach : XReach E R Γ₀ (Γ₁ ++ XItem.eq u v :: Γ₂)) :
    XReach E R Γ₀ (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) := by
  have hrcOk : ∀ rc : Subst S α α,
      RcOk rc (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) →
      RcOk rc (Γ₁ ++ XItem.eq u v :: Γ₂) := by
    intro rc hrc
    have hp : xPars (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ)
        = xPars (Γ₁ ++ XItem.eq u v :: Γ₂) := by
      rw [xPars_append, xPars_xRecordsFo, Set.union_empty, xPars_substFo, xPars_append,
        xPars_append, xPars_cons_of_par_none rfl, xPars_nil, Set.union_empty,
        xPars_append, xPars_cons_of_par_none rfl]
    exact RcOk.mono hp.symm.subset hrc
  have hsound : ∀ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ),
      RcOk rc (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) →
      XSatBy E R true rc lv (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) →
      XSatBy E R true rc lv (Γ₁ ++ XItem.eq u v :: Γ₂) :=
    fun rc lv _ hsat => constrain_sound_records hunif hμ hsupp hsat
  have hitems : ∀ it ∈ Γ₁ ++ Γ₂ ++ [XItem.norm u], it ≠ XItem.norm u →
      it ∈ Γ₁ ++ XItem.eq u v :: Γ₂ := by
    intro it hit hne
    rcases List.mem_append.mp hit with h1 | h1
    · rcases List.mem_append.mp h1 with h2 | h2
      · exact List.mem_append.mpr (Or.inl h2)
      · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h2))
    · exact absurd (List.mem_singleton.mp h1) hne
  refine hreach.step hsound hrcOk (fun rc lv _ hsat => ?_)
    (xEqns_of_mem hreach hsound hrcOk fun rc lv _ hsat Zs υ M' N hmemE => ?_)
  · have hlv : ∀ (τ' : S.Srt) (x : α τ'), Val.Eqv E (compFo μ lv τ' x) (lv τ' x) :=
      eqv_compFo_of_records hsupp hsat
    rw [xFacts_append, xFacts_xRecordsFo, Set.union_empty, xFacts_substFo]
    refine (xFactsEqv_of_eqv hlv _).trans (XFactsEqv.of_subset fun F hF => ?_)
    obtain ⟨j, hj, hfact⟩ := List.mem_map.mp hF
    refine List.mem_map.mpr ⟨j, hitems j hj fun hc => ?_, hfact⟩
    rw [hc] at hfact
    exact absurd hfact (by simp [XItem.fact])
  · rw [xSubstSo, List.map_append] at hmemE
    rcases List.mem_append.mp hmemE with h1 | h1
    · have h2 : XItem.eqn Zs M' N ∈ xSubstSo rc (Γ₁ ++ Γ₂ ++ [XItem.norm u]) :=
        mem_xSubstSo_of_substFo h1
      obtain ⟨it₀, hit₀, heq⟩ := List.mem_map.mp h2
      refine List.mem_map.mpr ⟨it₀, hitems it₀ hit₀ fun hc => ?_, heq⟩
      rw [hc] at heq
      exact absurd heq (by simp [XItem.substSo])
    · obtain ⟨it₀, hit₀, heq⟩ := List.mem_map.mp h1
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hit₀
      exact absurd heq (by simp [XItem.substSo])

/-- **Narrowing preserves the invariant.** Its replacement changes the values of the environment
rules only up to `=ᴱ`, and the frame of the initial system is read under the same assignment,
because the records say the unifier does not move it. -/
theorem xReach_narrowing {Γ Γ' : XSystem S α ι} {ρ : ElemRepl S α}
    {l : Term S α (S.resSort ρ.head)} {μ : Subst S α α} {xs : List (Sigma α)}
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs)
    (hR : (⟨S.resSort ρ.head, l, ρ.target⟩ : Rule S α) ∈ R)
    (hunif : (Term.app ρ.head rfl ρ.args).subst μ = l.subst μ)
    (hnar : List.Forall₂ (XItem.Narrows ρ) Γ Γ') (hμ : FoOk μ (Γ' ++ xNorms ρ))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = .var p.2)
    (hreach : XReach E R Γ₀ Γ) :
    XReach E R Γ₀ (xSubstFo μ (Γ' ++ xNorms (ι := ι) ρ) ++ xRecordsFo xs μ) := by
  have hsound : ∀ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ),
      RcOk rc (xSubstFo μ (Γ' ++ xNorms (ι := ι) ρ) ++ xRecordsFo xs μ) →
      XSatBy E R true rc lv (xSubstFo μ (Γ' ++ xNorms (ι := ι) ρ) ++ xRecordsFo xs μ) →
      XSatBy E R true rc lv Γ :=
    fun rc lv _ hsat => narrowing_sound_records hRE hR hunif hnar hμ hsupp hsat
  have hrcOk : ∀ rc : Subst S α α,
      RcOk rc (xSubstFo μ (Γ' ++ xNorms (ι := ι) ρ) ++ xRecordsFo xs μ) → RcOk rc Γ := by
    intro rc hrc
    refine RcOk.mono (le_trans (xPars_subset_of_pub fun υ w tw hw =>
      forall₂_narrows_pub hnar υ w tw hw) ?_) hrc
    rw [xPars_append, xPars_xRecordsFo, Set.union_empty, xPars_substFo, xPars_append,
      xPars_xNorms, Set.union_empty]
  refine hreach.step hsound hrcOk (fun rc lv _ hsat => ?_)
    (xEqns_of_mem hreach hsound hrcOk fun rc lv _ hsat Zs υ M' N hmemE => ?_)
  · have hlv : ∀ (τ' : S.Srt) (x : α τ'), Val.Eqv E (compFo μ lv τ' x) (lv τ' x) :=
      eqv_compFo_of_records hsupp hsat
    have hkeyc : Val.Eqv E (dsubst (compFo μ lv) (Term.app ρ.head rfl ρ.args))
        (dsubst (compFo μ lv) ρ.target) := by
      rw [dsubst_compFo, dsubst_compFo, hunif]
      exact fun i => conv_subst (conv_of_step_sound hRE (Step.rule μ hR)) _
    have hkey : Val.Eqv E (dsubst lv (Term.app ρ.head rfl ρ.args)) (dsubst lv ρ.target) :=
      Val.Eqv.trans (Val.eqv_dsubst fun p _ => Val.Eqv.symm (hlv p.1 p.2))
        (Val.Eqv.trans hkeyc (Val.eqv_dsubst fun p _ => hlv p.1 p.2))
    rw [xFacts_append, xFacts_xRecordsFo, Set.union_empty, xFacts_substFo, xFacts_append,
      xFacts_xNorms, Set.union_empty]
    exact (xFactsEqv_of_eqv hlv _).trans (xFactsEqv_of_forall₂
      (forall₂_eqvVals_symm (hnar.imp fun _ _ hit => hit.eqvVals hkey)))
  · rw [xSubstSo, List.map_append] at hmemE
    rcases List.mem_append.mp hmemE with h1 | h1
    · have h2 : XItem.eqn Zs M' N ∈ xSubstSo rc (Γ' ++ xNorms (ι := ι) ρ) :=
        mem_xSubstSo_of_substFo h1
      obtain ⟨it₀, hit₀, heq⟩ := List.mem_map.mp h2
      have hEqn : XItem.IsEqn it₀ := by
        cases it₀ with
        | eqn Zs' M'' N'' => trivial
        | _ => exact absurd heq (by simp [XItem.substSo])
      rcases List.mem_append.mp hit₀ with h3 | h3
      · exact List.mem_map.mpr ⟨it₀, forall₂_narrows_eqn hnar it₀ h3 hEqn, heq⟩
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h3
        exact absurd hEqn (by simp [XItem.IsEqn])
    · obtain ⟨it₀, hit₀, heq⟩ := List.mem_map.mp h1
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hit₀
      exact absurd heq (by simp [XItem.substSo])

/-! ## The two rules that add an equation

`Relate` and `Discard` are the rules whose soundness the thesis says cannot rest on the local
argument. Here the invariant is what carries them: the equation each adds is valid in the initial
frame *because* the rules of `Φ` are, and because a recipe computes in that frame whatever it
deduces (`xEval_of_xDed`). -/

/-- **Relate preserves the invariant.** -/
theorem xReach_relate {Γ : XSystem S α ι} {τ : S.Srt} {X₀ : α τ} {M₀ : Term S α τ}
    {t₀ : Val S α ι τ} (hrule : XRule Γ M₀ t₀) (hreach : XReach E R Γ₀ Γ) :
    XReach E R Γ₀ (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (.var X₀) M₀, XItem.norm t₀]) := by
  set B : XSystem S α ι := [XItem.ded X₀ t₀, XItem.eqn [] (.var X₀) M₀, XItem.norm t₀] with hB
  have hBfacts : ∀ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ),
      xFacts rc lv B = ∅ := fun rc lv =>
    xFacts_eq_empty rc lv (by rw [hB]; simp [XItem.fact])
  have hsound : ∀ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ), RcOk rc (Γ ++ B) →
      XSatBy E R true rc lv (Γ ++ B) → XSatBy E R true rc lv Γ :=
    fun rc lv _ hsat => relate_sound hsat
  have hrcOk : ∀ rc : Subst S α α, RcOk rc (Γ ++ B) → RcOk rc Γ := fun rc hrc =>
    RcOk.mono (by rw [xPars_append]; exact Set.subset_union_left) hrc
  refine hreach.step hsound hrcOk (fun rc lv _ _ => ?_) (fun rc lv hrc hsat Zs υ M N hmemE => ?_)
  · rw [xFacts_append, hBfacts rc lv, Set.union_empty]
    exact XFactsEqv.of_subset subset_rfl
  · obtain ⟨hfa, hfb⟩ := hreach.phiOk rc lv (hrcOk rc hrc) (hsound rc lv hrc hsat)
    rw [xSubstSo, List.map_append] at hmemE
    rcases List.mem_append.mp hmemE with h1 | h1
    · exact hfb Zs υ M N h1
    -- the equation the rule adds
    have hvalX : Val.Eqv E (xEval (ofCSystem Γ₀) lv (rc τ X₀)) (Val.isubst lv t₀) := by
      have hdec : Γ ++ B = Γ ++
          XItem.ded X₀ t₀ :: [XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀] := by rw [hB]
      obtain ⟨-, u, hdedu, heqv⟩ := hsat.ok_of_eq hdec
      rw [xFacts_append, hBfacts rc lv, Set.union_empty] at hdedu
      exact Val.Eqv.trans (xEval_of_xDed hfa hdedu) heqv
    have hvalM : Val.Eqv E (xEval (ofCSystem Γ₀) lv (M₀.subst rc)) (Val.isubst lv t₀) := by
      rcases hrule with ⟨w, rfl, hw⟩ | hk
      · have hfact : (⟨τ, Term.var w, Val.isubst lv t₀⟩ : XFact S α ι) ∈ xFacts rc lv Γ :=
          List.mem_map.mpr ⟨XItem.pub w t₀, hw, rfl⟩
        rw [Term.subst_var, hrcOk rc hrc ⟨τ, w⟩ (List.mem_map.mpr ⟨XItem.pub w t₀, hw, rfl⟩)]
        exact hfa ⟨τ, Term.var w, Val.isubst lv t₀⟩ hfact
      · exact hfa ⟨τ, M₀.subst rc, Val.isubst lv t₀⟩
          (List.mem_map.mpr ⟨XItem.know M₀ t₀, hk, rfl⟩)
    -- and it is the one the membership names
    rw [hB] at h1
    simp only [List.map_cons, List.map_nil, XItem.substSo] at h1
    rcases List.mem_cons.mp h1 with heq | h2
    · exact absurd heq (by simp)
    · rcases List.mem_cons.mp h2 with heq | h3
      · simp only [XItem.eqn.injEq] at heq
        obtain ⟨-, rfl, h3, h4⟩ := heq
        rw [eq_of_heq h3, eq_of_heq h4, Term.subst_var]
        exact Val.Eqv.trans hvalX (Val.Eqv.symm hvalM)
      · exact absurd (List.mem_singleton.mp h3) (by simp)

/-! ### The two `Context` rules

Both insert the same kind of block — fresh constraints, normalisation conditions, one equation — and
`Context-1` a derived rule on top. The invariant survives for the same three reasons in both cases:
the block publishes nothing, the assignment does not change (the records), and the equation the step
records is `Φ₀`-correct because the recipes it builds evaluate, in the initial frame, to the two
sides of the rewrite rule. For `Context-1` there is a fourth: the rule it adds to `Φ` is
`Φ₀`-correct by the same computation, which is why the invariant needs `XReach.step'`.
-/

/-- The obligations of `XReach.step`, with a fact of the new system allowed to be `Φ₀`-correct on
its own rather than inherited: `Context-1` adds a rule to `Φ`, and that rule is correct by its own
computation, not because the old system had it. -/
theorem XReach.step' (hreach : XReach E R Γ₀ Γ)
    (hsound : ∀ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ), RcOk rc Γ' →
      XSatBy E R true rc lv Γ' → XSatBy E R true rc lv Γ)
    (hrcOk : ∀ rc : Subst S α α, RcOk rc Γ' → RcOk rc Γ)
    (hfacts : ∀ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ), RcOk rc Γ' →
      XSatBy E R true rc lv Γ' → ∀ F ∈ xFacts rc lv Γ',
        (∃ u, (⟨F.1, F.2.1, u⟩ : XFact S α ι) ∈ xFacts rc lv Γ ∧ Val.Eqv E F.2.2 u) ∨
          Val.Eqv E (xEval (ofCSystem Γ₀) lv F.2.1) F.2.2)
    (heqns : ∀ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ), RcOk rc Γ' →
      XSatBy E R true rc lv Γ' → ∀ (Zs : List (Sigma α)) (υ : S.Srt) (M N : Term S α υ),
        XItem.eqn Zs M N ∈ xSubstSo rc Γ' →
          Val.Eqv E (xEval (ofCSystem Γ₀) lv M) (xEval (ofCSystem Γ₀) lv N)) :
    XReach E R Γ₀ Γ' where
  phiOk := by
    intro rc lv hrc hsat
    refine ⟨fun F hF => ?_, heqns rc lv hrc hsat⟩
    rcases hfacts rc lv hrc hsat F hF with ⟨u, hu, heqv⟩ | hdirect
    · obtain ⟨hfa, -⟩ := hreach.phiOk rc lv (hrcOk rc hrc) (hsound rc lv hrc hsat)
      exact Val.Eqv.trans (hfa ⟨F.1, F.2.1, u⟩ hu) (Val.Eqv.symm heqv)
    · exact hdirect
  sound := fun rc lv hrc hsat =>
    hreach.sound rc lv (hrcOk rc hrc) (hsound rc lv hrc hsat)

/-- **What the parameters of a `Context` step compute in the initial frame**: the values the
decomposition put there. At the `lᵢ` this is the `Φ₀`-correctness of the rules the step matched,
together with the unifier; at the `yᵢ` it is the step's own fresh constraints, read through
`xEval_of_xDed`. -/
theorem context_agree {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l : Term S α τ₀} {d : Decomp l}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp σ : Subst S (Hole S α) α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (hfa : ∀ F ∈ xFacts rc lv (Γ₁ ++ Γ₂), Val.Eqv E (xEval (ofCSystem Γ₀) lv F.2.1) F.2.2)
    (hrc : RcOk rc (Γ₁ ++ Γ₂))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (htv : ∀ q ∈ d.ls, Val.Eqv E (Val.isubst lv (tv q.1 q.2)) (dsubst lv q.2))
    (hys : ∀ q ∈ d.ys, ∃ u, XDed (xFacts rc lv (Γ₁ ++ Γ₂)) (rc q.1 (Ys q)) u ∧
      Val.Eqv E u (dsubst lv q.2))
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = .var (Ys q))
    (hsame : ∀ q ∈ d.ls ++ d.ys, σ q.1 q.2 = rcp q.1 q.2) :
    ∀ q ∈ d.ls ++ d.ys, Val.Eqv E
      (xEval (ofCSystem Γ₀) lv ((σ q.1 q.2).subst rc)) (dsubst lv q.2) := by
  intro p hp
  rcases List.mem_append.mp hp with hp' | hp'
  · rw [hsame p (List.mem_append.mpr (Or.inl hp'))]
    exact Val.Eqv.trans (hfa _ (context_fact_of_mem_ls hrc hrules hp')) (htv p hp')
  · rw [hsame p (List.mem_append.mpr (Or.inr hp')), hfresh p (List.mem_append.mpr (Or.inl hp')),
      Term.subst_var]
    obtain ⟨u, hu, heqv⟩ := hys p hp'
    exact Val.Eqv.trans (xEval_of_xDed hfa hu) heqv

/-- **Context-1 preserves the invariant.** Everything is as for `Context-2`, with one addition: the
rule the step adds to `Φ` is `Φ₀`-correct, by the same computation that made it redundant. That is
what `XReach.step'` is for — the fact is not inherited from the old system, it is correct on its
own. -/
theorem xReach_context₁ {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀} {d : Decomp l}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α} {zc : Subst S α α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {μ : Subst S α α} {xs : List (Sigma α)}
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hR : (⟨τ₀, l, r⟩ : Rule S α) ∈ R) (hproper : d.Proper)
    (hrvars : ↑r.varFinset ⊆ d.lsVars)
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = .var (Ys q))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hzpub : ∀ q ∈ d.zs, PubTerm (rcp' q.1 q.2) ∧ (rcp' q.1 q.2).varFinset = ∅)
    (hzc : ∀ q ∈ d.zs, (q.2).subst zc = rcp' q.1 q.2)
    (hzfix : ∀ q ∈ d.ls ++ d.ys, (q.2).subst zc = q.2)
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hμ : FoOk μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = .var p.2)
    (hreach : XReach E R Γ₀ (Γ₁ ++ Γ₂)) :
    XReach E R Γ₀ (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) := by
  classical
  have hpars : xPars (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
      = xPars (Γ₁ ++ Γ₂) := by
    rw [xPars_append, xPars_xRecordsFo, Set.union_empty, xPars_substFo,
      xPars_eq_of_insert (d.xPars_block₁ Ys rcp rcp' r)]
  have hrcOk : ∀ rc : Subst S α α,
      RcOk rc (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) →
      RcOk rc (Γ₁ ++ Γ₂) := fun rc hrc => RcOk.mono hpars.symm.subset hrc
  have hsound : ∀ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ),
      RcOk rc (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) →
      XSatBy E R true rc lv
        (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) →
      XSatBy E R true rc lv (Γ₁ ++ Γ₂) :=
    fun rc lv hrc hsat => context₁_sound_records hRE hR hproper hrvars hrules hfresh hsame hzpub
      hzc hzfix hunif (hrcOk rc hrc) hμ hsupp hsat
  -- what the two recipes the step builds evaluate to, in the initial frame
  have hkey : ∀ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ),
      RcOk rc (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) →
      XSatBy E R true rc lv
        (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) →
      ∀ σ : Subst S (Hole S α) α, (∀ q ∈ d.ls ++ d.ys, σ q.1 q.2 = rcp q.1 q.2) →
        Val.Eqv E (xEval (ofCSystem Γ₀) lv ((d.ctx.subst σ).subst rc)) (dsubst lv r) := by
    intro rc lv hrc hsat σ hσ
    obtain ⟨hfa, -⟩ := hreach.phiOk rc lv (hrcOk rc hrc) (hsound rc lv hrc hsat)
    have hlv : ∀ (τ' : S.Srt) (x : α τ'), Val.Eqv E (compFo μ lv τ' x) (lv τ' x) :=
      eqv_compFo_of_records hsupp hsat
    have hsat' : XSatBy E R true rc lv (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) :=
      XSatBy.congr_assign hlv ((XSatBy_substFo hμ).mp
        (XSatBy.erase_tail xPars_xRecordsFo xFacts_xRecordsFo hsat))
    have htv : ∀ q ∈ d.ls,
        Val.Eqv E (Val.isubst lv (tv q.1 q.2)) (dsubst lv q.2) := by
      intro p hp
      have h9 : Val.isubst (compFo μ lv) (tv p.1 p.2)
          = Val.isubst (compFo μ lv) (fun _ => p.2) := by
        rw [← isubst_diag, ← isubst_diag, hunif p hp]
      refine Val.Eqv.trans (Val.eqv_isubst fun q _ => Val.Eqv.symm (hlv q.1 q.2)) ?_
      rw [h9]
      exact Val.eqv_isubst fun q _ => hlv q.1 q.2
    have hys := context₁_ys_ded hproper hfresh hsame hsat'
    have hagree := context_agree (Γ₀ := Γ₀) (σ := σ) hfa (hrcOk rc hrc) hrules htv hys hfresh hσ
    rw [xEval, dsubstH_subst_comp]
    exact d.eqv_dsubstH_ctx hRE hR hagree hrvars
  refine hreach.step' hsound hrcOk (fun rc lv hrc hsat F hF => ?_)
    (fun rc lv hrc hsat Zs υ M N hmemE => ?_)
  · have hlv : ∀ (τ' : S.Srt) (x : α τ'), Val.Eqv E (compFo μ lv τ' x) (lv τ' x) :=
      eqv_compFo_of_records hsupp hsat
    rw [xFacts_append, xFacts_xRecordsFo, Set.union_empty, xFacts_substFo, xFacts_append,
      xFacts_append] at hF
    rcases hF with (hF | hF) | hF
    · exact Or.inl (xFactsEqv_of_eqv hlv _ F (by rw [xFacts_append]; exact Or.inl hF))
    · -- the rule the step derives
      have hFeq : F = ⟨τ₀, (d.ctx.subst rcp').subst rc,
          Val.isubst (compFo μ lv) (fun _ => r)⟩ :=
        Set.mem_singleton_iff.mp (d.xFacts_block₁ Ys rcp rcp' r rc (compFo μ lv) hF)
      refine Or.inr ?_
      rw [hFeq]
      refine Val.Eqv.trans (hkey rc lv hrc hsat rcp' hsame) ?_
      exact Val.eqv_isubst fun q _ => Val.Eqv.symm (hlv q.1 q.2)
    · exact Or.inl (xFactsEqv_of_eqv hlv _ F (by rw [xFacts_append]; exact Or.inr hF))
  · obtain ⟨-, hfb⟩ := hreach.phiOk rc lv (hrcOk rc hrc) (hsound rc lv hrc hsat)
    rw [xSubstSo, List.map_append] at hmemE
    rcases List.mem_append.mp hmemE with h1 | h1
    · have h2 : XItem.eqn Zs M N ∈ xSubstSo rc (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) :=
        mem_xSubstSo_of_substFo h1
      obtain ⟨it₀, hit₀, heq⟩ := List.mem_map.mp h2
      rcases List.mem_append.mp hit₀ with h3 | h3
      · rcases List.mem_append.mp h3 with h4 | h4
        · exact hfb Zs υ M N (List.mem_map.mpr ⟨it₀, List.mem_append.mpr (Or.inl h4), heq⟩)
        · rw [Decomp.block₁] at h4
          rcases List.mem_append.mp h4 with h5 | h5
          · rcases List.mem_append.mp h5 with h6 | h6
            · obtain ⟨q, -, rfl⟩ := List.mem_map.mp h6
              exact absurd heq (by simp [XItem.substSo])
            · obtain ⟨q, -, rfl⟩ := List.mem_map.mp h6
              exact absurd heq (by simp [XItem.substSo])
          · rcases List.mem_cons.mp h5 with rfl | h6
            · exact absurd heq (by simp [XItem.substSo])
            · rw [List.mem_singleton] at h6
              subst h6
              rw [XItem.substSo] at heq
              simp only [XItem.eqn.injEq] at heq
              obtain ⟨-, rfl, h7, h8⟩ := heq
              rw [← eq_of_heq h7, ← eq_of_heq h8]
              exact Val.Eqv.trans (hkey rc lv hrc hsat rcp (fun p _ => rfl))
                (Val.Eqv.symm (hkey rc lv hrc hsat rcp' hsame))
      · exact hfb Zs υ M N (List.mem_map.mpr ⟨it₀, List.mem_append.mpr (Or.inr h3), heq⟩)
    · obtain ⟨it₀, hit₀, heq⟩ := List.mem_map.mp h1
      rw [xRecordsFo] at hit₀
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hit₀
      exact absurd heq (by simp [XItem.substSo])

/-- **Context-2 preserves the invariant.** The step publishes nothing and offers no rule, so the
facts transfer; the assignment does not change, by the records; and the equation it records is
`Φ₀`-correct because the two recipes it builds evaluate, in the initial frame, to the two sides of
the rewrite rule — read under the same extension of the assignment at the fresh bound variables. -/
theorem xReach_context₂ {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀} {d : Decomp l}
    {ctx' : Term S (Hole S α) τ₀} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp : Subst S (Hole S α) α} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {μ : Subst S α α} {xs : List (Sigma α)}
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hR : (⟨τ₀, l, r⟩ : Rule S α) ∈ R)
    (hinst' : ctx'.subst (fun _ m => m) = r)
    (hvars' : ∀ q : Sigma (Hole S α), HoleIn q ctx' → q ∈ d.pars)
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = .var (Ys q))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hμ : FoOk μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = .var p.2)
    (hreach : XReach E R Γ₀ (Γ₁ ++ Γ₂)) :
    XReach E R Γ₀ (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) := by
  classical
  have hblockFacts : ∀ (rc : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      xFacts rc lv' (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) = xFacts rc lv' (Γ₁ ++ Γ₂) := by
    intro rc lv'
    rw [xFacts_append, xFacts_append, xFacts_append, d.xFacts_block₂ Ys rcp ctx',
      Set.union_empty]
  have hpars : xPars (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ)
      = xPars (Γ₁ ++ Γ₂) := by
    rw [xPars_append, xPars_xRecordsFo, Set.union_empty, xPars_substFo,
      xPars_eq_of_insert (d.xPars_block₂ Ys rcp ctx')]
  have hsound : ∀ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ),
      RcOk rc (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) →
      XSatBy E R true rc lv (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) →
      XSatBy E R true rc lv (Γ₁ ++ Γ₂) :=
    fun rc lv _ hsat => context₂_sound_records hμ hsupp hsat
  have hrcOk : ∀ rc : Subst S α α,
      RcOk rc (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) →
      RcOk rc (Γ₁ ++ Γ₂) := fun rc hrc => RcOk.mono hpars.symm.subset hrc
  refine hreach.step hsound hrcOk (fun rc lv _ hsat => ?_)
    (fun rc lv hrc hsat Zs υ M N hmemE => ?_)
  · have hlv : ∀ (τ' : S.Srt) (x : α τ'), Val.Eqv E (compFo μ lv τ' x) (lv τ' x) :=
      eqv_compFo_of_records hsupp hsat
    rw [xFacts_append, xFacts_xRecordsFo, Set.union_empty, xFacts_substFo,
      hblockFacts rc (compFo μ lv)]
    exact xFactsEqv_of_eqv hlv _
  · obtain ⟨hfa, hfb⟩ := hreach.phiOk rc lv (hrcOk rc hrc) (hsound rc lv hrc hsat)
    have hlv : ∀ (τ' : S.Srt) (x : α τ'), Val.Eqv E (compFo μ lv τ' x) (lv τ' x) :=
      eqv_compFo_of_records hsupp hsat
    have hsat' : XSatBy E R true rc lv (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) :=
      XSatBy.congr_assign hlv ((XSatBy_substFo hμ).mp
        (XSatBy.erase_tail xPars_xRecordsFo xFacts_xRecordsFo hsat))
    rw [xSubstSo, List.map_append] at hmemE
    rcases List.mem_append.mp hmemE with h1 | h1
    · have h2 : XItem.eqn Zs M N ∈ xSubstSo rc (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) :=
        mem_xSubstSo_of_substFo h1
      obtain ⟨it₀, hit₀, heq⟩ := List.mem_map.mp h2
      rcases List.mem_append.mp hit₀ with h3 | h3
      · rcases List.mem_append.mp h3 with h4 | h4
        · exact hfb Zs υ M N (List.mem_map.mpr ⟨it₀, List.mem_append.mpr (Or.inl h4), heq⟩)
        · rw [Decomp.block₂] at h4
          rcases List.mem_append.mp h4 with h5 | h5
          · rcases List.mem_append.mp h5 with h6 | h6
            · obtain ⟨q, -, rfl⟩ := List.mem_map.mp h6
              exact absurd heq (by simp [XItem.substSo])
            · obtain ⟨q, -, rfl⟩ := List.mem_map.mp h6
              exact absurd heq (by simp [XItem.substSo])
          · -- the equation the step records
            rw [List.mem_singleton] at h5
            subst h5
            rw [XItem.substSo] at heq
            simp only [XItem.eqn.injEq] at heq
            obtain ⟨-, rfl, h7, h8⟩ := heq
            rw [← eq_of_heq h7, ← eq_of_heq h8]
            have htv : ∀ q ∈ d.ls,
                Val.Eqv E (Val.isubst lv (tv q.1 q.2)) (dsubst lv q.2) := by
              intro p hp
              have h9 : Val.isubst (compFo μ lv) (tv p.1 p.2)
                  = Val.isubst (compFo μ lv) (fun _ => p.2) := by
                rw [← isubst_diag, ← isubst_diag, hunif p hp]
              refine Val.Eqv.trans (Val.eqv_isubst fun q _ => Val.Eqv.symm (hlv q.1 q.2)) ?_
              rw [h9]
              exact Val.eqv_isubst fun q _ => hlv q.1 q.2
            have hys : ∀ q ∈ d.ys, ∃ u, XDed (xFacts rc lv (Γ₁ ++ Γ₂)) (rc q.1 (Ys q)) u ∧
                Val.Eqv E u (dsubst lv q.2) := by
              intro p hp
              have hmem : XItem.ded (Ys p) (fun _ => p.2) ∈
                  Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂ := by
                refine List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr ?_)))
                rw [Decomp.block₂]
                exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
                  (List.mem_map.mpr ⟨p, hp, rfl⟩))))
              obtain ⟨pre', -, hok⟩ := XRunsFrom.exists_ok_of_mem hsat' _ hmem
              obtain ⟨-, u, hded, heqv⟩ := hok
              rw [hblockFacts rc lv] at hded
              exact ⟨u, hded, heqv⟩
            have hagree := context_agree (Γ₀ := Γ₀) (σ := rcp) hfa (hrcOk rc hrc) hrules htv hys
              hfresh (fun p _ => rfl)
            have hkey : ∀ ctx₂ : Term S (Hole S α) τ₀,
                xEval (ofCSystem Γ₀) lv ((ctx₂.subst rcp).subst rc)
                  = dsubstH (fun q => xEval (ofCSystem Γ₀) lv ((rcp q.1 q.2).subst rc)) ctx₂ :=
              fun ctx₂ => dsubstH_subst_comp (xFrame (ofCSystem Γ₀) lv) rcp rc ctx₂
            rw [hkey d.ctx, hkey ctx']
            refine Val.Eqv.trans
              (d.eqv_dsubstH_inst d.inst (fun q hq => d.mem_pars_of_holeIn hq) hagree)
              (Val.Eqv.trans ?_
                (Val.Eqv.symm (d.eqv_dsubstH_inst hinst' hvars' hagree)))
            exact fun i => conv_of_step_sound hRE (Step.rule
              (fun τ y => updHoles lv d.zs
                (fun q => xEval (ofCSystem Γ₀) lv ((rcp q.1 q.2).subst rc)) τ y i) hR)
      · exact hfb Zs υ M N (List.mem_map.mpr ⟨it₀, List.mem_append.mpr (Or.inr h3), heq⟩)
    · obtain ⟨it₀, hit₀, heq⟩ := List.mem_map.mp h1
      rw [xRecordsFo] at hit₀
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hit₀
      exact absurd heq (by simp [XItem.substSo])

/-- **Discard preserves the invariant.** The rule it removes from `Φ` computes, in the initial
frame, what it says; so does the recipe that replaces it, since that recipe deduces the same value
from `Φ` and `𝒞`. -/
theorem xReach_discard {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M N : Term S α τ} {t : Val S α ι τ}
    (hded : XDed (xFactsC Term.idSubst (dsubstVars S α ι) (Γ₁ ++ XItem.know M t :: Γ₂)) N t)
    (hreach : XReach E R Γ₀ (Γ₁ ++ XItem.know M t :: Γ₂)) :
    XReach E R Γ₀ (Γ₁ ++ XItem.eqn [] N M :: Γ₂) := by
  have hsound : ∀ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ),
      RcOk rc (Γ₁ ++ XItem.eqn [] N M :: Γ₂) →
      XSatBy E R true rc lv (Γ₁ ++ XItem.eqn [] N M :: Γ₂) →
      XSatBy E R true rc lv (Γ₁ ++ XItem.know M t :: Γ₂) :=
    fun rc lv _ hsat => discard_sound hsat
  have hrcOk : ∀ rc : Subst S α α, RcOk rc (Γ₁ ++ XItem.eqn [] N M :: Γ₂) →
      RcOk rc (Γ₁ ++ XItem.know M t :: Γ₂) := fun rc hrc =>
    RcOk.mono (xPars_eq_of_replace (it := XItem.know M t) (it' := XItem.eqn [] N M) rfl).subset hrc
  refine hreach.step hsound hrcOk
    (fun rc lv _ _ => XFactsEqv.of_subset (xFacts_subset_of_replace (by simp [XItem.fact])))
    (fun rc lv hrc hsat Zs υ M' N' hmemE => ?_)
  obtain ⟨hfa, hfb⟩ := hreach.phiOk rc lv (hrcOk rc hrc) (hsound rc lv hrc hsat)
  obtain ⟨it₀, hit₀, heq⟩ := List.mem_map.mp hmemE
  rcases List.mem_append.mp hit₀ with h1 | h1
  · exact hfb Zs υ M' N' (List.mem_map.mpr ⟨it₀, List.mem_append.mpr (Or.inl h1), heq⟩)
  rcases List.mem_cons.mp h1 with rfl | h1
  · -- the equation the rule adds
    have hvalM : Val.Eqv E (xEval (ofCSystem Γ₀) lv (M.subst rc)) (Val.isubst lv t) :=
      hfa ⟨τ, M.subst rc, Val.isubst lv t⟩ (List.mem_map.mpr
        ⟨XItem.know M t, List.mem_append.mpr (Or.inr (List.mem_cons_self ..)), rfl⟩)
    have hvalN : Val.Eqv E (xEval (ofCSystem Γ₀) lv (N.subst rc)) (Val.isubst lv t) :=
      xEval_of_xDedC (hsound rc lv hrc hsat) hfa
        (xDed_subst_of_syn (hrcOk rc hrc) hded)
    rw [XItem.substSo] at heq
    simp only [XItem.eqn.injEq] at heq
    obtain ⟨-, rfl, h3, h4⟩ := heq
    rw [← eq_of_heq h3, ← eq_of_heq h4]
    exact Val.Eqv.trans hvalN (Val.Eqv.symm hvalM)
  · exact hfb Zs υ M' N' (List.mem_map.mpr
      ⟨it₀, List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h1)), heq⟩)

end Steps2

/-! ## Proposition 4.12

The induction is on the derivation, and there is nothing left to do at each step: the seven rules
have been dealt with one by one, and `Fail` produces no system. -/

section Correction

/-- For a system whose equations bind nothing — which is every system the rules of this development
produce, `Context-1` and `Context-2` being the only ones that would bind any — the freshness
condition of Lemma 4.11(3) is vacuous. -/
theorem frameFresh_nil [DecidableEq (Sigma α)] (Γ : XSystem S α ι)
    (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) : FrameFresh Γ lv [] := ⟨by simp, by simp⟩

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {Γ₀ : CSystem S α ι}

/-- **The invariant survives one step of the procedure.** -/
theorem XReach.trans (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) {Γ Γ' : XSystem S α ι}
    (hreach : XReach E R Γ₀ Γ) (hstep : XTrans R Γ Γ') : XReach E R Γ₀ Γ' := by
  cases hstep with
  | pre h =>
    cases h with
    | coalesce hne => exact xReach_coalesce hne hreach
    | imitate hf hpub Xs ts hXs hXsnd =>
      exact xReach_imitate hpub
        (fun i => ne_of_fresh_ded fun hc => hXs i (mem_xVars_of_mem_xIntro hc)) hreach
    | @project Γ₁ Γ₂ τ X t M f hf ts μ xs hrule hleg hX hcovt hunif hμ hsupp =>
      refine xReach_project ?_ hleg hX hunif hμ hsupp hreach
      rcases hrule with ⟨w, rfl, hw⟩ | hk
      · refine Or.inl ⟨w, rfl, ?_⟩
        rcases List.mem_append.mp hw with h1 | h1
        · exact List.mem_append.mpr (Or.inl h1)
        · rcases List.mem_cons.mp h1 with h2 | h2
          · exact absurd h2 (by simp)
          · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h2))
      · refine Or.inr ?_
        rcases List.mem_append.mp hk with h1 | h1
        · exact List.mem_append.mpr (Or.inl h1)
        · rcases List.mem_cons.mp h1 with h2 | h2
          · exact absurd h2 (by simp)
          · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h2))
  | main h =>
    cases h with
    | narrowing hR hl hrvars hunif hnar hμ hsupp hxs hnorm =>
      exact xReach_narrowing hRE hR hunif hnar hμ hsupp hreach
    | constrain hunif hμ hsupp hxs => exact xReach_constrain hunif hμ hsupp hreach
    | relate X₀ hrule hX₀ => exact xReach_relate hrule hreach
    | discard hded =>
      exact xReach_discard (hded.mono (xFactsC_mono _ _ (by
        intro it hit
        rcases List.mem_append.mp hit with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)))) hreach
    | context₁ hR d hproper hr rcp rcp' zc Ys hrules hfresh hsame hzpub hzc hzfix hunif hμ
        hsupp hxs =>
      refine xReach_context₁ hRE hR hproper (d.varFinset_subset_lsVars ?_) hrules hfresh hsame
        hzpub hzc hzfix hunif hμ hsupp hreach
      rcases hr with ⟨p, hp, hsub, -⟩ | ⟨hcl, -⟩
      · exact Or.inl ⟨p, hp, hsub⟩
      · exact Or.inr hcl
    | context₂ hR d hproper ctx' hpub' hinst' hvars' rcp Ys hrules hfresh hunif hμ hsupp
        hxs =>
      exact xReach_context₂ hRE hR hinst' hvars' hrules hfresh hunif hμ hsupp hreach

/-- **Proposition 4.12 (Correction).** Along any derivation from an initial system — following no
strategy — the rules and the equations stay correct with respect to the initial frame, and every
weak solution of the system reached is a weak solution of the initial one, with the very same
assignment. -/
theorem xReach_of_derivation (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hwf : SysWF Γ₀)
    {Γ : XSystem S α ι} (hder : XTransStar R (ofCSystem Γ₀) Γ) : XReach E R Γ₀ Γ := by
  induction hder with
  | refl => exact xReach_ofCSystem hwf
  | tail _ hstep ih => exact ih.trans hRE hstep

/-- **The procedure never invents solutions.** A `θ` that weakly solves a system the procedure
reaches from an intruder constraint system solves that system, in chapter 3's sense — which is the
conclusion Proposition 4.12 is for. -/
theorem sol_of_derivation' (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hwf : SysWF Γ₀)
    {Γ : XSystem S α ι} (hder : XTransStar R (ofCSystem Γ₀) Γ) {θ rc : Subst S α α}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (hθ : ∀ (Γ' Δ : CSystem S α ι) (υ : S.Srt) (x : α υ), Γ₀ = Γ' ++ Item.ded x :: Δ →
      Recipe Γ' (θ υ x))
    (hfresh : ∀ Zs ∈ xBinders Γ, FrameFresh (ofCSystem Γ₀) lv Zs)
    (hrc : RcOk rc Γ) (hsat : XSatBy E R true rc lv Γ)
    (hlink : XLinked (csDed Γ₀) θ rc Γ) : Sol E Γ₀ θ := by
  have hreach := xReach_of_derivation hRE hwf hder
  obtain ⟨-, hfb⟩ := hreach.phiOk rc lv hrc hsat
  refine sol_of_xSatBy hwf (xSatBy_of_xEqv hwf hfb ?_
    (fun υ x hx => hlink ⟨υ, x⟩ hx) hθ (hreach.sound rc lv hrc hsat))
  intro Zs hZs
  exact hfresh Zs (by rwa [xBinders_xSubstSo] at hZs)

/-- The same, for a solution read as one: the freshness has to hold for whatever assignment the
solution turns out to have. -/
theorem sol_of_derivation (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hwf : SysWF Γ₀)
    {Γ : XSystem S α ι} (hder : XTransStar R (ofCSystem Γ₀) Γ) {θ : Subst S α α}
    (hθ : ∀ (Γ' Δ : CSystem S α ι) (υ : S.Srt) (x : α υ), Γ₀ = Γ' ++ Item.ded x :: Δ →
      Recipe Γ' (θ υ x))
    (hfresh : ∀ lv : ∀ τ : S.Srt, α τ → Val S α ι τ,
      ∀ Zs ∈ xBinders Γ, FrameFresh (ofCSystem Γ₀) lv Zs)
    (hsol : XSol E R true (csDed Γ₀) θ Γ) : Sol E Γ₀ θ := by
  obtain ⟨rc, lv, hrc, hsat, hlink⟩ := hsol
  exact sol_of_derivation' hRE hwf hder hθ (hfresh lv) hrc hsat hlink

/-- **Proposition 4.12's conclusion, under a marking.** The freshness Lemma 4.11(3) asks of the
equations' bound variables is then not a condition to check but a consequence: they are second-order
variables, and the values the initial frame publishes are over first-order ones. This is what makes
the statement usable now that `Context-1` and `Context-2` put equations with binders into a
system — before them, `xBinders` was empty along every derivation. -/
theorem sol_of_derivation_marked {mk : Marking S α} (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs)
    (hwf : SysWF Γ₀) {Γ : XSystem S α ι} (hder : XTransStar R (ofCSystem Γ₀) Γ)
    {θ rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (hΓ : XMarked (ι := ι) mk Γ) (hΓ₀ : XMarked (ι := ι) mk (ofCSystem Γ₀))
    (hlvm : LvMarked mk lv)
    (hθ : ∀ (Γ' Δ : CSystem S α ι) (υ : S.Srt) (x : α υ), Γ₀ = Γ' ++ Item.ded x :: Δ →
      Recipe Γ' (θ υ x))
    (hrc : RcOk rc Γ) (hsat : XSatBy E R true rc lv Γ)
    (hlink : XLinked (csDed Γ₀) θ rc Γ) : Sol E Γ₀ θ :=
  sol_of_derivation' hRE hwf hder hθ
    (fun Zs hZs => frameFresh_of_marked hΓ₀ hlvm (hΓ.binders Zs hZs)) hrc hsat hlink

end Correction

end Procedure
