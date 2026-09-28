import Procedure.Invariant

/-!
# §4.3.3: the stratification invariant

`XSysWF` is this development's reading of chapter 3's regularity condition (2) and of the thesis'
Definition 4.6: each item of the list binds a variable no earlier item binds, the values of its
environment rule are covered by constraints that come *before* it, and its recipes are legal at its
position. The thesis' Proposition 4.19 says that a reachable system is stratified; here that
statement splits in two, because the list order already carries the arities:

* well-formedness itself is preserved by the nine rules — which is what lets Proposition 4.5(1),
  Lemma 4.8 and the freshness construction of §4.1.1 be applied to a *reachable* system, and is the
  content of this file;
* the sharper form the thesis states — the covering constraints come before the last `pub` item the
  rule's recipe mentions, not merely before the rule — is what §4.4's inductions use, and waits for
  them.

The proof is again one induction over a derivation. What makes it go through is the positional
reading of `XSysWF` (`XSysWF.at_pos` and `xSysWF_of_at_pos`): well-formedness is a condition on
*every* splitting of the list, so a rule that rebuilds the list has to be checked splitting by
splitting, and each splitting of the new system is read off one of the old.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

variable {Γ : XSystem S α ι}

/-- A published parameter is a parameter of the system. -/
theorem mem_xPars_of_mem {τ : S.Srt} {w : α τ} {t : Val S α ι τ} (h : XItem.pub w t ∈ Γ) :
    (⟨τ, w⟩ : Sigma α) ∈ xPars Γ := List.mem_map.mpr ⟨XItem.pub w t, h, rfl⟩

/-- A constraint's variable is one of the system's. -/
theorem mem_xDed_of_mem {τ : S.Srt} {X : α τ} {t : Val S α ι τ} (h : XItem.ded X t ∈ Γ) :
    (⟨τ, X⟩ : Sigma α) ∈ xDed Γ := List.mem_map.mpr ⟨XItem.ded X t, h, rfl⟩

section Covered

variable [DecidableEq (Sigma α)]

/-- A constraint covers the variables of the term it asks for. -/
theorem subset_xCovered_of_mem {τ : S.Srt} {X : α τ} {t : Val S α ι τ}
    (h : XItem.ded X t ∈ Γ) : Val.vars t ⊆ xCovered Γ :=
  fun _ hp => Set.mem_biUnion h hp

end Covered

section Positions

variable [Kinds S] [DecidableEq (Sigma α)] {Γ₁ Γ₂ : XSystem S α ι} {it : XItem S α ι}

/-- **Well-formedness, read at one position.** -/
theorem XSysWF.at_pos (h : XSysWF Γ) (hdec : Γ = Γ₁ ++ it :: Γ₂) :
    (∀ p ∈ XItem.intro it, p ∉ xIntro Γ₁) ∧
      XItem.ruleVars it ⊆ xCovered Γ₁ ∧ XItem.RecipesOk Γ₁ it := by
  have h1 : XSysWF (Γ₁ ++ [it]) := by
    refine XSysWF.append_inv (Θ := Γ₂) ?_
    rw [show (Γ₁ ++ [it]) ++ Γ₂ = Γ₁ ++ it :: Γ₂ by simp, ← hdec]
    exact h
  obtain ⟨-, hb, hv, hr⟩ := h1.snoc_inv
  exact ⟨hb, hv, hr⟩

/-- **And read at every position, it is well-formedness.** -/
theorem xSysWF_of_at_pos (h : ∀ (Δ₁ : XSystem S α ι) (jt : XItem S α ι) (Δ₂ : XSystem S α ι),
    Γ = Δ₁ ++ jt :: Δ₂ → (∀ p ∈ XItem.intro jt, p ∉ xIntro Δ₁) ∧
      XItem.ruleVars jt ⊆ xCovered Δ₁ ∧ XItem.RecipesOk Δ₁ jt) : XSysWF Γ := by
  induction Γ using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton Δ jt ih =>
    obtain ⟨hb, hv, hr⟩ := h Δ jt [] (by simp)
    exact .snoc (ih fun Δ₁ jt' Δ₂ hdec => h Δ₁ jt' (Δ₂ ++ [jt]) (by rw [hdec]; simp)) hb hv hr

/-- **The recipe of an environment rule of a well-formed system is legal in it.** For a parameter
this is immediate; for a rule the system derived, it is the legality the rule's own position
carries, read at the end of the list. -/
theorem XSysWF.xRecipeOpen_of_xRule (h : XSysWF Γ) {τ : S.Srt} {M : Term S α τ}
    {t : Val S α ι τ} (hrule : XRule Γ M t) : XRecipeOpen Γ M := by
  rcases hrule with ⟨w, rfl, hmem⟩ | hmem
  · refine ⟨pubTerm_var w, ?_⟩
    intro p hp
    rw [Finset.mem_coe, Term.varFinset_var, Finset.mem_singleton] at hp
    subst hp
    exact Or.inl (mem_xPars_of_mem hmem)
  · obtain ⟨Δ₁, Δ₂, hdec⟩ := List.append_of_mem hmem
    obtain ⟨-, -, hr⟩ := h.at_pos hdec
    refine RecipeIn.mono ?_ hr
    rw [hdec]
    intro p hp
    rcases hp with hp | hp
    · exact Or.inl (by rw [xPars_append]; exact Or.inl hp)
    · exact Or.inr (by rw [xDed_append]; exact Or.inl hp)

end Positions

/-! ## Splitting a rebuilt system -/

/-- A splitting of a mapped list comes from a splitting of the list. -/
theorem exists_split_map {β γ : Type*} {f : β → γ} {l : List β} {m₁ m₂ : List γ} {c : γ}
    (h : l.map f = m₁ ++ c :: m₂) :
    ∃ (l₁ : List β) (b : β) (l₂ : List β),
      l = l₁ ++ b :: l₂ ∧ l₁.map f = m₁ ∧ f b = c ∧ l₂.map f = m₂ := by
  obtain ⟨l₁, rest, rfl, h1, h2⟩ := List.map_eq_append_iff.mp h
  obtain ⟨b, l₂, rfl, h3, h4⟩ := List.map_eq_cons_iff.mp h2
  exact ⟨l₁, b, l₂, rfl, h1, h3, h4⟩

/-- In particular for a system whose values are substituted. -/
theorem exists_split_substFo {μ : Subst S α α} {Γ Δ₁ Δ₂ : XSystem S α ι} {jt : XItem S α ι}
    (h : xSubstFo μ Γ = Δ₁ ++ jt :: Δ₂) :
    ∃ (Γ₁ : XSystem S α ι) (it : XItem S α ι) (Γ₂ : XSystem S α ι),
      Γ = Γ₁ ++ it :: Γ₂ ∧ xSubstFo μ Γ₁ = Δ₁ ∧ XItem.substFo μ it = jt ∧
        xSubstFo μ Γ₂ = Δ₂ :=
  exists_split_map h

/-- And for one whose recipes are. -/
theorem exists_split_substSo {ρ : Subst S α α} {Γ Δ₁ Δ₂ : XSystem S α ι} {jt : XItem S α ι}
    (h : xSubstSo ρ Γ = Δ₁ ++ jt :: Δ₂) :
    ∃ (Γ₁ : XSystem S α ι) (it : XItem S α ι) (Γ₂ : XSystem S α ι),
      Γ = Γ₁ ++ it :: Γ₂ ∧ xSubstSo ρ Γ₁ = Δ₁ ∧ XItem.substSo ρ it = jt ∧
        xSubstSo ρ Γ₂ = Δ₂ :=
  exists_split_map h

/-! ## Substituting the values keeps a system well formed -/

section SubstFo

variable {μ : Subst S α α}

@[simp] theorem XItem.bound_substFo (μ : Subst S α α) (it : XItem S α ι) :
    (XItem.substFo μ it).bound = it.bound := by cases it <;> rfl

@[simp] theorem xBound_substFo (μ : Subst S α α) (Γ : XSystem S α ι) :
    xBound (xSubstFo μ Γ) = xBound Γ := by
  ext p
  simp only [xBound, xSubstFo, List.map_map, Function.comp_def, XItem.bound_substFo]

@[simp] theorem XItem.intro_substFo (μ : Subst S α α) (it : XItem S α ι) :
    (XItem.substFo μ it).intro = it.intro := by cases it <;> rfl

@[simp] theorem xIntro_substFo (μ : Subst S α α) (Γ : XSystem S α ι) :
    xIntro (xSubstFo μ Γ) = xIntro Γ := by
  ext p
  constructor
  · intro hp
    obtain ⟨it, hit, hp'⟩ := Set.mem_iUnion₂.mp hp
    obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
    rw [XItem.intro_substFo] at hp'
    exact Set.mem_iUnion₂.mpr ⟨jt, hjt, hp'⟩
  · intro hp
    obtain ⟨it, hit, hp'⟩ := Set.mem_iUnion₂.mp hp
    exact Set.mem_iUnion₂.mpr ⟨XItem.substFo μ it, List.mem_map.mpr ⟨it, hit, rfl⟩,
      by rw [XItem.intro_substFo]; exact hp'⟩

section Vars

variable [DecidableEq (Sigma α)]

/-- The variables the images of a substitution mention, over a set of variables: the thesis'
`var(Vμ)`. -/
def imgVars (μ : Subst S α α) (V : Set (Sigma α)) : Set (Sigma α) :=
  ⋃ p ∈ V, ↑(μ p.1 p.2).varFinset

theorem imgVars_mono {V W : Set (Sigma α)} (h : V ⊆ W) : imgVars μ V ⊆ imgVars μ W := by
  rintro q hq
  obtain ⟨p, hp, hq'⟩ := Set.mem_iUnion₂.mp hq
  exact Set.mem_iUnion₂.mpr ⟨p, h hp, hq'⟩

/-- A substituted value's variables are the images of the value's. -/
theorem Val.vars_isubst_diag (μ : Subst S α α) {τ : S.Srt} (t : Val S α ι τ) :
    Val.vars (Val.isubst (diag μ) t) = imgVars μ (Val.vars t) := by
  ext q
  simp only [Val.vars, imgVars, isubst_diag_apply, Set.mem_iUnion, Finset.mem_coe,
    Term.varFinset_subst, Finset.mem_biUnion, exists_prop]
  constructor
  · rintro ⟨i, p, hp, hq⟩
    exact ⟨p, ⟨i, hp⟩, hq⟩
  · rintro ⟨p, ⟨i, hp⟩, hq⟩
    exact ⟨i, p, hp, hq⟩

theorem XItem.ruleVars_substFo (μ : Subst S α α) (it : XItem S α ι) :
    XItem.ruleVars (XItem.substFo μ it) = imgVars μ (XItem.ruleVars it) := by
  cases it with
  | pub w t => exact Val.vars_isubst_diag μ t
  | know M t => exact Val.vars_isubst_diag μ t
  | _ => simp only [XItem.substFo, XItem.ruleVars, imgVars, Set.biUnion_empty]

theorem xCovered_substFo (μ : Subst S α α) (Γ : XSystem S α ι) :
    xCovered (xSubstFo μ Γ) = imgVars μ (xCovered Γ) := by
  ext q
  constructor
  · intro hq
    obtain ⟨it, hit, hq'⟩ := Set.mem_iUnion₂.mp hq
    obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
    cases jt with
    | ded X t =>
      rw [XItem.substFo, XItem.covered, Val.vars_isubst_diag] at hq'
      exact imgVars_mono (subset_xCovered_of_mem hjt) hq'
    | _ => exact absurd hq' (by simp [XItem.substFo, XItem.covered])
  · intro hq
    obtain ⟨p, hp, hq'⟩ := Set.mem_iUnion₂.mp hq
    obtain ⟨it, hit, hp'⟩ := Set.mem_iUnion₂.mp hp
    cases it with
    | ded X t =>
      refine Set.mem_iUnion₂.mpr ⟨XItem.substFo μ (XItem.ded X t), List.mem_map.mpr ⟨_, hit, rfl⟩,
        ?_⟩
      rw [XItem.substFo, XItem.covered, Val.vars_isubst_diag]
      exact Set.mem_iUnion₂.mpr ⟨p, hp', hq'⟩
    | _ => exact absurd hp' (by simp [XItem.covered])

variable [Kinds S]

theorem XItem.recipesOk_substFo {Γ : XSystem S α ι} {it : XItem S α ι}
    (h : XItem.RecipesOk Γ it) : XItem.RecipesOk (xSubstFo μ Γ) (XItem.substFo μ it) := by
  cases it with
  | know M t =>
    simpa only [XItem.substFo, XItem.RecipesOk, RecipeIn, xPars_substFo, xDed_substFo] using h
  | eqn Zs M N =>
    simpa only [XItem.substFo, XItem.RecipesOk, RecipeIn, xPars_substFo, xDed_substFo] using h
  | solSo X M =>
    simpa only [XItem.substFo, XItem.RecipesOk, RecipeIn, xPars_substFo, xDed_substFo] using h
  | _ => trivial

/-- **Substituting the values keeps a system well formed.** It changes no recipe and no bound
variable, and it sends the variables a constraint covers to the variables of its image. -/
theorem XSysWF.substFo {Γ : XSystem S α ι} (h : XSysWF Γ) (μ : Subst S α α) :
    XSysWF (xSubstFo μ Γ) := by
  refine xSysWF_of_at_pos fun Δ₁ jt Δ₂ hdec => ?_
  obtain ⟨Γ₁, it, Γ₂, hΓ, rfl, rfl, rfl⟩ := exists_split_substFo hdec
  obtain ⟨hb, hv, hr⟩ := h.at_pos hΓ
  refine ⟨?_, ?_, XItem.recipesOk_substFo hr⟩
  · intro p hp
    rw [XItem.intro_substFo] at hp
    rw [xIntro_substFo]
    exact hb p hp
  · rw [XItem.ruleVars_substFo, xCovered_substFo]
    exact imgVars_mono hv

end Vars

end SubstFo

/-! ## Substituting the recipes keeps a system well formed -/

section SubstSo

@[simp] theorem XItem.bound_substSo (ρ : Subst S α α) (it : XItem S α ι) :
    (XItem.substSo ρ it).bound = it.bound := by cases it <;> rfl

@[simp] theorem xBound_substSo (ρ : Subst S α α) (Γ : XSystem S α ι) :
    xBound (xSubstSo ρ Γ) = xBound Γ := by
  ext p
  simp only [xBound, xSubstSo, List.map_map, Function.comp_def, XItem.bound_substSo]

@[simp] theorem XItem.intro_substSo (ρ : Subst S α α) (it : XItem S α ι) :
    (XItem.substSo ρ it).intro = it.intro := by cases it <;> rfl

@[simp] theorem xIntro_substSo (ρ : Subst S α α) (Γ : XSystem S α ι) :
    xIntro (xSubstSo ρ Γ) = xIntro Γ := by
  ext p
  constructor
  · intro hp
    obtain ⟨it, hit, hp'⟩ := Set.mem_iUnion₂.mp hp
    obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
    rw [XItem.intro_substSo] at hp'
    exact Set.mem_iUnion₂.mpr ⟨jt, hjt, hp'⟩
  · intro hp
    obtain ⟨it, hit, hp'⟩ := Set.mem_iUnion₂.mp hp
    exact Set.mem_iUnion₂.mpr ⟨XItem.substSo ρ it, List.mem_map.mpr ⟨it, hit, rfl⟩,
      by rw [XItem.intro_substSo]; exact hp'⟩

variable [DecidableEq (Sigma α)] {ρ : Subst S α α}

@[simp] theorem XItem.covered_substSo (ρ : Subst S α α) (it : XItem S α ι) :
    XItem.covered (XItem.substSo ρ it) = XItem.covered it := by cases it <;> rfl

@[simp] theorem XItem.ruleVars_substSo (ρ : Subst S α α) (it : XItem S α ι) :
    XItem.ruleVars (XItem.substSo ρ it) = XItem.ruleVars it := by cases it <;> rfl

@[simp] theorem xCovered_substSo (ρ : Subst S α α) (Γ : XSystem S α ι) :
    xCovered (xSubstSo ρ Γ) = xCovered Γ := by
  ext p
  constructor
  · intro hp
    obtain ⟨it, hit, hp'⟩ := Set.mem_iUnion₂.mp hp
    obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
    rw [XItem.covered_substSo] at hp'
    exact Set.mem_iUnion₂.mpr ⟨jt, hjt, hp'⟩
  · intro hp
    obtain ⟨it, hit, hp'⟩ := Set.mem_iUnion₂.mp hp
    exact Set.mem_iUnion₂.mpr ⟨XItem.substSo ρ it, List.mem_map.mpr ⟨it, hit, rfl⟩,
      by rw [XItem.covered_substSo]; exact hp'⟩

variable [Kinds S]

/-- A recipe stays legal under a substitution whose images are legal. -/
theorem RecipeIn.subst {V : Set (Sigma α)} {τ : S.Srt} {M : Term S α τ} (hM : RecipeIn V M)
    (hρ : ∀ p ∈ V, RecipeIn V (ρ p.1 p.2)) : RecipeIn V (M.subst ρ) := by
  refine ⟨pubTerm_subst_of_varFinset hM.1 fun p hp => (hρ p (hM.2 hp)).1, ?_⟩
  intro q hq
  rw [Finset.mem_coe, Term.varFinset_subst, Finset.mem_biUnion] at hq
  obtain ⟨p, hp, hq'⟩ := hq
  exact (hρ p (hM.2 (Finset.mem_coe.mpr hp))).2 (Finset.mem_coe.mpr hq')

/-- **A second-order substitution the recipes of a system may absorb**: at every position, each
variable available there goes to a recipe available there, and the bound variables of the equations
are left alone. This is what the three pre-resolution rules provide — each of them resolves one
constraint variable to a recipe legal at that constraint's own position. -/
def SoOk (ρ : Subst S α α) (Γ : XSystem S α ι) : Prop :=
  (∀ (Γ₁ Γ₂ : XSystem S α ι), Γ = Γ₁ ++ Γ₂ →
      ∀ p ∈ xPars Γ₁ ∪ xDed Γ₁, RecipeIn (xPars Γ₁ ∪ xDed Γ₁) (ρ p.1 p.2)) ∧
    ∀ Zs ∈ xBinders Γ, ∀ p ∈ Zs, ρ p.1 p.2 = .var p.2

/-- **Substituting the recipes keeps a system well formed.** -/
theorem XSysWF.substSo {Γ : XSystem S α ι} (h : XSysWF Γ) (hρ : SoOk ρ Γ) :
    XSysWF (xSubstSo ρ Γ) := by
  refine xSysWF_of_at_pos fun Δ₁ jt Δ₂ hdec => ?_
  obtain ⟨Γ₁, it, Γ₂, hΓ, rfl, rfl, rfl⟩ := exists_split_substSo hdec
  obtain ⟨hb, hv, hr⟩ := h.at_pos hΓ
  have hleg := hρ.1 Γ₁ (it :: Γ₂) hΓ
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [XItem.intro_substSo] at hp
    rw [xIntro_substSo]
    exact hb p hp
  · rw [XItem.ruleVars_substSo, xCovered_substSo]
    exact hv
  · cases it with
    | know M t =>
      change RecipeIn (xPars (xSubstSo ρ Γ₁) ∪ xDed (xSubstSo ρ Γ₁)) (M.subst ρ)
      rw [xPars_substSo, xDed_substSo]
      exact RecipeIn.subst hr hleg
    | solSo X M =>
      change RecipeIn (xPars (xSubstSo ρ Γ₁) ∪ xDed (xSubstSo ρ Γ₁)) (M.subst ρ)
      rw [xPars_substSo, xDed_substSo]
      exact RecipeIn.subst hr hleg
    | eqn Zs M N =>
      have hZmem : Zs ∈ xBinders Γ :=
        ⟨_, M, N, by rw [hΓ]; exact List.mem_append_right _ (List.mem_cons_self ..)⟩
      have hZ : ∀ p ∈ (xPars Γ₁ ∪ xDed Γ₁ ∪ {q : Sigma α | q ∈ Zs} : Set (Sigma α)),
          RecipeIn (xPars Γ₁ ∪ xDed Γ₁ ∪ {q : Sigma α | q ∈ Zs}) (ρ p.1 p.2) := by
        intro p hp
        rcases hp with hp | hp
        · exact (hleg p hp).mono Set.subset_union_left
        · rw [hρ.2 Zs hZmem p hp]
          refine ⟨pubTerm_var _, ?_⟩
          intro q hq
          rw [Finset.mem_coe, Term.varFinset_var, Finset.mem_singleton] at hq
          subst hq
          exact Or.inr hp
      change RecipeIn (xPars (xSubstSo ρ Γ₁) ∪ xDed (xSubstSo ρ Γ₁) ∪ {q : Sigma α | q ∈ Zs})
          (M.subst ρ) ∧
        RecipeIn (xPars (xSubstSo ρ Γ₁) ∪ xDed (xSubstSo ρ Γ₁) ∪ {q : Sigma α | q ∈ Zs})
          (N.subst ρ)
      rw [xPars_substSo, xDed_substSo]
      exact ⟨RecipeIn.subst hr.1 hZ, RecipeIn.subst hr.2 hZ⟩
    | _ => trivial

end SubstSo

end Procedure
