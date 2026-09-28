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

/-- A splitting of an append is a splitting of one of the two halves. -/
theorem exists_split_append {β : Type*} : ∀ {l m n₁ n₂ : List β} {c : β},
    l ++ m = n₁ ++ c :: n₂ →
    (∃ l₁ l₂ : List β, l = l₁ ++ c :: l₂ ∧ n₁ = l₁ ∧ n₂ = l₂ ++ m) ∨
      (∃ m₁ m₂ : List β, m = m₁ ++ c :: m₂ ∧ n₁ = l ++ m₁ ∧ n₂ = m₂)
  | [], _, n₁, n₂, _, h => Or.inr ⟨n₁, n₂, by simpa using h, by simp, rfl⟩
  | a :: l, m, n₁, n₂, c, h => by
    cases n₁ with
    | nil =>
      rw [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact Or.inl ⟨[], l, by rw [h.1]; rfl, rfl, h.2.symm⟩
    | cons b n₁' =>
      rw [List.cons_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨hab, h'⟩ := h
      rcases exists_split_append h' with ⟨l₁, l₂, h1, h2, h3⟩ | ⟨m₁, m₂, h1, h2, h3⟩
      · exact Or.inl ⟨a :: l₁, l₂, by rw [h1, List.cons_append], by rw [hab, h2], h3⟩
      · exact Or.inr ⟨m₁, m₂, h1, by rw [hab, h2, List.cons_append], h3⟩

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

/-- A recipe stays legal under a substitution whose images are legal where it is going. -/
theorem RecipeIn.subst' {V V' : Set (Sigma α)} {τ : S.Srt} {M : Term S α τ} (hM : RecipeIn V M)
    (hρ : ∀ p ∈ V, RecipeIn V' (ρ p.1 p.2)) : RecipeIn V' (M.subst ρ) := by
  refine ⟨pubTerm_subst_of_varFinset hM.1 fun p hp => (hρ p (hM.2 hp)).1, ?_⟩
  intro q hq
  rw [Finset.mem_coe, Term.varFinset_subst, Finset.mem_biUnion] at hq
  obtain ⟨p, hp, hq'⟩ := hq
  exact (hρ p (hM.2 (Finset.mem_coe.mpr hp))).2 (Finset.mem_coe.mpr hq')

/-- A recipe stays legal under a substitution whose images are legal. -/
theorem RecipeIn.subst {V : Set (Sigma α)} {τ : S.Srt} {M : Term S α τ} (hM : RecipeIn V M)
    (hρ : ∀ p ∈ V, RecipeIn V (ρ p.1 p.2)) : RecipeIn V (M.subst ρ) := hM.subst' hρ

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

/-! ## Rebuilding a system around one item -/

section Replace

variable [Kinds S] [DecidableEq (Sigma α)]

/-- Recipes stay legal when the system offers more. -/
theorem XItem.RecipesOk.mono {Γ Γ' : XSystem S α ι} {it : XItem S α ι}
    (h : xPars Γ ∪ xDed Γ ⊆ xPars Γ' ∪ xDed Γ') (hit : XItem.RecipesOk Γ it) :
    XItem.RecipesOk Γ' it := by
  cases it with
  | know M t => exact RecipeIn.mono h hit
  | solSo X M => exact RecipeIn.mono h hit
  | eqn Zs M N =>
    exact ⟨RecipeIn.mono (Set.union_subset_union_left _ h) hit.1,
      RecipeIn.mono (Set.union_subset_union_left _ h) hit.2⟩
  | _ => trivial

/-- **Rebuilding a system around one item.** The block `Δ` that replaces `it` must be well formed
at its position, introduce nothing the item did not except variables fresh for the whole system,
cover what the item covered, and offer what it offered. -/
theorem xSysWF_replace' {Γ₁ Γ₂ Δ : XSystem S α ι} {it : XItem S α ι} {F : Set (Sigma α)}
    (h : XSysWF (Γ₁ ++ it :: Γ₂))
    (hΔ : ∀ (Δ₁ : XSystem S α ι) (jt : XItem S α ι) (Δ₂ : XSystem S α ι), Δ = Δ₁ ++ jt :: Δ₂ →
      (∀ p ∈ XItem.intro jt, p ∉ xIntro (Γ₁ ++ Δ₁)) ∧
        XItem.ruleVars jt ⊆ xCovered (Γ₁ ++ Δ₁) ∧ XItem.RecipesOk (Γ₁ ++ Δ₁) jt)
    (hnew : xIntro Δ ⊆ XItem.intro it ∪ F)
    (hF : ∀ p ∈ F, p ∉ xIntro (Γ₁ ++ it :: Γ₂))
    (hcov : XItem.covered it ⊆ xCovered (Γ₁ ++ Δ))
    (hlater : ∀ (C₁ : XSystem S α ι) (jt : XItem S α ι) (C₂ : XSystem S α ι),
      Γ₂ = C₁ ++ jt :: C₂ → XItem.RecipesOk (Γ₁ ++ Δ ++ C₁) jt) :
    XSysWF (Γ₁ ++ Δ ++ Γ₂) := by
  refine xSysWF_of_at_pos fun Θ₁ jt Θ₂ hdec => ?_
  rw [List.append_assoc] at hdec
  rcases exists_split_append hdec with ⟨A₁, A₂, hA, hΘ, -⟩ | ⟨B₁, B₂, hB, hΘ, hΘ'⟩
  · subst hΘ
    exact h.at_pos (Γ₂ := A₂ ++ it :: Γ₂) (by rw [hA]; simp)
  · subst hΘ
    rcases exists_split_append hB with ⟨D₁, D₂, hD, hB', -⟩ | ⟨C₁, C₂, hC, hB', hC'⟩
    · rw [hB']
      exact hΔ D₁ jt D₂ hD
    · -- an item after the block: it introduces, covers and offers no less than before
      subst hB'
      obtain ⟨hb, hv, hr⟩ :=
        h.at_pos (Γ₁ := Γ₁ ++ it :: C₁) (it := jt) (Γ₂ := C₂) (by rw [hC]; simp)
      rw [show (it :: C₁ : XSystem S α ι) = [it] ++ C₁ from rfl] at hb hv hr
      have hjt : jt ∈ Γ₁ ++ it :: Γ₂ := by
        rw [hC]
        exact List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..)))
      refine ⟨?_, ?_, ?_⟩
      · intro p hp hc
        simp only [xIntro_append, xIntro_cons, xIntro_nil, Set.union_empty,
          Set.mem_union] at hb hc
        rcases hc with hc | hc | hc
        · exact hb p hp (Or.inl hc)
        · rcases hnew hc with hc' | hc'
          · exact hb p hp (Or.inr (Or.inl hc'))
          · exact hF p hc' (mem_xIntro_of_mem hjt hp)
        · exact hb p hp (Or.inr (Or.inr hc))
      · intro p hp
        have h2 := hv hp
        simp only [xCovered_append, Set.mem_union] at h2 ⊢
        have hcov' : ∀ q, q ∈ XItem.covered it → q ∈ xCovered Γ₁ ∨ q ∈ xCovered Δ := by
          intro q hq
          have := hcov hq
          rw [xCovered_append] at this
          exact this
        have hsingle : ∀ q, q ∈ xCovered [it] → q ∈ XItem.covered it := by
          intro q hq
          simpa [xCovered] using hq
        rcases h2 with h2 | h2 | h2
        · exact Or.inl h2
        · rcases hcov' p (hsingle p h2) with h3 | h3
          exacts [Or.inl h3, Or.inr (Or.inl h3)]
        · exact Or.inr (Or.inr h2)
      · rw [← List.append_assoc]
        exact hlater C₁ jt C₂ hC

/-- The same, when the block offers whatever the item offered: then the items after it keep their
recipes legal by monotonicity. -/
theorem xSysWF_replace {Γ₁ Γ₂ Δ : XSystem S α ι} {it : XItem S α ι} {F : Set (Sigma α)}
    (h : XSysWF (Γ₁ ++ it :: Γ₂))
    (hΔ : ∀ (Δ₁ : XSystem S α ι) (jt : XItem S α ι) (Δ₂ : XSystem S α ι), Δ = Δ₁ ++ jt :: Δ₂ →
      (∀ p ∈ XItem.intro jt, p ∉ xIntro (Γ₁ ++ Δ₁)) ∧
        XItem.ruleVars jt ⊆ xCovered (Γ₁ ++ Δ₁) ∧ XItem.RecipesOk (Γ₁ ++ Δ₁) jt)
    (hnew : xIntro Δ ⊆ XItem.intro it ∪ F)
    (hF : ∀ p ∈ F, p ∉ xIntro (Γ₁ ++ it :: Γ₂))
    (hcov : XItem.covered it ⊆ xCovered (Γ₁ ++ Δ))
    (hoffer : xPars [it] ∪ xDed [it] ⊆ xPars (Γ₁ ++ Δ) ∪ xDed (Γ₁ ++ Δ)) :
    XSysWF (Γ₁ ++ Δ ++ Γ₂) := by
  refine xSysWF_replace' h hΔ hnew hF hcov fun C₁ jt C₂ hC => ?_
  have hr := (h.at_pos (Γ₁ := Γ₁ ++ it :: C₁) (it := jt) (Γ₂ := C₂) (by rw [hC]; simp)).2.2
  rw [show (it :: C₁ : XSystem S α ι) = [it] ++ C₁ from rfl] at hr
  refine XItem.RecipesOk.mono ?_ hr
  have hone : ∀ q : Sigma α, q ∈ xPars [it] ∪ xDed [it] →
      q ∈ xPars (Γ₁ ++ Δ) ∪ xDed (Γ₁ ++ Δ) := fun q hq => hoffer hq
  intro p hp
  have h2 := hone p
  simp only [xPars_append, xDed_append, Set.mem_union] at hp h2 ⊢
  tauto

end Replace

/-! ## Relate and Discard -/

section RelateDiscard

variable [Kinds S] [DecidableEq (Sigma α)]

/-- A splitting of a one-item block. -/
theorem eq_of_singleton_split {β : Type*} {a c : β} {l₁ l₂ : List β}
    (h : [a] = l₁ ++ c :: l₂) : l₁ = [] ∧ c = a ∧ l₂ = [] := by
  cases l₁ with
  | nil =>
    rw [List.nil_append, List.cons.injEq] at h
    exact ⟨rfl, h.1.symm, h.2.symm⟩
  | cons b l₁' =>
    rw [List.cons_append, List.cons.injEq] at h
    exact absurd h.2 (by simp)

/-- **Relate keeps a system well formed**: it appends a fresh constraint, then the equation naming
it — whose two recipes are that constraint's own variable and the rule's recipe, both legal at that
position — then a normalisation condition. -/
theorem XSysWF.relate {Γ : XSystem S α ι} (h : XSysWF Γ) {τ : S.Srt} {X₀ : α τ}
    {M₀ : Term S α τ} {t₀ : Val S α ι τ} (hrule : XRule Γ M₀ t₀)
    (hX₀ : (⟨τ, X₀⟩ : Sigma α) ∉ xIntro Γ) :
    XSysWF (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) := by
  have h1 : XSysWF (Γ ++ [XItem.ded X₀ t₀]) := by
    refine h.snoc (fun p hp => ?_) ?_ trivial
    · rw [XItem.intro_ded, Set.mem_singleton_iff] at hp
      subst hp
      exact hX₀
    · simp [XItem.ruleVars]
  have hX₀mem : (⟨τ, X₀⟩ : Sigma α) ∈ xDed (Γ ++ [XItem.ded X₀ t₀]) :=
    mem_xDed_of_mem (List.mem_append_right _ (List.mem_singleton_self _))
  have h2 : XSysWF ((Γ ++ [XItem.ded X₀ t₀]) ++ [XItem.eqn [] (Term.var X₀) M₀]) := by
    refine h1.snoc (fun p hp => absurd hp (by simp [XItem.intro])) (by simp [XItem.ruleVars]) ?_
    refine ⟨⟨pubTerm_var _, fun p hp => ?_⟩, ?_⟩
    · rw [Finset.mem_coe, Term.varFinset_var, Finset.mem_singleton] at hp
      subst hp
      exact Or.inl (Or.inr hX₀mem)
    · refine RecipeIn.mono ?_ (h.xRecipeOpen_of_xRule hrule)
      intro p hp
      rcases hp with hp | hp
      · exact Or.inl (Or.inl (by rw [xPars_append]; exact Or.inl hp))
      · exact Or.inl (Or.inr (by rw [xDed_append]; exact Or.inl hp))
  have h3 : XSysWF (((Γ ++ [XItem.ded X₀ t₀]) ++ [XItem.eqn [] (Term.var X₀) M₀]) ++
      [XItem.norm t₀]) :=
    h2.snoc (fun p hp => absurd hp (by simp)) (by simp [XItem.ruleVars]) trivial
  have hlist : Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀] =
      ((Γ ++ [XItem.ded X₀ t₀]) ++ [XItem.eqn [] (Term.var X₀) M₀]) ++ [XItem.norm t₀] := by simp
  rw [hlist]
  exact h3

/-- **Discard keeps a system well formed**: the equation that replaces the rule introduces nothing,
covers nothing and offers nothing, and its two recipes are legal at that position — the new one by
the rule's side condition, which is the positional form of the thesis' `N ⪯ M`. -/
theorem XSysWF.discard {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M N : Term S α τ} {t : Val S α ι τ}
    (h : XSysWF (Γ₁ ++ XItem.know M t :: Γ₂)) (hN : XRecipeOpen Γ₁ N) :
    XSysWF (Γ₁ ++ XItem.eqn [] N M :: Γ₂) := by
  have hM : XRecipeOpen Γ₁ M := (h.at_pos rfl).2.2
  have hres := xSysWF_replace (Δ := [XItem.eqn [] N M]) (F := ∅) h ?_ ?_
    (fun p hp => absurd hp (Set.notMem_empty p)) ?_ ?_
  · simpa using hres
  · intro Δ₁ jt Δ₂ hD
    obtain ⟨rfl, rfl, rfl⟩ := eq_of_singleton_split hD
    refine ⟨fun p hp => absurd hp (by simp [XItem.intro]), by simp [XItem.ruleVars], ?_⟩
    rw [List.append_nil]
    exact ⟨RecipeIn.mono Set.subset_union_left hN, RecipeIn.mono Set.subset_union_left hM⟩
  · intro p hp
    rw [xIntro_cons, xIntro_nil] at hp
    exact absurd hp (by simp [XItem.intro])
  · simp [XItem.covered]
  · simp [xPars, xDed, XItem.par, XItem.dedVar]

end RelateDiscard

/-! ## The records a rule appends -/

section Records

variable {μ : Subst S α α} {xs : List (Sigma α)}

theorem xIntro_xRecordsFo : xIntro (xRecordsFo (ι := ι) xs μ) = {p : Sigma α | p ∈ xs} := by
  ext p
  simp only [xIntro, xRecordsFo, Set.mem_iUnion, List.mem_map, exists_prop, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨it, ⟨q, hq, rfl⟩, hp⟩
    rw [XItem.intro_solFo, Set.mem_singleton_iff] at hp
    subst hp
    simpa using hq
  · intro hp
    refine ⟨XItem.solFo p.2 (fun _ => μ p.1 p.2), ⟨p, hp, rfl⟩, ?_⟩
    rw [XItem.intro_solFo]
    simp

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **Appending the records of a unifier keeps a system well formed**, as soon as the variables it
records are new to the system and listed once each. -/
theorem XSysWF.append_records {Γ : XSystem S α ι} (h : XSysWF Γ) (hnd : xs.Nodup)
    (hfresh : ∀ p ∈ xs, p ∉ xIntro Γ) : XSysWF (Γ ++ xRecordsFo xs μ) := by
  refine xSysWF_of_at_pos fun Θ₁ jt Θ₂ hdec => ?_
  rcases exists_split_append hdec with ⟨A₁, A₂, hA, hΘ, -⟩ | ⟨B₁, B₂, hB, hΘ, -⟩
  · subst hΘ
    exact h.at_pos hA
  · subst hΘ
    rw [xRecordsFo] at hB
    obtain ⟨xs₁, p, xs₂, hxs, hB₁, hjt, -⟩ := exists_split_map hB
    refine ⟨fun q hq => ?_, ?_, ?_⟩
    · rw [← hjt, XItem.intro_solFo, Set.mem_singleton_iff] at hq
      have hq' : q = p := by simpa using hq
      subst hq'
      rw [← hB₁]
      intro hc
      rw [show (xs₁.map fun r : Sigma α => XItem.solFo r.2 (fun _ => μ r.1 r.2))
          = xRecordsFo (ι := ι) xs₁ μ from rfl, xIntro_append, xIntro_xRecordsFo] at hc
      rcases hc with hc | hc
      · exact hfresh q (by rw [hxs]; exact List.mem_append_right _ (List.mem_cons_self ..)) hc
      · rw [hxs, List.nodup_append] at hnd
        have hc' : q ∈ xs₁ := hc
        exact hnd.2.2 q hc' q (List.mem_cons_self ..) rfl
    · rw [← hjt]
      simp [XItem.ruleVars]
    · rw [← hjt]
      trivial

end Records

/-! ## Constrain -/

section Constrain

variable [Kinds S] [DecidableEq (Sigma α)] {μ : Subst S α α} {xs : List (Sigma α)}

/-- **Constrain keeps a system well formed**: it deletes an equality constraint — which introduced,
covered and offered nothing — normalises one of its sides at the end, and applies the unifier. -/
theorem XSysWF.constrain {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {u v : Val S α ι τ}
    (h : XSysWF (Γ₁ ++ XItem.eq u v :: Γ₂)) (hnd : xs.Nodup)
    (hfresh : ∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ XItem.eq u v :: Γ₂)) :
    XSysWF (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) := by
  have h1 : XSysWF (Γ₁ ++ Γ₂) := by
    have hrep := xSysWF_replace (Δ := ([] : XSystem S α ι)) (F := ∅) h ?_ ?_
      (fun p hp => absurd hp (Set.notMem_empty p)) ?_ ?_
    · simpa using hrep
    · intro Δ₁ jt Δ₂ hD
      exact absurd hD.symm (by simp)
    · simp
    · simp [XItem.covered]
    · simp [xPars, xDed, XItem.par, XItem.dedVar]
  have h2 : XSysWF ((Γ₁ ++ Γ₂) ++ [XItem.norm u]) :=
    h1.snoc (fun p hp => absurd hp (by simp)) (by simp [XItem.ruleVars]) trivial
  have hsub : xIntro ((Γ₁ ++ Γ₂) ++ [XItem.norm u]) ⊆ xIntro (Γ₁ ++ XItem.eq u v :: Γ₂) := by
    intro q hq
    simp only [xIntro_append, xIntro_cons, xIntro_nil, XItem.intro_norm, XItem.intro_eq,
      Set.union_empty, Set.empty_union, Set.mem_union] at hq ⊢
    exact hq
  refine (h2.substFo μ).append_records hnd fun p hp hc => ?_
  rw [xIntro_substFo] at hc
  exact hfresh p hp (hsub hc)

end Constrain

/-! ## What a system offers, and what a one-point substitution hides -/

section Offers

theorem xPars_subset_xBound (Γ : XSystem S α ι) : xPars Γ ⊆ xBound Γ := by
  intro p hp
  obtain ⟨it, hit, heq⟩ := List.mem_map.mp hp
  refine List.mem_map.mpr ⟨it, hit, ?_⟩
  cases it <;> simp_all [XItem.par, XItem.bound]

theorem xDed_subset_xBound (Γ : XSystem S α ι) : xDed Γ ⊆ xBound Γ := by
  intro p hp
  obtain ⟨it, hit, heq⟩ := List.mem_map.mp hp
  refine List.mem_map.mpr ⟨it, hit, ?_⟩
  cases it <;> simp_all [XItem.dedVar, XItem.bound]

/-- **A one-point substitution hides the variable it moves**, as soon as it does not put it back. -/
theorem not_mem_varFinset_subst [DecidableEq (Sigma α)] {ρ : Subst S α α} {p : Sigma α}
    (hρ : ∀ q : Sigma α, p ∉ (ρ q.1 q.2).varFinset) {τ : S.Srt} (M : Term S α τ) :
    p ∉ (M.subst ρ).varFinset := by
  rw [Term.varFinset_subst]
  intro hc
  obtain ⟨q, -, hq⟩ := Finset.mem_biUnion.mp hc
  exact hρ q hq

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **A bound variable is bound nowhere else**, before or after. -/
theorem not_mem_xBound_of_bound {Γ₁ Γ₂ : XSystem S α ι} {it : XItem S α ι} {p : Sigma α}
    (h : XSysWF (Γ₁ ++ it :: Γ₂)) (hb : XItem.bound it = some p) :
    p ∉ xBound Γ₁ ∧ p ∉ xBound Γ₂ := by
  refine ⟨fun hc => (h.at_pos rfl).1 p (XItem.mem_intro_of_bound hb)
    (xBound_subset_xIntro _ hc), fun hc => ?_⟩
  obtain ⟨jt, hjt, heq⟩ := List.mem_map.mp hc
  obtain ⟨A₁, A₂, hA⟩ := List.append_of_mem hjt
  exact h.bound_ne (Γ₁ := Γ₁) (Γ₂ := A₁) (Γ₃ := A₂) (by rw [hA]) hb heq

/-- A recipe legal in one place stays legal in another that offers as much, bar one variable it does
not mention. -/
theorem RecipeIn.of_subset_insert {V V' : Set (Sigma α)} {p : Sigma α} {τ : S.Srt}
    {M : Term S α τ} (hM : RecipeIn V M) (hsub : V ⊆ V' ∪ {p}) (hp : p ∉ M.varFinset) :
    RecipeIn V' M := by
  refine ⟨hM.1, fun q hq => ?_⟩
  rcases hsub (hM.2 hq) with h | h
  · exact h
  · rw [Set.mem_singleton_iff] at h
    subst h
    exact absurd (Finset.mem_coe.mp hq) hp

end Offers

/-! ## Two items of a well-formed system introduce nothing in common -/

section Intro

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **A well-formed system introduces each variable once.** -/
theorem XSysWF.intro_ne {Γ : XSystem S α ι} (h : XSysWF Γ) {Γ₁ Γ₂ Γ₃ : XSystem S α ι}
    {it it' : XItem S α ι} (hdec : Γ = Γ₁ ++ it :: (Γ₂ ++ it' :: Γ₃)) {p : Sigma α}
    (hp : p ∈ XItem.intro it) (hp' : p ∈ XItem.intro it') : False := by
  obtain ⟨hb, -, -⟩ := h.at_pos (Γ₁ := Γ₁ ++ it :: Γ₂) (it := it') (Γ₂ := Γ₃) (by rw [hdec]; simp)
  exact hb p hp' (mem_xIntro_of_mem (List.mem_append_right _ (List.mem_cons_self ..)) hp)

/-- So what an item introduces is introduced neither before nor after it. -/
theorem not_mem_xIntro_of_intro {Γ₁ Γ₂ : XSystem S α ι} {it : XItem S α ι} {p : Sigma α}
    (h : XSysWF (Γ₁ ++ it :: Γ₂)) (hp : p ∈ XItem.intro it) :
    p ∉ xIntro Γ₁ ∧ p ∉ xIntro Γ₂ := by
  refine ⟨(h.at_pos rfl).1 p hp, fun hc => ?_⟩
  obtain ⟨jt, hjt, hp'⟩ := Set.mem_iUnion₂.mp hc
  obtain ⟨A₁, A₂, hA⟩ := List.append_of_mem hjt
  exact h.intro_ne (Γ₁ := Γ₁) (Γ₂ := A₁) (Γ₃ := A₂) (by rw [hA]) hp hp'

end Intro

/-! ## Well-formedness of a system whose recipes a rule has substituted -/

section SubstSoPos

variable [Kinds S] [DecidableEq (Sigma α)] {ρ : Subst S α α}

/-- **Every position of the new system, checked against the old.** The values and the variables an
item binds are untouched by a second-order substitution, so only the recipes have to be read in the
new system. -/
theorem xSysWF_substSo_of_at_pos {T : XSystem S α ι}
    (h : ∀ (T₁ : XSystem S α ι) (it : XItem S α ι) (T₂ : XSystem S α ι), T = T₁ ++ it :: T₂ →
      (∀ p ∈ XItem.intro it, p ∉ xIntro T₁) ∧ XItem.ruleVars it ⊆ xCovered T₁ ∧
        XItem.RecipesOk (xSubstSo ρ T₁) (XItem.substSo ρ it)) :
    XSysWF (xSubstSo ρ T) := by
  refine xSysWF_of_at_pos fun Δ₁ jt Δ₂ hdec => ?_
  obtain ⟨T₁, it, T₂, hT, rfl, rfl, rfl⟩ := exists_split_substSo hdec
  obtain ⟨hb, hv, hr⟩ := h T₁ it T₂ hT
  refine ⟨?_, ?_, hr⟩
  · intro p hp
    rw [XItem.intro_substSo] at hp
    rw [xIntro_substSo]
    exact hb p hp
  · rw [XItem.ruleVars_substSo, xCovered_substSo]
    exact hv

end SubstSoPos

/-! ## The shape of a pre-resolution step -/

section Resolve

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **A pre-resolution step keeps a system well formed.** The constraint on `X` becomes a block that
records a recipe `M` for it — `Coalesce` the earlier constraint's variable, `Imitate` the public
symbol over fresh variables the block itself introduces, `Project` the environment rule's recipe —
and the substitution `{X ↦ M}` repairs every recipe that named `X`, because `M` is legal where the
block ends. -/
theorem xSysWF_resolve {Δ₁ Γ₃ B : XSystem S α ι} {τ : S.Srt} {X : α τ} {t : Val S α ι τ}
    {M : Term S α τ} {F : Set (Sigma α)}
    (h : XSysWF (Δ₁ ++ XItem.ded X t :: Γ₃))
    (hM : RecipeIn (xPars (Δ₁ ++ B) ∪ xDed (Δ₁ ++ B)) M)
    (hB : ∀ (B₁ : XSystem S α ι) (jt : XItem S α ι) (B₂ : XSystem S α ι), B = B₁ ++ jt :: B₂ →
      (∀ p ∈ XItem.intro jt, p ∉ xIntro (Δ₁ ++ B₁)) ∧
        XItem.ruleVars jt ⊆ xCovered (Δ₁ ++ B₁) ∧
        XItem.RecipesOk (xSubstSo (oneSubst X M) (Δ₁ ++ B₁))
          (XItem.substSo (oneSubst X M) jt))
    (hnew : xIntro B ⊆ {(⟨τ, X⟩ : Sigma α)} ∪ F)
    (hF : ∀ p ∈ F, p ∉ xIntro (Δ₁ ++ XItem.ded X t :: Γ₃))
    (hcov : Val.vars t ⊆ xCovered (Δ₁ ++ B)) :
    XSysWF (xSubstSo (oneSubst X M) (Δ₁ ++ B ++ Γ₃)) := by
  classical
  obtain ⟨hXΔ₁, hXΓ₃⟩ := not_mem_xIntro_of_intro h (it := XItem.ded X t) (p := ⟨τ, X⟩)
    (by rw [XItem.intro_ded]; rfl)
  -- the recipes of one item, substituted and read in the new system
  have key : ∀ (P P' : XSystem S α ι) (jt : XItem S α ι),
      xPars P ∪ xDed P ⊆ (xPars P' ∪ xDed P') ∪ {(⟨τ, X⟩ : Sigma α)} →
      ((⟨τ, X⟩ : Sigma α) ∈ xPars P ∪ xDed P →
        RecipeIn (xPars P' ∪ xDed P') M) →
      (⟨τ, X⟩ : Sigma α) ∉ XItem.intro jt → XItem.RecipesOk P jt →
      XItem.RecipesOk (xSubstSo (oneSubst X M) P') (XItem.substSo (oneSubst X M) jt) := by
    intro P P' jt hsub hXM hjt hr
    have hleg : ∀ V : Set (Sigma α), xPars P' ∪ xDed P' ⊆ V →
        ∀ p ∈ xPars P ∪ xDed P, RecipeIn V (oneSubst X M p.1 p.2) := by
      intro V hV p hp
      by_cases hpX : p = (⟨τ, X⟩ : Sigma α)
      · have hXmem : (⟨τ, X⟩ : Sigma α) ∈ xPars P ∪ xDed P := by rw [← hpX]; exact hp
        subst hpX
        dsimp only
        rw [oneSubst_self]
        exact RecipeIn.mono hV (hXM hXmem)
      · rw [oneSubst_of_ne _ _ _ (fun hc => hpX (by rw [← hc]))]
        refine ⟨pubTerm_var _, fun q hq => ?_⟩
        rw [Finset.mem_coe, Term.varFinset_var, Finset.mem_singleton] at hq
        subst hq
        rcases hsub hp with hp' | hp'
        · exact hV hp'
        · exact absurd (Set.mem_singleton_iff.mp hp') hpX
    cases jt with
    | know N u =>
      change RecipeIn (xPars (xSubstSo (oneSubst X M) P') ∪ xDed (xSubstSo (oneSubst X M) P'))
        (N.subst (oneSubst X M))
      rw [xPars_substSo, xDed_substSo]
      exact hr.subst' (hleg _ subset_rfl)
    | solSo Y N =>
      change RecipeIn (xPars (xSubstSo (oneSubst X M) P') ∪ xDed (xSubstSo (oneSubst X M) P'))
        (N.subst (oneSubst X M))
      rw [xPars_substSo, xDed_substSo]
      exact hr.subst' (hleg _ subset_rfl)
    | eqn Zs N₁ N₂ =>
      have hZ : ∀ p ∈ (xPars P ∪ xDed P) ∪ {q : Sigma α | q ∈ Zs},
          RecipeIn ((xPars P' ∪ xDed P') ∪ {q : Sigma α | q ∈ Zs}) (oneSubst X M p.1 p.2) := by
        intro p hp
        rcases hp with hp | hp
        · exact hleg _ Set.subset_union_left p hp
        · have hpX : p ≠ (⟨τ, X⟩ : Sigma α) := fun hc => hjt (by rw [← hc]; exact hp)
          rw [oneSubst_of_ne _ _ _ (fun hc => hpX (by rw [← hc]))]
          refine ⟨pubTerm_var _, fun q hq => ?_⟩
          rw [Finset.mem_coe, Term.varFinset_var, Finset.mem_singleton] at hq
          subst hq
          exact Or.inr hp
      exact ⟨by
        change RecipeIn ((xPars (xSubstSo (oneSubst X M) P') ∪
          xDed (xSubstSo (oneSubst X M) P')) ∪ {q : Sigma α | q ∈ Zs}) (N₁.subst (oneSubst X M))
        rw [xPars_substSo, xDed_substSo]
        exact hr.1.subst' hZ, by
        change RecipeIn ((xPars (xSubstSo (oneSubst X M) P') ∪
          xDed (xSubstSo (oneSubst X M) P')) ∪ {q : Sigma α | q ∈ Zs}) (N₂.subst (oneSubst X M))
        rw [xPars_substSo, xDed_substSo]
        exact hr.2.subst' hZ⟩
    | _ => trivial
  rw [List.append_assoc]
  refine xSysWF_substSo_of_at_pos fun T₁ it T₂ hT => ?_
  rcases exists_split_append hT with ⟨A₁, A₂, hA, hT₁, -⟩ | ⟨B₁, B₂, hB', hT₁, -⟩
  · -- an item before the constraint the rule resolves
    rw [hT₁]
    obtain ⟨hb, hv, hr⟩ :=
      h.at_pos (Γ₁ := A₁) (it := it) (Γ₂ := A₂ ++ XItem.ded X t :: Γ₃) (by rw [hA]; simp)
    have hXA₁ : (⟨τ, X⟩ : Sigma α) ∉ xPars A₁ ∪ xDed A₁ := by
      intro hc
      refine hXΔ₁ (xBound_subset_xIntro _ ?_)
      have hA₁ : A₁ ⊆ Δ₁ := by rw [hA]; exact fun q hq => List.mem_append_left _ hq
      rcases hc with hc | hc
      · exact List.mem_map.mpr (by
          obtain ⟨jt, hjt, heq⟩ := List.mem_map.mp (xPars_subset_xBound _ hc)
          exact ⟨jt, hA₁ hjt, heq⟩)
      · exact List.mem_map.mpr (by
          obtain ⟨jt, hjt, heq⟩ := List.mem_map.mp (xDed_subset_xBound _ hc)
          exact ⟨jt, hA₁ hjt, heq⟩)
    refine ⟨hb, hv, key A₁ A₁ it Set.subset_union_left (fun hc => absurd hc hXA₁) ?_ hr⟩
    exact fun hc => h.intro_ne (Γ₁ := A₁) (Γ₂ := A₂) (Γ₃ := Γ₃) (it := it)
      (it' := XItem.ded X t) (by rw [hA]; simp) hc (by rw [XItem.intro_ded]; rfl)
  · rw [hT₁]
    rcases exists_split_append hB' with ⟨C₁, C₂, hC, hB₁, -⟩ | ⟨D₁, D₂, hD, hB₁, -⟩
    · -- an item of the block
      rw [hB₁]
      exact hB C₁ it C₂ hC
    · -- an item after the block
      rw [hB₁]
      obtain ⟨hb, hv, hr⟩ := h.at_pos (Γ₁ := Δ₁ ++ [XItem.ded X t] ++ D₁) (it := it) (Γ₂ := D₂)
        (by rw [hD]; simp)
      have hmem : it ∈ Δ₁ ++ XItem.ded X t :: Γ₃ := by
        rw [hD]
        exact List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_cons_self ..)))
      refine ⟨fun p hp => ?_, fun p hp => ?_, ?_⟩
      · have hb' := hb p hp
        have hnp : p ∈ xIntro B → p = (⟨τ, X⟩ : Sigma α) ∨ p ∈ F := by
          intro hq
          rcases hnew hq with hq' | hq'
          · exact Or.inl (Set.mem_singleton_iff.mp hq')
          · exact Or.inr hq'
        have hFp : p ∈ F → False := fun hc => hF p hc (mem_xIntro_of_mem hmem hp)
        simp only [xIntro_append, xIntro_singleton, XItem.intro_ded, Set.mem_union,
          Set.mem_singleton_iff] at hb' ⊢
        tauto
      · have hv' := hv hp
        have hcovp : p ∈ Val.vars t → p ∈ xCovered Δ₁ ∨ p ∈ xCovered B := by
          intro hq
          have hq' := hcov hq
          rw [xCovered_append] at hq'
          exact hq'
        simp only [xCovered_append, xCovered_singleton, XItem.covered, Set.mem_union] at hv' ⊢
        tauto
      · refine key (Δ₁ ++ [XItem.ded X t] ++ D₁) (Δ₁ ++ (B ++ D₁)) it ?_ (fun _ => ?_) ?_ hr
        · intro p hp
          simp only [xPars_append, xDed_append, xPars_ded, xDed_ded, Set.union_empty,
            Set.mem_union, Set.mem_singleton_iff] at hp ⊢
          tauto
        · refine RecipeIn.mono ?_ hM
          intro q hq
          simp only [xPars_append, xDed_append, Set.mem_union] at hq ⊢
          tauto
        · exact fun hc => h.intro_ne (Γ₁ := Δ₁) (Γ₂ := D₁) (Γ₃ := D₂) (it := XItem.ded X t)
            (it' := it) (by rw [hD]) (by rw [XItem.intro_ded]; rfl) hc

end Resolve

/-! ## Coalesce and Project -/

section CoalesceProject

variable [Kinds S] [DecidableEq (Sigma α)] {μ : Subst S α α} {xs : List (Sigma α)}

/-- **Coalesce keeps a system well formed**: the recipe it records for the constraint it resolves is
the earlier constraint's own variable. -/
theorem xSysWF_coalesce {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ} {t : Val S α ι τ}
    (hne : (⟨τ, X₁⟩ : Sigma α) ≠ ⟨τ, X₂⟩)
    (h : XSysWF (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))) :
    XSysWF (xSubstSo (oneSubst X₂ (Term.var X₁))
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) := by
  have hsrc : XSysWF ((Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.ded X₂ t :: Γ₃) := by
    rw [show (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.ded X₂ t :: Γ₃
      = Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) by simp]
    exact h
  have hX₁ : XItem.ded X₁ t ∈ Γ₁ ++ XItem.ded X₁ t :: Γ₂ :=
    List.mem_append_right _ (List.mem_cons_self ..)
  have hX₁ded : (⟨τ, X₁⟩ : Sigma α) ∈ xDed ((Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++
      [XItem.solSo X₂ (Term.var X₁)]) := by
    rw [xDed_append]
    exact Or.inl (mem_xDed_of_mem hX₁)
  have hM : RecipeIn (xPars ((Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ [XItem.solSo X₂ (Term.var X₁)]) ∪
      xDed ((Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ [XItem.solSo X₂ (Term.var X₁)]))
      (Term.var X₁) := by
    refine ⟨pubTerm_var _, fun q hq => ?_⟩
    rw [Finset.mem_coe, Term.varFinset_var, Finset.mem_singleton] at hq
    subst hq
    exact Or.inr hX₁ded
  have hres := xSysWF_resolve (B := [XItem.solSo X₂ (Term.var X₁)]) (F := ∅) hsrc hM ?_ ?_
    (fun p hp => absurd hp (Set.notMem_empty p)) ?_
  · rw [show (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ [XItem.solSo X₂ (Term.var X₁)] ++ Γ₃
      = Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃) by simp] at hres
    exact hres
  · -- the record the rule writes
    intro B₁ jt B₂ hB
    obtain ⟨rfl, rfl, rfl⟩ := eq_of_singleton_split hB
    rw [List.append_nil]
    refine ⟨fun p hp => ?_, by simp [XItem.ruleVars], ?_⟩
    · rw [XItem.intro_solSo, Set.mem_singleton_iff] at hp
      subst hp
      exact (not_mem_xIntro_of_intro hsrc (it := XItem.ded X₂ t) (p := ⟨τ, X₂⟩)
        (by rw [XItem.intro_ded]; rfl)).1
    · change RecipeIn (xPars (xSubstSo (oneSubst X₂ (Term.var X₁)) (Γ₁ ++ XItem.ded X₁ t :: Γ₂)) ∪
        xDed (xSubstSo (oneSubst X₂ (Term.var X₁)) (Γ₁ ++ XItem.ded X₁ t :: Γ₂)))
        ((Term.var X₁).subst (oneSubst X₂ (Term.var X₁)))
      rw [xPars_substSo, xDed_substSo, Term.subst_var,
        oneSubst_of_ne X₂ (Term.var X₁) X₁ (fun hc => hne hc)]
      refine ⟨pubTerm_var _, fun q hq => ?_⟩
      rw [Finset.mem_coe, Term.varFinset_var, Finset.mem_singleton] at hq
      subst hq
      exact Or.inr (mem_xDed_of_mem hX₁)
  · simp
  · rw [xCovered_append]
    exact fun p hp => Or.inl (subset_xCovered_of_mem hX₁ hp)

/-- **Project keeps a system well formed**: the recipe it records is the environment rule's own,
legal at the constraint's position by the rule's side condition. -/
theorem xSysWF_project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {t : Val S α ι τ}
    {M : Term S α τ} (h : XSysWF (Γ₁ ++ XItem.ded X t :: Γ₂)) (hleg : XRecipeOpen Γ₁ M)
    (hcov : Val.vars t ⊆ xCovered Γ₁) (hnd : xs.Nodup)
    (hfresh : ∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ XItem.ded X t :: Γ₂)) :
    XSysWF (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
      xRecordsFo xs μ) := by
  have hM : RecipeIn (xPars (Γ₁ ++ [XItem.solSo X M]) ∪ xDed (Γ₁ ++ [XItem.solSo X M])) M := by
    refine RecipeIn.mono ?_ hleg
    intro q hq
    rw [xPars_append, xDed_append]
    rcases hq with hq | hq
    · exact Or.inl (Or.inl hq)
    · exact Or.inr (Or.inl hq)
  have hres := xSysWF_resolve (B := [XItem.solSo X M]) (F := ∅) h hM ?_ ?_
    (fun p hp => absurd hp (Set.notMem_empty p)) ?_
  · have hlist : Γ₁ ++ [XItem.solSo X M] ++ Γ₂ = Γ₁ ++ XItem.solSo X M :: Γ₂ := by simp
    rw [hlist] at hres
    refine (hres.substFo μ).append_records hnd fun p hp hc => ?_
    rw [xIntro_substFo, xIntro_substSo] at hc
    refine hfresh p hp ?_
    simp only [xIntro_append, xIntro_cons, XItem.intro_solSo, XItem.intro_ded,
      Set.mem_union] at hc ⊢
    exact hc
  · intro B₁ jt B₂ hB
    obtain ⟨rfl, rfl, rfl⟩ := eq_of_singleton_split hB
    rw [List.append_nil]
    refine ⟨fun p hp => ?_, by simp [XItem.ruleVars], ?_⟩
    · rw [XItem.intro_solSo, Set.mem_singleton_iff] at hp
      subst hp
      exact (not_mem_xIntro_of_intro h (it := XItem.ded X t) (p := ⟨τ, X⟩)
        (by rw [XItem.intro_ded]; rfl)).1
    · change RecipeIn (xPars (xSubstSo (oneSubst X M) Γ₁) ∪ xDed (xSubstSo (oneSubst X M) Γ₁))
        (M.subst (oneSubst X M))
      rw [xPars_substSo, xDed_substSo]
      refine hleg.subst' fun q hq => ?_
      by_cases hqX : q = (⟨τ, X⟩ : Sigma α)
      · exact absurd (hqX ▸ hq) (fun hc => (not_mem_xIntro_of_intro h (it := XItem.ded X t)
          (p := ⟨τ, X⟩) (by rw [XItem.intro_ded]; rfl)).1
          (by
            rcases hc with hc | hc
            · exact xBound_subset_xIntro _ (xPars_subset_xBound _ hc)
            · exact xBound_subset_xIntro _ (xDed_subset_xBound _ hc)))
      · rw [oneSubst_of_ne _ _ _ (fun hc => hqX (by rw [← hc]))]
        refine ⟨pubTerm_var _, fun r hr => ?_⟩
        rw [Finset.mem_coe, Term.varFinset_var, Finset.mem_singleton] at hr
        subst hr
        exact hq
  · simp
  · rw [xCovered_append]
    exact fun p hp => Or.inl (hcov hp)

end CoalesceProject

/-! ## Imitate -/

section Imitate

variable [DecidableEq (Sigma α)]

/-- The variables of a value read as an application are those of its arguments. -/
theorem Val.vars_app {τ : S.Srt} {f : S.Op} {hf : S.resSort f = τ}
    (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)) :
    Val.vars (fun j => Term.app f hf fun i => ts i j) = ⋃ i, Val.vars (ts i) := by
  ext p
  simp only [Val.vars, Set.mem_iUnion, Finset.mem_coe, Term.varFinset_app, Finset.mem_biUnion,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, i, hp⟩
    exact ⟨i, j, hp⟩
  · rintro ⟨i, j, hp⟩
    exact ⟨j, i, hp⟩

variable [Kinds S]

/-- **Imitate keeps a system well formed**: the recipe it records is the public symbol applied to
the fresh variables its own block introduces, and the constraints of that block cover exactly what
the constraint it resolved covered. -/
theorem xSysWF_imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} (hpub : Kinds.Pub f) {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hXs : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉
      xIntro (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hXsnd : ∀ i j, (⟨S.argSort f i, Xs i⟩ : Sigma α) = ⟨S.argSort f j, Xs j⟩ → i = j)
    (h : XSysWF (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)) :
    XSysWF (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
      (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)) := by
  classical
  have hXsX : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ≠ ⟨τ, X⟩ := fun i => ne_of_fresh_ded (hXs i)
  have hXsded : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α)
      ∈ xDed (List.ofFn fun i => XItem.ded (Xs i) (ts i) : XSystem S α ι) := fun i =>
    mem_xDed_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩)
  -- the recipe the block records, and the fact that the substitution leaves it alone
  have hMfix : (Term.app f hf fun i => Term.var (Xs i)).subst
      (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
      = Term.app f hf fun i => Term.var (Xs i) := by
    rw [Term.subst_app]
    refine congrArg (Term.app f hf) (funext fun i => ?_)
    rw [Term.subst_var, oneSubst_of_ne _ _ _ (hXsX i)]
  have hMpub : PubTerm (Term.app f hf fun i => Term.var (Xs i)) := by
    intro g hg
    rcases hg.app_inv with rfl | ⟨i, hi⟩
    · exact hpub
    · exact pubTerm_var _ g hi
  have hMleg : ∀ Δ : XSystem S α ι,
      xDed (List.ofFn fun i => XItem.ded (Xs i) (ts i) : XSystem S α ι) ⊆ xPars Δ ∪ xDed Δ →
      RecipeIn (xPars Δ ∪ xDed Δ) (Term.app f hf fun i => Term.var (Xs i)) := by
    intro Δ hΔ
    refine ⟨hMpub, fun q hq => ?_⟩
    rw [Finset.mem_coe, Term.varFinset_app, Finset.mem_biUnion] at hq
    obtain ⟨i, -, hq'⟩ := hq
    rw [Term.varFinset_var, Finset.mem_singleton] at hq'
    subst hq'
    exact hΔ (hXsded i)
  have hXΓ₁ : (⟨τ, X⟩ : Sigma α) ∉ xIntro Γ₁ :=
    (not_mem_xIntro_of_intro h (it := XItem.ded X (fun j => Term.app f hf fun i => ts i j))
      (p := ⟨τ, X⟩) (by rw [XItem.intro_ded]; rfl)).1
  have hXofFn : (⟨τ, X⟩ : Sigma α) ∉
      xIntro (List.ofFn fun i => XItem.ded (Xs i) (ts i) : XSystem S α ι) := by
    intro hc
    obtain ⟨it, hit, hp⟩ := Set.mem_iUnion₂.mp hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hit
    rw [XItem.intro_ded, Set.mem_singleton_iff] at hp
    exact hXsX i hp.symm
  have hres := xSysWF_resolve
    (B := (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
      [XItem.solSo X (Term.app f hf fun i => Term.var (Xs i))])
    (M := Term.app f hf fun i => Term.var (Xs i))
    (F := {p : Sigma α | ∃ i, p = ⟨S.argSort f i, Xs i⟩}) h ?_ ?_ ?_ ?_ ?_
  · rw [show Γ₁ ++ ((List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
      [XItem.solSo X (Term.app f hf fun i => Term.var (Xs i))]) ++ Γ₂
      = Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂ by simp] at hres
    exact hres
  · -- the recipe is legal where the block ends
    refine hMleg _ fun q hq => ?_
    simp only [xPars_append, xDed_append, Set.mem_union]
    tauto
  · -- every item of the block
    intro B₁ jt B₂ hB
    rcases exists_split_append hB with ⟨I₁, I₂, hI, hB₁, -⟩ | ⟨J₁, J₂, hJ, hB₁, -⟩
    · -- one of the fresh constraints
      rw [List.ofFn_eq_map] at hI
      obtain ⟨K₁, i, K₂, hK, hK₁, hjt, -⟩ := exists_split_map hI
      have hiK₁ : i ∉ K₁ := by
        have hnd := List.nodup_finRange (S.arity f)
        rw [hK, List.nodup_append] at hnd
        exact fun hc => hnd.2.2 i hc i (List.mem_cons_self ..) rfl
      refine ⟨fun p hp => ?_, ?_, ?_⟩
      · rw [← hjt, XItem.intro_ded, Set.mem_singleton_iff] at hp
        subst hp
        rw [hB₁, ← hK₁, xIntro_append]
        intro hc
        rcases hc with hc | hc
        · exact hXs i (by rw [xIntro_append]; exact Or.inl hc)
        · obtain ⟨it, hit, hp'⟩ := Set.mem_iUnion₂.mp hc
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hit
          rw [XItem.intro_ded, Set.mem_singleton_iff] at hp'
          exact hiK₁ (hXsnd i j hp' ▸ hj)
      · rw [← hjt]
        simp [XItem.ruleVars]
      · rw [← hjt]
        trivial
    · -- the record the rule writes
      obtain ⟨rfl, rfl, rfl⟩ := eq_of_singleton_split hJ
      rw [hB₁, List.append_nil]
      refine ⟨fun p hp => ?_, by simp [XItem.ruleVars], ?_⟩
      · rw [XItem.intro_solSo, Set.mem_singleton_iff] at hp
        subst hp
        rw [xIntro_append]
        intro hc
        rcases hc with hc | hc
        exacts [hXΓ₁ hc, hXofFn hc]
      · change RecipeIn (xPars (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
            (Γ₁ ++ List.ofFn fun i => XItem.ded (Xs i) (ts i))) ∪
          xDed (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
            (Γ₁ ++ List.ofFn fun i => XItem.ded (Xs i) (ts i))))
          ((Term.app f hf fun i => Term.var (Xs i)).subst
            (oneSubst X (Term.app f hf fun i => Term.var (Xs i))))
        rw [xPars_substSo, xDed_substSo, hMfix]
        refine hMleg _ fun q hq => ?_
        simp only [xPars_append, xDed_append, Set.mem_union]
        tauto
  · -- the block introduces the fresh variables and the one it resolves
    intro p hp
    rw [xIntro_append] at hp
    rcases hp with hp | hp
    · obtain ⟨it, hit, hp'⟩ := Set.mem_iUnion₂.mp hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hit
      rw [XItem.intro_ded, Set.mem_singleton_iff] at hp'
      exact Or.inr ⟨i, hp'⟩
    · rw [xIntro_singleton, XItem.intro_solSo] at hp
      exact Or.inl hp
  · -- and those are fresh for the whole system
    rintro p ⟨i, rfl⟩
    exact hXs i
  · -- the fresh constraints cover what the resolved one covered
    rw [Val.vars_app, xCovered_append]
    refine Set.iUnion_subset fun i => ?_
    refine fun q hq => Or.inr ?_
    rw [xCovered_append]
    exact Or.inl (subset_xCovered_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩) hq)

end Imitate

/-! ## What the replacement of `Narrowing` does to a position -/

section Narrows

variable {ρ : ElemRepl S α}

theorem XItem.par_narrows {it jt : XItem S α ι} (h : XItem.Narrows ρ it jt) :
    jt.par = it.par := by cases h <;> rfl

theorem XItem.dedVar_narrows {it jt : XItem S α ι} (h : XItem.Narrows ρ it jt) :
    jt.dedVar = it.dedVar := by cases h <;> rfl

theorem XItem.intro_narrows {it jt : XItem S α ι} (h : XItem.Narrows ρ it jt) :
    jt.intro = it.intro := by cases h <;> rfl

/-- A splitting of the system the replacement produces comes from a splitting of the system. -/
theorem exists_split_forall₂ {β γ : Type*} {R : β → γ → Prop} : ∀ {as : List β} {bs : List γ},
    List.Forall₂ R as bs → ∀ {m₁ : List γ} {c : γ} {m₂ : List γ}, bs = m₁ ++ c :: m₂ →
    ∃ (l₁ : List β) (a : β) (l₂ : List β), as = l₁ ++ a :: l₂ ∧ List.Forall₂ R l₁ m₁ ∧ R a c ∧
      List.Forall₂ R l₂ m₂
  | _, _, .nil, m₁, c, m₂, hdec => absurd hdec.symm (by simp)
  | _, _, .cons hhd htl, m₁, c, m₂, hdec => by
    cases m₁ with
    | nil =>
      rw [List.nil_append, List.cons.injEq] at hdec
      obtain ⟨rfl, rfl⟩ := hdec
      exact ⟨[], _, _, rfl, .nil, hhd, htl⟩
    | cons d m₁' =>
      rw [List.cons_append, List.cons.injEq] at hdec
      obtain ⟨rfl, hdec'⟩ := hdec
      obtain ⟨l₁, a, l₂, rfl, h₁, h₂, h₃⟩ := exists_split_forall₂ htl hdec'
      exact ⟨_ :: l₁, a, l₂, rfl, .cons hhd h₁, h₂, h₃⟩

/-- The replacement changes no parameter, no constraint variable, and nothing a system
introduces. -/
theorem map_forall₂_eq {f : XItem S α ι → Option (Sigma α)}
    (hf : ∀ it jt : XItem S α ι, XItem.Narrows ρ it jt → f jt = f it) :
    ∀ {B A : XSystem S α ι}, List.Forall₂ (XItem.Narrows ρ) B A → A.map f = B.map f
  | _, _, .nil => rfl
  | _, _, .cons hhd htl => by
    rw [List.map_cons, List.map_cons, hf _ _ hhd, map_forall₂_eq hf htl]

theorem xPars_forall₂ {B A : XSystem S α ι} (h : List.Forall₂ (XItem.Narrows ρ) B A) :
    xPars A = xPars B := by
  ext p
  rw [xPars, xPars, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    map_forall₂_eq (fun _ _ => XItem.par_narrows) h]

theorem xDed_forall₂ {B A : XSystem S α ι} (h : List.Forall₂ (XItem.Narrows ρ) B A) :
    xDed A = xDed B := by
  ext p
  rw [xDed, xDed, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    map_forall₂_eq (fun _ _ => XItem.dedVar_narrows) h]

theorem xIntro_forall₂ : ∀ {B A : XSystem S α ι}, List.Forall₂ (XItem.Narrows ρ) B A →
    xIntro A = xIntro B
  | _, _, .nil => rfl
  | _, _, .cons hhd htl => by
    rw [xIntro_cons, xIntro_cons, XItem.intro_narrows hhd, xIntro_forall₂ htl]

variable [DecidableEq (Sigma α)]

/-- And, on a system whose non-pre-resolved terms are inside `st(𝒩)`, it changes no constraint's
term either — so it covers exactly what the system covered. -/
theorem xCovered_forall₂ {B A : XSystem S α ι} (h : List.Forall₂ (XItem.Narrows ρ) B A)
    (hc : ∀ it ∈ B, ∀ jt : XItem S α ι, XItem.Narrows ρ it jt →
      XItem.covered jt = XItem.covered it) : xCovered A = xCovered B := by
  induction h with
  | nil => rfl
  | @cons it jt B' A' hhd htl ih =>
    rw [show (jt :: A' : XSystem S α ι) = [jt] ++ A' from rfl,
      show (it :: B' : XSystem S α ι) = [it] ++ B' from rfl, xCovered_append, xCovered_append,
      xCovered_singleton, xCovered_singleton,
      hc it (List.mem_cons_self ..) jt hhd,
      ih fun kt hkt lt hlt => hc kt (List.mem_cons_of_mem _ hkt) lt hlt]

/-- **The variables a replacement leaves**: each is a variable of the term, or one of the
replacement's own — and in that case the term it replaced occurred. -/
theorem varFinset_synReplaces {τ : S.Srt} {s s' : Term S α τ} (h : SynReplaces ρ s s') :
    ∀ {p : Sigma α}, p ∈ s'.varFinset → p ∈ s.varFinset ∨ (p ∈ ρ.target.varFinset ∧
      (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ : (υ : S.Srt) × Term S α υ)
        ∈ s.subterms) := by
  induction h with
  | var x => exact fun hp => Or.inl hp
  | @hit υ w hτ hm =>
    intro p hp
    obtain ⟨hτ', us, rfl, hall⟩ := hm
    have hus : us = ρ.args := funext fun i => conv_empty_iff.mp (hall i)
    subst hus
    cases hτ'
    exact Or.inr ⟨by simpa using hp, Term.self_mem_subterms _⟩
  | @miss υ f hf tss uss hnm hall ih =>
    intro p hp
    rw [Term.varFinset_app, Finset.mem_biUnion] at hp
    obtain ⟨i, -, hp'⟩ := hp
    rcases ih i hp' with hc | ⟨hc, hc'⟩
    · exact Or.inl (by
        rw [Term.varFinset_app]
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hc⟩)
    · refine Or.inr ⟨hc, ?_⟩
      rw [Term.subterms_app]
      exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, hc'⟩)

variable [Kinds S]

theorem XItem.recipesOk_narrows {P : XSystem S α ι} {it jt : XItem S α ι}
    (h : XItem.Narrows ρ it jt) (hr : XItem.RecipesOk P it) : XItem.RecipesOk P jt := by
  cases h <;> exact hr

/-- **Every position of a system whose values a rule has substituted, checked against the old
one.** A first-order substitution changes no recipe and nothing a system introduces, so only the
coverage has to be read after it. -/
theorem xSysWF_substFo_of_at_pos {T : XSystem S α ι} {μ : Subst S α α}
    (h : ∀ (T₁ : XSystem S α ι) (it : XItem S α ι) (T₂ : XSystem S α ι), T = T₁ ++ it :: T₂ →
      (∀ p ∈ XItem.intro it, p ∉ xIntro T₁) ∧
        imgVars μ (XItem.ruleVars it) ⊆ xCovered (xSubstFo μ T₁) ∧
        XItem.RecipesOk T₁ it) :
    XSysWF (xSubstFo μ T) := by
  refine xSysWF_of_at_pos fun Δ₁ jt Δ₂ hdec => ?_
  obtain ⟨T₁, it, T₂, hT, rfl, rfl, rfl⟩ := exists_split_substFo hdec
  obtain ⟨hb, hv, hr⟩ := h T₁ it T₂ hT
  refine ⟨?_, ?_, XItem.recipesOk_substFo hr⟩
  · intro p hp
    rw [XItem.intro_substFo] at hp
    rw [xIntro_substFo]
    exact hb p hp
  · rw [XItem.ruleVars_substFo]
    exact hv

end Narrows

/-! ## Narrowing -/

section NarrowingWF

variable [DecidableEq (Sigma α)] {ρ : ElemRepl S α} {μ : Subst S α α}
  {xs : List (Sigma α)} {l : Term S α (S.resSort ρ.head)}

/-- **The replacement adds no variable the unifier does not already reach.** What it puts in place
of `t₀` is the rule's right-hand side, whose variables are variables of the left-hand side, which
the unifier sends inside the variables of `t₀` — and those are variables of the term it replaced
in. -/
theorem imgVars_vars_synReplaces {τ : S.Srt} {t t' : Val S α ι τ}
    (hrep : ∀ i, SynReplaces ρ (t i) (t' i)) (hrvars : ρ.target.varFinset ⊆ l.varFinset)
    (hunif : (Term.app ρ.head rfl ρ.args).subst μ = l.subst μ) :
    imgVars μ (Val.vars t') ⊆ imgVars μ (Val.vars t) := by
  intro p hp
  obtain ⟨q, hq, hp'⟩ := Set.mem_iUnion₂.mp hp
  obtain ⟨i, hqi⟩ := Set.mem_iUnion.mp hq
  rcases varFinset_synReplaces (hrep i) (Finset.mem_coe.mp hqi) with hc | ⟨hc, hc'⟩
  · exact Set.mem_iUnion₂.mpr ⟨q, Val.mem_vars_of_mem_varFinset hc, hp'⟩
  · have h1 : p ∈ (l.subst μ).varFinset := by
      rw [Term.varFinset_subst]
      exact Finset.mem_biUnion.mpr ⟨q, hrvars hc, Finset.mem_coe.mp hp'⟩
    rw [← hunif, Term.varFinset_subst] at h1
    obtain ⟨y, hy, hpy⟩ := Finset.mem_biUnion.mp h1
    refine Set.mem_iUnion₂.mpr ⟨y, ?_, Finset.mem_coe.mpr hpy⟩
    exact Val.mem_vars_of_mem_varFinset (Term.varFinset_subset_of_mem_subterms hc' hy)

/-- The same, read on an item: after the unifier, a narrowed item's rule mentions no variable the
old one did not. -/
theorem imgVars_ruleVars_narrows {it jt : XItem S α ι} (hjt : XItem.Narrows ρ jt it)
    (hrvars : ρ.target.varFinset ⊆ l.varFinset)
    (hunif : (Term.app ρ.head rfl ρ.args).subst μ = l.subst μ) :
    imgVars μ (XItem.ruleVars it) ⊆ imgVars μ (XItem.ruleVars jt) := by
  cases hjt with
  | pub w hrep => exact imgVars_vars_synReplaces hrep hrvars hunif
  | know M hrep => exact imgVars_vars_synReplaces hrep hrvars hunif
  | _ => exact fun p hp => absurd hp (by simp [XItem.ruleVars, imgVars])

variable [Kinds S]

/-- **Narrowing keeps a system well formed.** The replacement leaves the constraints alone — that is
Proposition 4.16 — so the new system covers what the old one covered; and the variables it does
introduce are the rule's, which the unifier sends inside what was covered already. -/
theorem xSysWF_narrowing {Γ Γ' : XSystem S α ι}
    (hrvars : ρ.target.varFinset ⊆ l.varFinset)
    (hunif : (Term.app ρ.head rfl ρ.args).subst μ = l.subst μ)
    (hnar : List.Forall₂ (XItem.Narrows ρ) Γ Γ')
    (hnorm₀ : ∀ (υ : S.Srt) (t : Val S α ι υ), XItem.norm t ∈ Γ → ∀ i : ι,
      (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ : (τ' : S.Srt) × Term S α τ')
        ∉ (t i).subterms)
    (hnd : xs.Nodup) (hfresh : ∀ p ∈ xs, p ∉ xIntro Γ) (hok : XNpsOk Γ) (h : XSysWF Γ) :
    XSysWF (xSubstFo μ (Γ' ++ xNorms ρ) ++ xRecordsFo xs μ) := by
  -- the replacement changes no constraint's term, so it covers what the system covered
  have hcovitem : ∀ it ∈ Γ, ∀ jt : XItem S α ι, XItem.Narrows ρ it jt →
      XItem.covered jt = XItem.covered it := by
    intro it hit jt hnarrow
    cases hnarrow with
    | ded X hrep =>
      have ht : _ = _ := funext fun i =>
        eq_of_synReplaces (hrep i) (not_mem_subterms_of_ded hok hnorm₀ hit i)
      change Val.vars _ = Val.vars _
      rw [ht]
    | _ => rfl
  have hnormsIntro : xIntro (xNorms (ι := ι) ρ) = ∅ := by
    ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hc
    obtain ⟨it, hit, hp⟩ := Set.mem_iUnion₂.mp hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hit
    exact absurd hp (by simp)
  refine XSysWF.append_records (xSysWF_substFo_of_at_pos fun T₁ it T₂ hT => ?_) hnd
    fun p hp hc => ?_
  · rcases exists_split_append hT with ⟨A₁, A₂, hA, hT₁, -⟩ | ⟨B₁, B₂, hB, hT₁, -⟩
    · -- an item of the narrowed system
      rw [hT₁]
      obtain ⟨C₁, jt, C₂, hC, hC₁, hjt, -⟩ := exists_split_forall₂ hnar hA
      obtain ⟨hb, hv, hr⟩ := h.at_pos (Γ₁ := C₁) (it := jt) (Γ₂ := C₂) hC
      have hC₁Γ : ∀ kt ∈ C₁, kt ∈ Γ := by
        rw [hC]
        exact fun kt hkt => List.mem_append_left _ hkt
      refine ⟨?_, ?_, ?_⟩
      · rw [XItem.intro_narrows hjt, xIntro_forall₂ hC₁]
        exact hb
      · refine (imgVars_ruleVars_narrows hjt hrvars hunif).trans ?_
        rw [xCovered_substFo, xCovered_forall₂ hC₁ fun kt hkt lt hlt =>
          hcovitem kt (hC₁Γ kt hkt) lt hlt]
        exact imgVars_mono hv
      · refine (XItem.recipesOk_narrows hjt hr).mono ?_
        rw [xPars_forall₂ hC₁, xDed_forall₂ hC₁]
    · -- a normalisation condition the rule adds
      have hit : it ∈ xNorms (ι := ι) ρ := by
        rw [hB]
        exact List.mem_append_right _ (List.mem_cons_self ..)
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hit
      exact ⟨fun p hp => absurd hp (by simp), fun p hp =>
        absurd hp (by simp [XItem.ruleVars, imgVars]), trivial⟩
  · rw [xIntro_substFo, xIntro_append, hnormsIntro, Set.union_empty,
      xIntro_forall₂ hnar] at hc
    exact hfresh p hp hc

end NarrowingWF

end Procedure
