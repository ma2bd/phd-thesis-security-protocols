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
      · refine XItem.RecipesOk.mono ?_ hr
        intro p hp
        simp only [xPars_append, xDed_append, Set.mem_union] at hp ⊢
        have hone : ∀ q, q ∈ xPars [it] ∨ q ∈ xDed [it] →
            q ∈ xPars Γ₁ ∨ q ∈ xPars Δ ∨ q ∈ xDed Γ₁ ∨ q ∈ xDed Δ := by
          intro q hq
          have := hoffer (by rcases hq with hq | hq; exacts [Or.inl hq, Or.inr hq])
          rw [xPars_append, xDed_append] at this
          rcases this with h' | h'
          · rcases h' with h' | h'
            exacts [Or.inl h', Or.inr (Or.inl h')]
          · rcases h' with h' | h'
            exacts [Or.inr (Or.inr (Or.inl h')), Or.inr (Or.inr (Or.inr h'))]
        rcases hp with (hp | hp | hp) | (hp | hp | hp)
        · exact Or.inl (Or.inl hp)
        · rcases hone p (Or.inl hp) with h' | h' | h' | h'
          exacts [Or.inl (Or.inl h'), Or.inl (Or.inr (Or.inl h')), Or.inr (Or.inl h'),
            Or.inr (Or.inr (Or.inl h'))]
        · exact Or.inl (Or.inr (Or.inr hp))
        · exact Or.inr (Or.inl hp)
        · rcases hone p (Or.inr hp) with h' | h' | h' | h'
          exacts [Or.inl (Or.inl h'), Or.inl (Or.inr (Or.inl h')), Or.inr (Or.inl h'),
            Or.inr (Or.inr (Or.inl h'))]
        · exact Or.inr (Or.inr (Or.inr hp))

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

end Procedure
