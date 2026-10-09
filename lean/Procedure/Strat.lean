import Procedure.Invariant

/-!
# §4.3.3: the stratification invariant

`XSysWF` is this development's reading of chapter 3's regularity condition (2) and of the thesis'
stratification condition (Proposition 4.19): each item of the list binds a variable no earlier item
binds, the values of its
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
theorem mem_xPars_of_mem {τ : S.Srt} {w : α τ} (h : (XItem.pub w : XItem S α ι) ∈ Γ) :
    (⟨τ, w⟩ : Sigma α) ∈ xPars Γ := List.mem_map.mpr ⟨XItem.pub w, h, rfl⟩

/-- A constraint's variable is one of the system's. -/
theorem mem_xDed_of_mem {τ : S.Srt} {X : α τ} {t : Val S α ι τ} (h : XItem.ded X t ∈ Γ) :
    (⟨τ, X⟩ : Sigma α) ∈ xDed Γ := List.mem_map.mpr ⟨XItem.ded X t, h, rfl⟩

section Covered

variable [DecidableEq (Sigma α)]

/-- A constraint covers the variables of the term it asks for. -/
theorem subset_xCovered_of_mem {τ : S.Srt} {X : α τ} {t : Val S α ι τ}
    (h : XItem.ded X t ∈ Γ) : Val.vars t ⊆ xCovered Γ :=
  fun _ hp => Set.mem_biUnion h hp

/-- **A constraint that asks for a variable covers it** — as soon as there is an index at all, which
any variable of any value hands over. This is the side condition Lemma 4.20's ranking is read
through: it only ever ranks the variables the system already covers. -/
theorem mem_xCovered_of_ded_var {τ : S.Srt} {X y : α τ}
    (h : XItem.ded X (fun _ => Term.var y : Val S α ι τ) ∈ Γ) {υ : S.Srt} {w : Val S α ι υ}
    {x : Sigma α} (hx : x ∈ Val.vars w) : (⟨τ, y⟩ : Sigma α) ∈ xCovered Γ := by
  obtain ⟨i, -⟩ := Set.mem_iUnion.mp hx
  refine subset_xCovered_of_mem h (Set.mem_iUnion.mpr ⟨i, ?_⟩)
  rw [Finset.mem_coe, Term.varFinset_var]
  exact Finset.mem_singleton_self _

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

/-- **A well-formed system introduces a variable at one position only.** Read at the item that
introduces it: no *other* item of the system does — which is what rules out a second copy of a
constraint, the name it introduces being its own. The two halves are `at_pos` read at the two
positions, whichever comes first. -/
theorem XSysWF.not_mem_intro_of_ne_pos {Γ : XSystem S α ι} (h : XSysWF Γ)
    (hdec : Γ = Γ₁ ++ it :: Γ₂) {p : Sigma α} (hp : p ∈ XItem.intro it) :
    ∀ jt ∈ Γ₁ ++ Γ₂, p ∉ XItem.intro jt := by
  intro jt hjt hpj
  rcases List.mem_append.mp hjt with hc | hc
  · -- the other item comes first, so the one that introduces `p` sees it in its prefix
    exact (h.at_pos hdec).1 p hp (Set.mem_biUnion hc hpj)
  · -- or it comes later, and sees this one in *its* prefix
    obtain ⟨Δ₁, Δ₂, rfl⟩ := List.append_of_mem hc
    refine (h.at_pos (Γ₁ := Γ₁ ++ it :: Δ₁) (Γ₂ := Δ₂) ?_).1 p hpj
      (Set.mem_biUnion (List.mem_append_right _ (List.mem_cons_self ..)) hp)
    rw [hdec]
    simp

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
  · obtain ⟨Δ₁, Δ₂, hdec⟩ := List.append_of_mem hrule
    obtain ⟨-, -, hr⟩ := h.at_pos hdec
    refine RecipeIn.mono ?_ hr
    rw [hdec]
    intro p hp
    rcases hp with hp | hp
    · exact Or.inl (by rw [xPars_append]; exact Or.inl hp)
    · exact Or.inr (by rw [xDed_append]; exact Or.inl hp)

/-- **Every recipe a well-formed system carries lives on its parameters, its constraints and the
variables its own equations bind.** The three kinds of item that carry a recipe are the rules, the
records and the equations, and well-formedness asks each to be legal where it stands; only an
equation may name a variable of neither of the first two kinds, and then it is one of its own
binders. -/
theorem XSysWF.recipeVars_subset (h : XSysWF Γ) {it : XItem S α ι} (hit : it ∈ Γ) :
    XItem.recipeVars it
      ⊆ xPars Γ ∪ xDed Γ ∪ {p : Sigma α | ∃ Zs ∈ xBinders Γ, p ∈ Zs} := by
  obtain ⟨Δ₁, Δ₂, hdec⟩ := List.append_of_mem hit
  obtain ⟨-, -, hr⟩ := h.at_pos hdec
  have hpar : xPars Δ₁ ⊆ xPars Γ := by
    rw [hdec, xPars_append]
    exact Set.subset_union_left
  have hded : xDed Δ₁ ⊆ xDed Γ := by
    rw [hdec, xDed_append]
    exact Set.subset_union_left
  cases it with
  | know M t =>
    intro p hp
    rcases hr.2 hp with hq | hq
    exacts [Or.inl (Or.inl (hpar hq)), Or.inl (Or.inr (hded hq))]
  | solSo X M =>
    intro p hp
    rcases hr.2 hp with hq | hq
    exacts [Or.inl (Or.inl (hpar hq)), Or.inl (Or.inr (hded hq))]
  | eqn Zs M N =>
    intro p hp
    have hq : p ∈ xPars Δ₁ ∪ xDed Δ₁ ∪ {q : Sigma α | q ∈ Zs} := by
      rcases hp with hp | hp
      exacts [hr.1.2 hp, hr.2.2 hp]
    rcases hq with hq | hq
    · rcases hq with hq | hq
      exacts [Or.inl (Or.inl (hpar hq)), Or.inl (Or.inr (hded hq))]
    · exact Or.inr ⟨Zs, ⟨_, M, N, hit⟩, hq⟩
  | pub w => exact fun p hp => absurd hp (by simp [XItem.recipeVars])
  | ded X t => exact fun p hp => absurd hp (by simp [XItem.recipeVars])
  | eq u v => exact fun p hp => absurd hp (by simp [XItem.recipeVars])
  | neq u v => exact fun p hp => absurd hp (by simp [XItem.recipeVars])
  | norm t => exact fun p hp => absurd hp (by simp [XItem.recipeVars])
  | solFo x t => exact fun p hp => absurd hp (by simp [XItem.recipeVars])

/-- **And so are the two recipes of an equation**, its own bound variables allowed. -/
theorem XSysWF.recipeIn_of_eqn (h : XSysWF Γ) {Zs : List (Sigma α)} {τ : S.Srt}
    {M N : Term S α τ} (hmem : XItem.eqn Zs M N ∈ Γ) :
    RecipeIn (xPars Γ ∪ xDed Γ ∪ {p : Sigma α | p ∈ Zs}) M ∧
      RecipeIn (xPars Γ ∪ xDed Γ ∪ {p : Sigma α | p ∈ Zs}) N := by
  obtain ⟨Δ₁, Δ₂, hdec⟩ := List.append_of_mem hmem
  obtain ⟨-, -, hM, hN⟩ := h.at_pos hdec
  have hmono : xPars Δ₁ ∪ xDed Δ₁ ∪ {p : Sigma α | p ∈ Zs}
      ⊆ xPars Γ ∪ xDed Γ ∪ {p : Sigma α | p ∈ Zs} := by
    rw [hdec]
    intro p hp
    rcases hp with hp | hp
    · rcases hp with hp | hp
      · exact Or.inl (Or.inl (by rw [xPars_append]; exact Or.inl hp))
      · exact Or.inl (Or.inr (by rw [xDed_append]; exact Or.inl hp))
    · exact Or.inr hp
  exact ⟨RecipeIn.mono hmono hM, RecipeIn.mono hmono hN⟩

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

theorem imgVars_union {V W : Set (Sigma α)} :
    imgVars μ (V ∪ W) = imgVars μ V ∪ imgVars μ W := by
  ext p
  simp only [imgVars, Set.mem_iUnion, Set.mem_union, exists_prop]
  constructor
  · rintro ⟨q, hq | hq, hp⟩
    exacts [Or.inl ⟨q, hq, hp⟩, Or.inr ⟨q, hq, hp⟩]
  · rintro (⟨q, hq, hp⟩ | ⟨q, hq, hp⟩)
    exacts [⟨q, Or.inl hq, hp⟩, ⟨q, Or.inr hq, hp⟩]

theorem imgVars_mono {V W : Set (Sigma α)} (h : V ⊆ W) : imgVars μ V ⊆ imgVars μ W := by
  rintro q hq
  obtain ⟨p, hp, hq'⟩ := Set.mem_iUnion₂.mp hq
  exact Set.mem_iUnion₂.mpr ⟨p, h hp, hq'⟩

/-- And `var(Vμ)` is finite as soon as `V` is, so it can be counted. -/
theorem imgVars_finite {V : Set (Sigma α)} (hV : V.Finite) : (imgVars μ V).Finite :=
  hV.biUnion fun p _ => (μ p.1 p.2).varFinset.finite_toSet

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

/-- **What `Constrain` leaves introduces no more than what it had**: the equation it deletes
introduced nothing, and the normalisation condition it appends introduces nothing either. -/
theorem xIntro_constrain_subset {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {u v : Val S α ι τ} :
    xIntro (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ⊆ xIntro (Γ₁ ++ XItem.eq u v :: Γ₂) := by
  intro q hq
  simp only [xIntro_append, xIntro_cons, xIntro_nil, XItem.intro_norm, XItem.intro_eq,
    Set.union_empty, Set.empty_union, Set.mem_union] at hq ⊢
  exact hq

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
  refine (h2.substFo μ).append_records hnd fun p hp hc => ?_
  rw [xIntro_substFo] at hc
  exact hfresh p hp (xIntro_constrain_subset hc)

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

/-- **A recipe legal at a prefix does not mention what the prefix is followed by**: the variable a
later constraint introduces is introduced nowhere else, a well-formed system binding each variable
once. This is `Project`'s occurs check, read off its legality premise — which is why
`XNoUnifStep.project` does not have to carry it. -/
theorem not_mem_varFinset_of_xRecipeOpen {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ}
    {t : Val S α ι τ} {υ : S.Srt} {M : Term S α υ}
    (hwf : XSysWF (Γ₁ ++ XItem.ded X t :: Γ₂)) (hleg : XRecipeOpen Γ₁ M) :
    (⟨τ, X⟩ : Sigma α) ∉ M.varFinset := by
  intro hc
  have h1 := hleg.2 (Finset.mem_coe.mpr hc)
  have h2 := (not_mem_xIntro_of_intro hwf (it := XItem.ded X t) (p := ⟨τ, X⟩)
    (by simp [XItem.intro, XItem.bound])).1
  rcases h1 with h1 | h1
  · exact h2 (xBound_subset_xIntro _ (xPars_subset_xBound _ h1))
  · exact h2 (xBound_subset_xIntro _ (xDed_subset_xBound _ h1))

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

/-! ## Substituting the values, and then both readings -/

section SubstFoPos

variable [Kinds S] [DecidableEq (Sigma α)] {ρ : Subst S α α} {μ : Subst S α α}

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

/-- **Every position of a system whose recipes *and* values a rule has substituted.** -/
theorem xSysWF_substFo_substSo_of_at_pos {T : XSystem S α ι} {μ : Subst S α α}
    (h : ∀ (T₁ : XSystem S α ι) (it : XItem S α ι) (T₂ : XSystem S α ι), T = T₁ ++ it :: T₂ →
      (∀ p ∈ XItem.intro it, p ∉ xIntro T₁) ∧
        imgVars μ (XItem.ruleVars it) ⊆ imgVars μ (xCovered T₁) ∧
        XItem.RecipesOk (xSubstSo ρ T₁) (XItem.substSo ρ it)) :
    XSysWF (xSubstFo μ (xSubstSo ρ T)) := by
  refine xSysWF_substFo_of_at_pos fun Δ₁ jt Δ₂ hdec => ?_
  obtain ⟨T₁, it, T₂, hT, rfl, rfl, rfl⟩ := exists_split_substSo hdec
  obtain ⟨hb, hv, hr⟩ := h T₁ it T₂ hT
  refine ⟨fun p hp => ?_, ?_, hr⟩
  · rw [XItem.intro_substSo] at hp
    rw [xIntro_substSo]
    exact hb p hp
  · rw [XItem.ruleVars_substSo, xCovered_substFo, xCovered_substSo]
    exact hv

end SubstFoPos

/-! ## The shape of a pre-resolution step -/

section Resolve

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **The recipes of one item, after a pre-resolution step's substitution.** A recipe legal where
the step's constraint still stood is legal after it, because the substitution replaces the variable
that constraint introduced by a recipe legal in its place. -/
theorem recipesOk_substSo_of_resolve {P P' : XSystem S α ι} {τ : S.Srt} {X : α τ}
    {M : Term S α τ} {jt : XItem S α ι}
    (hsub : xPars P ∪ xDed P ⊆ (xPars P' ∪ xDed P') ∪ {(⟨τ, X⟩ : Sigma α)})
    (hXM : (⟨τ, X⟩ : Sigma α) ∈ xPars P ∪ xDed P → RecipeIn (xPars P' ∪ xDed P') M)
    (hjt : (⟨τ, X⟩ : Sigma α) ∉ XItem.intro jt) (hr : XItem.RecipesOk P jt) :
    XItem.RecipesOk (xSubstSo (oneSubst X M) P') (XItem.substSo (oneSubst X M) jt) := by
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
    refine ⟨hb, hv, recipesOk_substSo_of_resolve Set.subset_union_left
      (fun hc => absurd hc hXA₁) ?_ hr⟩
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
      · refine recipesOk_substSo_of_resolve (P := Δ₁ ++ [XItem.ded X t] ++ D₁)
          (P' := Δ₁ ++ (B ++ D₁)) ?_ (fun _ => ?_) ?_ hr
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

variable [DecidableEq (Sigma α)] {μ : Subst S α α} {xs : List (Sigma α)}

/-- **Instantiating transfers coverage along a unifier**: what the unifier does to the variables of
one of the two terms it unified, it does inside the variables of the other. -/
theorem imgVars_of_unif {τ : S.Srt} {u v : Val S α ι τ} {V : Set (Sigma α)}
    (hunif : Val.isubst (diag μ) u = Val.isubst (diag μ) v) (hcov : Val.vars u ⊆ V) :
    imgVars μ (Val.vars v) ⊆ imgVars μ V := by
  intro p hp
  obtain ⟨x, hx, hp'⟩ := Set.mem_iUnion₂.mp hp
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
  have h1 : p ∈ ((v i).subst μ).varFinset := by
    rw [Term.varFinset_subst]
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_coe.mp hxi, Finset.mem_coe.mp hp'⟩
  have h2 : (v i).subst μ = (u i).subst μ := by
    have h3 := congrFun hunif i
    rw [isubst_diag_apply, isubst_diag_apply] at h3
    exact h3.symm
  rw [h2, Term.varFinset_subst] at h1
  obtain ⟨y, hy, hpy⟩ := Finset.mem_biUnion.mp h1
  exact Set.mem_iUnion₂.mpr ⟨y, hcov (Val.mem_vars_of_mem_varFinset hy), Finset.mem_coe.mpr hpy⟩

variable [Kinds S]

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

/-- **Project keeps a system well formed.** The constraint it resolves becomes a record of the
environment rule's recipe, legal at that constraint's position; the coverage the constraint provided
is recovered through the unifier, which is why the condition is read *after* the substitution — the
rule's own value is covered before the step, and the unifier identifies the two. -/
theorem xSysWF_project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {v : Val S α ι τ}
    {M : Term S α τ} (h : XSysWF (Γ₁ ++ XItem.ded X v :: Γ₂)) (hleg : XRecipeOpen Γ₁ M)
    (hX : (⟨τ, X⟩ : Sigma α) ∉ M.varFinset)
    (hcov : imgVars μ (Val.vars v) ⊆ imgVars μ (xCovered Γ₁)) (hnd : xs.Nodup)
    (hfresh : ∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ XItem.ded X v :: Γ₂)) :
    XSysWF (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
      xRecordsFo xs μ) := by
  classical
  obtain ⟨hXΓ₁, hXΓ₂⟩ := not_mem_xIntro_of_intro h (it := XItem.ded X v) (p := ⟨τ, X⟩)
    (by rw [XItem.intro_ded]; rfl)
  have hMfix : M.subst (oneSubst X M) = M :=
    Term.subst_eq_self_of_eq_var fun p hp =>
      oneSubst_of_ne _ _ _ (fun hc => hX (by rw [← hc]; exact hp))
  have hXnot : ∀ P : XSystem S α ι, (⟨τ, X⟩ : Sigma α) ∉ xIntro P →
      (⟨τ, X⟩ : Sigma α) ∉ xPars P ∪ xDed P := by
    intro P hP hc
    rcases hc with hc | hc
    · exact hP (xBound_subset_xIntro _ (xPars_subset_xBound _ hc))
    · exact hP (xBound_subset_xIntro _ (xDed_subset_xBound _ hc))
  have hintroeq : ∀ Δ : XSystem S α ι,
      xIntro (Γ₁ ++ XItem.solSo X M :: Δ) = xIntro (Γ₁ ++ XItem.ded X v :: Δ) := by
    intro Δ
    simp only [xIntro_append, xIntro_cons, XItem.intro_solSo, XItem.intro_ded]
  refine XSysWF.append_records (xSysWF_substFo_substSo_of_at_pos fun T₁ it T₂ hT => ?_) hnd
    fun p hp hc => ?_
  · rcases exists_split_append hT with ⟨A₁, A₂, hA, hT₁, -⟩ | ⟨B₁, B₂, hB, hT₁, -⟩
    · -- an item before the constraint the rule resolves
      rw [hT₁]
      obtain ⟨hb, hv, hr⟩ := h.at_pos (Γ₁ := A₁) (it := it)
        (Γ₂ := A₂ ++ XItem.ded X v :: Γ₂) (by rw [hA]; simp)
      have hXA₁ : (⟨τ, X⟩ : Sigma α) ∉ xPars A₁ ∪ xDed A₁ := by
        refine hXnot A₁ fun hcA => hXΓ₁ ?_
        rw [hA, xIntro_append, xIntro_cons]
        exact Or.inl hcA
      refine ⟨hb, imgVars_mono hv, recipesOk_substSo_of_resolve Set.subset_union_left
        (fun hcX => absurd hcX hXA₁) ?_ hr⟩
      exact fun hcX => h.intro_ne (Γ₁ := A₁) (Γ₂ := A₂) (Γ₃ := Γ₂) (it := it)
        (it' := XItem.ded X v) (by rw [hA]; simp) hcX (by rw [XItem.intro_ded]; rfl)
    · cases B₁ with
      | nil =>
        -- the record the rule writes
        rw [List.nil_append, List.cons.injEq] at hB
        obtain ⟨rfl, rfl⟩ := hB
        rw [hT₁, List.append_nil]
        refine ⟨fun p hp => ?_, fun p hp => absurd hp (by simp [XItem.ruleVars, imgVars]), ?_⟩
        · rw [XItem.intro_solSo, Set.mem_singleton_iff] at hp
          subst hp
          exact hXΓ₁
        · change RecipeIn (xPars (xSubstSo (oneSubst X M) Γ₁) ∪
            xDed (xSubstSo (oneSubst X M) Γ₁)) (M.subst (oneSubst X M))
          rw [xPars_substSo, xDed_substSo, hMfix]
          exact hleg
      | cons b B₁' =>
        rw [List.cons_append, List.cons.injEq] at hB
        obtain ⟨rfl, hB'⟩ := hB
        rw [hT₁]
        obtain ⟨hb, hv, hr⟩ := h.at_pos (Γ₁ := Γ₁ ++ XItem.ded X v :: B₁') (it := it)
          (Γ₂ := B₂) (by rw [hB']; simp)
        refine ⟨fun p hp => by rw [hintroeq]; exact hb p hp, fun p hp => ?_, ?_⟩
        · obtain ⟨y, hy, hp'⟩ := Set.mem_iUnion₂.mp hp
          have hy' := hv hy
          rw [xCovered_append, xCovered_cons] at hy'
          have hgoal : ∀ z ∈ xCovered (Γ₁ ++ XItem.solSo X M :: B₁'),
              p ∈ imgVars μ (xCovered (Γ₁ ++ XItem.solSo X M :: B₁')) →
              p ∈ imgVars μ (xCovered (Γ₁ ++ XItem.solSo X M :: B₁')) := fun _ _ hz => hz
          rcases hy' with hy' | hy'
          · exact Set.mem_iUnion₂.mpr ⟨y, by
              rw [xCovered_append]
              exact Or.inl hy', hp'⟩
          · rcases hy' with hy' | hy'
            · have hpc := hcov (Set.mem_iUnion₂.mpr ⟨y, hy', hp'⟩)
              refine imgVars_mono (fun z hz => ?_) hpc
              rw [xCovered_append]
              exact Or.inl hz
            · exact Set.mem_iUnion₂.mpr ⟨y, by
                rw [xCovered_append, xCovered_cons]
                exact Or.inr (Or.inr hy'), hp'⟩
        · refine recipesOk_substSo_of_resolve (P := Γ₁ ++ XItem.ded X v :: B₁')
            (P' := Γ₁ ++ XItem.solSo X M :: B₁') ?_ (fun _ => ?_) ?_ hr
          · intro p hp
            rw [show (XItem.ded X v :: B₁' : XSystem S α ι) = [XItem.ded X v] ++ B₁' from rfl]
              at hp
            rw [show (XItem.solSo X M :: B₁' : XSystem S α ι) = [XItem.solSo X M] ++ B₁' from rfl]
            simp only [xPars_append, xDed_append, xPars_ded, xDed_ded, xPars_solSo, xDed_solSo,
              Set.empty_union, Set.mem_union, Set.mem_singleton_iff] at hp ⊢
            tauto
          · refine RecipeIn.mono (fun p hp => ?_) hleg
            simp only [xPars_append, xDed_append, Set.mem_union] at hp ⊢
            tauto
          · exact fun hcX => h.intro_ne (Γ₁ := Γ₁) (Γ₂ := B₁') (Γ₃ := B₂)
              (it := XItem.ded X v) (it' := it) (by rw [hB']) (by rw [XItem.intro_ded]; rfl) hcX
  · rw [xIntro_substFo, xIntro_substSo, hintroeq] at hc
    exact hfresh p hp hc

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

/-- And conversely every old constraint survives, which is what reading the assignment *away from*
the constraints needs (finding 80). -/
theorem mem_xDed_narrowing' {μ : Subst S α α} {xs : List (Sigma α)} {B A : XSystem S α ι}
    (hnar : List.Forall₂ (XItem.Narrows ρ) B A) {p : Sigma α} (hp : p ∈ xDed B) :
    p ∈ xDed (xSubstFo μ (A ++ xNorms ρ) ++ xRecordsFo (ι := ι) xs μ) := by
  rw [xDed_append, xDed_substFo, xDed_append, xDed_forall₂ hnar]
  exact Or.inl (Or.inl hp)

/-- **The constraints of a narrowed system are the old ones**: the replacement rewrites an item
into one with the same selectors, and the blocks the rule appends — the normalisation conditions
and the records — constrain nothing. -/
theorem mem_xDed_narrowing {μ : Subst S α α} {xs : List (Sigma α)} {B A : XSystem S α ι}
    (hnar : List.Forall₂ (XItem.Narrows ρ) B A) {p : Sigma α}
    (hp : p ∈ xDed (xSubstFo μ (A ++ xNorms ρ) ++ xRecordsFo (ι := ι) xs μ)) :
    p ∈ xDed B := by
  rw [xDed_append, xDed_substFo, xDed_append, xDed_forall₂ hnar] at hp
  rcases hp with (hp | hp) | hp
  · exact hp
  · obtain ⟨it, hit, hd⟩ := List.mem_map.mp hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hit
    exact absurd hd (by simp [XItem.dedVar])
  · obtain ⟨it, hit, hd⟩ := List.mem_map.mp hp
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hit
    exact absurd hd (by simp [XItem.dedVar])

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
  | pub w => simp [XItem.ruleVars, imgVars]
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

/-! ## The Context rules -/

section ContextWF

variable [Kinds S] [DecidableEq (Sigma α)] {μ : Subst S α α} {xs : List (Sigma α)}

/-- The constraints a `Context` step inserts introduce exactly their own fresh variables. -/
theorem xIntro_constraints {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    (Ys : (q : Sigma (Hole S α)) → α q.1) {p : Sigma α}
    (hp : p ∈ xIntro (d.constraints (ι := ι) Ys)) : ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩ := by
  obtain ⟨it, hit, hp'⟩ := Set.mem_iUnion₂.mp hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hit
  rw [XItem.intro_ded, Set.mem_singleton_iff] at hp'
  exact ⟨q, hq, hp'⟩

/-- Its normalisation conditions introduce nothing. -/
theorem xIntro_norms {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l) :
    xIntro (d.norms (ι := ι)) = ∅ := by
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hc
  obtain ⟨it, hit, hp⟩ := Set.mem_iUnion₂.mp hc
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp hit
  exact absurd hp (by simp)

/-- **What the rule a `Context` step derives mentions is covered already**: the variables of a
matched subterm `lᵢ`, read after the unifier, are variables of the environment rule's value, which
the system covered before the step. -/
theorem imgVars_holeVars {τ₀ : S.Srt} {l : Term S α τ₀} {d : Decomp l}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {Γ₁ : XSystem S α ι}
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hcovls : ∀ q ∈ d.ls, Val.vars (tv q.1 q.2) ⊆ xCovered Γ₁)
    {q : Sigma (Hole S α)} (hq : q ∈ d.ls) (i : ι) :
    imgVars μ ↑(q.2).varFinset ⊆ imgVars μ (xCovered Γ₁) := by
  intro p hp
  obtain ⟨y, hy, hp'⟩ := Set.mem_iUnion₂.mp hp
  have h1 : p ∈ ((q.2).subst μ).varFinset := by
    rw [Term.varFinset_subst]
    exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_coe.mp hy, Finset.mem_coe.mp hp'⟩
  have h2 : (q.2).subst μ = ((tv q.1 q.2) i).subst μ := by
    have h3 := congrFun (hunif q hq) i
    rw [isubst_diag_apply, isubst_diag_apply] at h3
    exact h3.symm
  rw [h2, Term.varFinset_subst] at h1
  obtain ⟨z, hz, hpz⟩ := Finset.mem_biUnion.mp h1
  exact Set.mem_iUnion₂.mpr ⟨z, hcovls q hq (Val.mem_vars_of_mem_varFinset hz),
    Finset.mem_coe.mpr hpz⟩

/-- The variable holes of a decomposition are listed once each. -/
theorem Decomp.ysznd {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l) : (d.ys ++ d.zs).Nodup := by
  have hnd := d.nodup
  rw [List.append_assoc, List.nodup_append] at hnd
  exact hnd.2.1

/-- **A public context over the decomposition's holes is a recipe** wherever each hole's own is.
This covers both the context of the decomposition and the one `Context-2` reads the rule's
right-hand side with. -/
theorem recipeIn_ctxOf {τ₀ τ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {D : Term S (Hole S α) τ} (hD : PubTerm D)
    (hDpars : ∀ q : Sigma (Hole S α), HoleIn q D → q ∈ d.pars) {rc : Subst S (Hole S α) α}
    {V : Set (Sigma α)} (h1 : ∀ q ∈ d.ls, RecipeIn V (rc q.1 q.2))
    (h2 : ∀ q ∈ d.ys, RecipeIn V (rc q.1 q.2)) (h3 : ∀ q ∈ d.zs, RecipeIn V (rc q.1 q.2)) :
    RecipeIn V (D.subst rc) := by
  refine recipeIn_subst_holes hD (allHoles_iff.mpr fun q hq => ?_)
  have hq' := hDpars q hq
  rw [Decomp.pars] at hq'
  rcases List.mem_append.mp hq' with hq'' | hq''
  · rcases List.mem_append.mp hq'' with hq₃ | hq₃
    exacts [h1 q hq₃, h2 q hq₃]
  · exact h3 q hq''

/-- The recipe a `Context` step builds is legal wherever each hole's own is. -/
theorem recipeIn_ctx {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l) {rc : Subst S (Hole S α) α}
    {V : Set (Sigma α)} (h1 : ∀ q ∈ d.ls, RecipeIn V (rc q.1 q.2))
    (h2 : ∀ q ∈ d.ys, RecipeIn V (rc q.1 q.2)) (h3 : ∀ q ∈ d.zs, RecipeIn V (rc q.1 q.2)) :
    RecipeIn V (d.ctx.subst rc) :=
  recipeIn_ctxOf d d.pubCtx (fun _ hq => d.mem_pars_of_holeIn hq) h1 h2 h3

/-- The fresh constraints a `Context` step inserts are available to its own recipes. -/
theorem recipeIn_var_Ys {Ys : (q : Sigma (Hole S α)) → α q.1} {P : XSystem S α ι}
    {q : Sigma (Hole S α)} (hq : XItem.ded (Ys q) (fun _ => q.2 : Val S α ι q.1) ∈ P) :
    RecipeIn (xPars P ∪ xDed P) (Term.var (Ys q)) := by
  refine ⟨pubTerm_var _, fun p hp => ?_⟩
  rw [Finset.mem_coe, Term.varFinset_var, Finset.mem_singleton] at hp
  subst hp
  exact Or.inr (mem_xDed_of_mem hq)

/-- **A `Context` step keeps a system well formed.** The block it inserts introduces only its own
fresh variables; its constraints ask for the variable holes of the decomposition and its
normalisation conditions for the matched subterms, neither of which is an environment rule; and the
rule it derives — the tail `B` — is checked by the caller, because that is where the two rules
differ. -/
theorem xSysWF_context {Γ₁ Γ₂ B : XSystem S α ι} {τ₀ : S.Srt} {l : Term S α τ₀} {d : Decomp l}
    {Ys : (q : Sigma (Hole S α)) → α q.1} (h : XSysWF (Γ₁ ++ Γ₂))
    (hYnew : ∀ q ∈ d.ys ++ d.zs,
      (⟨q.1, Ys q⟩ : Sigma α) ∉ xIntro (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs})
    (hYinj : ∀ q ∈ d.ys ++ d.zs, ∀ q' ∈ d.ys ++ d.zs,
      (⟨q.1, Ys q⟩ : Sigma α) = ⟨q'.1, Ys q'⟩ → q = q')
    (hBintro : ∀ p ∈ xIntro B, ∃ q ∈ d.zs, p = ⟨q.1, Ys q⟩)
    (hBat : ∀ (B₁ : XSystem S α ι) (jt : XItem S α ι) (B₂ : XSystem S α ι), B = B₁ ++ jt :: B₂ →
      (∀ p ∈ XItem.intro jt, p ∉ xIntro (Γ₁ ++ (d.constraints Ys ++ d.norms ++ B₁))) ∧
        imgVars μ (XItem.ruleVars jt) ⊆
          imgVars μ (xCovered (Γ₁ ++ (d.constraints Ys ++ d.norms ++ B₁))) ∧
        XItem.RecipesOk (Γ₁ ++ (d.constraints Ys ++ d.norms ++ B₁)) jt)
    (hnd : xs.Nodup) (hxsfresh : ∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ Γ₂)) :
    XSysWF (xSubstFo μ (Γ₁ ++ (d.constraints Ys ++ d.norms ++ B) ++ Γ₂) ++
      xRecordsFo xs μ) := by
  classical
  have hysnd : (d.ys ++ d.zs).Nodup := d.ysznd
  -- what the block introduces: its own fresh variables
  have hblkintro : ∀ p ∈ xIntro (d.constraints (ι := ι) Ys ++ d.norms ++ B),
      ∃ q ∈ d.ys ++ d.zs, p = ⟨q.1, Ys q⟩ := by
    intro p hp
    rw [xIntro_append, xIntro_append, xIntro_norms] at hp
    rcases hp with hp | hp
    · rcases hp with hp | hp
      · obtain ⟨q, hq, hpq⟩ := xIntro_constraints d Ys hp
        exact ⟨q, List.mem_append_left _ hq, hpq⟩
      · exact absurd hp (Set.notMem_empty p)
    · obtain ⟨q, hq, hpq⟩ := hBintro p hp
      exact ⟨q, List.mem_append_right _ hq, hpq⟩
  -- and the block offers only the constraints of its own variable holes
  have hblkoffer : ∀ (Δ : XSystem S α ι), xPars Δ ∪ xDed Δ ⊆
      xPars (d.constraints (ι := ι) Ys ++ d.norms ++ B ++ Δ) ∪
        xDed (d.constraints (ι := ι) Ys ++ d.norms ++ B ++ Δ) := by
    intro Δ p hp
    simp only [xPars_append, xDed_append, Set.mem_union] at hp ⊢
    tauto
  refine XSysWF.append_records (xSysWF_substFo_of_at_pos fun T₁ it T₂ hT => ?_) hnd
    fun p hp hc => ?_
  · rw [List.append_assoc] at hT
    rcases exists_split_append hT with ⟨A₁, A₂, hA, hT₁, -⟩ | ⟨E₁, E₂, hE, hT₁, -⟩
    · -- an item before the block
      rw [hT₁]
      obtain ⟨hb, hv, hr⟩ :=
        h.at_pos (Γ₁ := A₁) (it := it) (Γ₂ := A₂ ++ Γ₂) (by rw [hA]; simp)
      refine ⟨hb, ?_, hr⟩
      rw [xCovered_substFo]
      exact imgVars_mono hv
    · rw [hT₁]
      rcases exists_split_append hE with ⟨F₁, F₂, hF, hE₁, -⟩ | ⟨G₁, G₂, hG, hE₁, -⟩
      · -- an item of the block
        rw [hE₁]
        rcases exists_split_append hF with ⟨K₁, K₂, hK, hF₁, -⟩ | ⟨L₁, L₂, hL, hF₁, -⟩
        · -- one of the fresh constraints, or one of the normalisation conditions
          rw [hF₁]
          rcases exists_split_append hK with ⟨N₁, N₂, hN, hK₁, -⟩ | ⟨P₁, P₂, hP, hK₁, -⟩
          · -- a fresh constraint
            rw [hK₁]
            rw [Decomp.constraints] at hN
            obtain ⟨Y₁, q, Y₂, hY, hY₁, hjt, -⟩ := exists_split_map hN
            have hqys : q ∈ d.ys := by
              rw [hY]
              exact List.mem_append_right _ (List.mem_cons_self ..)
            have hqY₁ : q ∉ Y₁ := by
              have hndys : d.ys.Nodup := (List.nodup_append.mp hysnd).1
              rw [hY, List.nodup_append] at hndys
              exact fun hcq => hndys.2.2 q hcq q (List.mem_cons_self ..) rfl
            refine ⟨fun r hr hcr => ?_, ?_, ?_⟩
            · rw [← hjt, XItem.intro_ded, Set.mem_singleton_iff] at hr
              subst hr
              rw [← hY₁, xIntro_append] at hcr
              rcases hcr with hcr | hcr
              · exact hYnew q (List.mem_append_left _ hqys)
                  (Or.inl (by rw [xIntro_append]; exact Or.inl hcr))
              · obtain ⟨it', hit', hp'⟩ := Set.mem_iUnion₂.mp hcr
                obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hit'
                rw [XItem.intro_ded, Set.mem_singleton_iff] at hp'
                refine hqY₁ ?_
                rw [hYinj q (List.mem_append_left _ hqys) q'
                  (List.mem_append_left _ (by rw [hY]; exact List.mem_append_left _ hq')) hp']
                exact hq'
            · rw [← hjt]
              exact fun r hr => absurd hr (by simp [XItem.ruleVars, imgVars])
            · rw [← hjt]
              trivial
          · -- a normalisation condition
            rw [hK₁]
            have hit : it ∈ d.norms (ι := ι) := by
              rw [hP]
              exact List.mem_append_right _ (List.mem_cons_self ..)
            obtain ⟨q, -, rfl⟩ := List.mem_map.mp hit
            exact ⟨fun r hr => absurd hr (by simp), fun r hr =>
              absurd hr (by simp [XItem.ruleVars, imgVars]), trivial⟩
        · -- the tail the caller checks
          rw [hF₁]
          obtain ⟨hb, hv, hr⟩ := hBat L₁ it L₂ hL
          exact ⟨hb, by rw [xCovered_substFo]; exact hv, hr⟩
      · -- an item after the block
        rw [hE₁]
        obtain ⟨hb, hv, hr⟩ := h.at_pos (Γ₁ := Γ₁ ++ G₁) (it := it) (Γ₂ := G₂)
          (by rw [hG]; simp)
        have hitΓ : it ∈ Γ₁ ++ Γ₂ := by
          rw [hG]
          exact List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_self ..))
        refine ⟨fun r hr hcr => ?_, ?_, ?_⟩
        · rw [xIntro_append, xIntro_append] at hcr
          rw [xIntro_append] at hb
          rcases hcr with hcr | hcr | hcr
          · exact hb r hr (Or.inl hcr)
          · obtain ⟨q, hq, hqeq⟩ := hblkintro r hcr
            exact hYnew q hq (Or.inl (mem_xIntro_of_mem hitΓ (hqeq ▸ hr)))
          · exact hb r hr (Or.inr hcr)
        · rw [xCovered_substFo]
          refine (imgVars_mono hv).trans (imgVars_mono fun r hr => ?_)
          rw [xCovered_append] at hr
          rw [xCovered_append, xCovered_append, xCovered_append]
          rcases hr with hr | hr
          · exact Or.inl hr
          · exact Or.inr (Or.inr hr)
        · refine hr.mono fun r hr' => ?_
          simp only [xPars_append, xDed_append, Set.mem_union] at hr' ⊢
          tauto
  · rw [xIntro_substFo, xIntro_append, xIntro_append] at hc
    rcases hc with (hc | hc) | hc
    · exact hxsfresh p hp (by rw [xIntro_append]; exact Or.inl hc)
    · obtain ⟨q, hq, hqeq⟩ := hblkintro p hc
      exact hYnew q hq (Or.inr (by rw [Set.mem_ofPred_eq, ← hqeq]; exact hp))
    · exact hxsfresh p hp (by rw [xIntro_append]; exact Or.inr hc)

/-- **Context-1 keeps a system well formed.** Its block inserts a constraint for each variable hole,
a normalisation condition for each matched subterm, the rule it derives and the equation between the
two readings of its recipe. The rule's value is a subterm of one of the matched terms, so what it
mentions the unifier sends inside what the system covered; and its recipe is the decomposition's
public context over recipes that are legal at the insertion point — the matched terms' own, the
fresh constraints' variables, and closed public terms at the holes the right-hand side does not
see. -/
theorem xSysWF_context₁ {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀} {d : Decomp l}
    {rcp rcp' : Subst S (Hole S α) α} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} (h : XSysWF (Γ₁ ++ Γ₂))
    (hrvars : ∀ p ∈ r.varFinset, ∃ q ∈ d.ls, p ∈ (q.2).varFinset)
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = .var (Ys q))
    (hzpub : ∀ q ∈ d.zs, PubTerm (rcp' q.1 q.2) ∧ (rcp' q.1 q.2).varFinset = ∅)
    (hleg : ∀ q ∈ d.ls, XRecipeOpen Γ₁ (rcp q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hcovls : ∀ q ∈ d.ls, Val.vars (tv q.1 q.2) ⊆ xCovered Γ₁)
    (hYnew : ∀ q ∈ d.ys ++ d.zs,
      (⟨q.1, Ys q⟩ : Sigma α) ∉ xIntro (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs})
    (hYinj : ∀ q ∈ d.ys ++ d.zs, ∀ q' ∈ d.ys ++ d.zs,
      (⟨q.1, Ys q⟩ : Sigma α) = ⟨q'.1, Ys q'⟩ → q = q')
    (hnd : xs.Nodup) (hxsfresh : ∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ Γ₂)) :
    XSysWF (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) := by
  classical
  rw [Decomp.block₁]
  have hmemC : ∀ q ∈ d.ys, XItem.ded (Ys q) (fun _ => q.2 : Val S α ι q.1)
      ∈ d.constraints (ι := ι) Ys := fun q hq => List.mem_map.mpr ⟨q, hq, rfl⟩
  -- the recipes of the holes are legal at the insertion point, hence in the block's own prefix
  have hlegls : ∀ (Δ : XSystem S α ι) (rc : Subst S (Hole S α) α),
      (∀ q ∈ d.ls, rc q.1 q.2 = rcp q.1 q.2) → ∀ q ∈ d.ls,
      RecipeIn (xPars (Γ₁ ++ Δ) ∪ xDed (Γ₁ ++ Δ)) (rc q.1 q.2) := by
    intro Δ rc hrc q hq
    rw [hrc q hq]
    refine RecipeIn.mono ?_ (hleg q hq)
    intro p hp
    simp only [xPars_append, xDed_append, Set.mem_union] at hp ⊢
    tauto
  refine xSysWF_context h hYnew hYinj ?_ ?_ hnd hxsfresh
  · -- the block introduces the fresh variables of the holes
    intro p hp
    rw [xIntro_cons, xIntro_cons, xIntro_nil, XItem.intro_know, XItem.intro_eqn] at hp
    rcases hp with hp | hp | hp
    · exact absurd hp (Set.notMem_empty p)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact ⟨q, hq, rfl⟩
    · exact absurd hp (Set.notMem_empty p)
  · -- the rule it derives and the equation it records
    intro B₁ jt B₂ hB
    rcases exists_split_append (l := [XItem.know (d.ctx.subst rcp') (fun _ => r)])
      (m := [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')]) (by simpa using hB)
      with ⟨C₁, C₂, hC, hB₁, -⟩ | ⟨D₁, D₂, hD, hB₁, -⟩
    · -- the rule
      obtain ⟨rfl, rfl, rfl⟩ := eq_of_singleton_split hC
      subst hB₁
      rw [List.append_nil]
      refine ⟨fun p hp => absurd hp (by simp), fun p hp => ?_, ?_⟩
      · -- what the rule mentions is covered
        obtain ⟨y, hy, hp'⟩ := Set.mem_iUnion₂.mp hp
        obtain ⟨i, hyi⟩ := Set.mem_iUnion.mp (show y ∈ Val.vars (fun _ => r : Val S α ι τ₀) from hy)
        obtain ⟨q, hq, hyq⟩ := hrvars y (Finset.mem_coe.mp hyi)
        refine imgVars_mono (V := xCovered Γ₁) ?_
          (imgVars_holeVars hunif hcovls hq i (Set.mem_iUnion₂.mpr ⟨y, Finset.mem_coe.mpr hyq,
            hp'⟩))
        intro z hz
        simp only [xCovered_append, Set.mem_union]
        tauto
      · -- and its recipe is legal
        exact recipeIn_ctx d (hlegls _ rcp' fun q hq => hsame q (List.mem_append_left _ hq))
          (fun q hq => by
            rw [hsame q (List.mem_append_right _ hq), hfresh q (List.mem_append_left _ hq)]
            exact recipeIn_var_Ys (List.mem_append_right _
              (List.mem_append_left _ (hmemC q hq))))
          (fun q hq => ⟨(hzpub q hq).1, by
            rw [(hzpub q hq).2]
            exact fun p hp => absurd hp (by simp)⟩)
    · -- the equation
      obtain ⟨rfl, rfl, rfl⟩ := eq_of_singleton_split hD
      subst hB₁
      refine ⟨fun p hp hc => ?_, fun p hp => absurd hp (by simp [XItem.ruleVars, imgVars]), ?_⟩
      · rw [XItem.intro_eqn] at hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        have heq : xIntro (Γ₁ ++ (d.constraints (ι := ι) Ys ++ d.norms ++
            ([XItem.know (d.ctx.subst rcp') (fun _ => r)] ++ [])))
            = xIntro Γ₁ ∪ xIntro (d.constraints (ι := ι) Ys) := by
          simp [xIntro_append, xIntro_norms]
        rw [heq] at hc
        rcases hc with hc | hc
        · exact hYnew q (List.mem_append_right _ hq) (Or.inl (by
            rw [xIntro_append]
            exact Or.inl hc))
        · obtain ⟨q', hq', hq'eq⟩ := xIntro_constraints d Ys hc
          have hqq' : q = q' := hYinj q (List.mem_append_right _ hq) q'
            (List.mem_append_left _ hq') hq'eq
          have hnd' := d.ysznd
          rw [List.nodup_append] at hnd'
          exact hnd'.2.2 q' hq' q' (hqq' ▸ hq) rfl
      · refine ⟨recipeIn_ctx d ?_ ?_ ?_, recipeIn_ctx d ?_ ?_ ?_⟩
        · exact fun q hq => RecipeIn.mono Set.subset_union_left
            (hlegls _ rcp (fun _ _ => rfl) q hq)
        · exact fun q hq => RecipeIn.mono Set.subset_union_left (by
            rw [hfresh q (List.mem_append_left _ hq)]
            exact recipeIn_var_Ys (List.mem_append_right _ (List.mem_append_left _
              (List.mem_append_left _ (hmemC q hq)))))
        · refine fun q hq => ⟨?_, fun p hp => ?_⟩
          · rw [hfresh q (List.mem_append_right _ hq)]
            exact pubTerm_var _
          · rw [hfresh q (List.mem_append_right _ hq), Finset.mem_coe, Term.varFinset_var,
              Finset.mem_singleton] at hp
            subst hp
            exact Or.inr (List.mem_map.mpr ⟨q, hq, rfl⟩)
        · exact fun q hq => RecipeIn.mono Set.subset_union_left
            (hlegls _ rcp' (fun q' hq' => hsame q' (List.mem_append_left _ hq')) q hq)
        · exact fun q hq => RecipeIn.mono Set.subset_union_left (by
            rw [hsame q (List.mem_append_right _ hq), hfresh q (List.mem_append_left _ hq)]
            exact recipeIn_var_Ys (List.mem_append_right _ (List.mem_append_left _
              (List.mem_append_left _ (hmemC q hq)))))
        · exact fun q hq => ⟨(hzpub q hq).1, by
            rw [(hzpub q hq).2]
            exact fun p hp => absurd hp (by simp)⟩

/-- **Context-2 keeps a system well formed.** Its block is the same minus the derived rule: the
equation it records reads the rule's right-hand side with a context over the very same holes, so
both its recipes are legal where the block sits. -/
theorem xSysWF_context₂ {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l : Term S α τ₀} {d : Decomp l}
    {ctx' : Term S (Hole S α) τ₀} {rcp : Subst S (Hole S α) α}
    {Ys : (q : Sigma (Hole S α)) → α q.1}
    (h : XSysWF (Γ₁ ++ Γ₂)) (hpub' : PubTerm ctx')
    (hvars' : ∀ q : Sigma (Hole S α), HoleIn q ctx' → q ∈ d.pars)
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = .var (Ys q))
    (hleg : ∀ q ∈ d.ls, XRecipeOpen Γ₁ (rcp q.1 q.2))
    (hYnew : ∀ q ∈ d.ys ++ d.zs,
      (⟨q.1, Ys q⟩ : Sigma α) ∉ xIntro (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs})
    (hYinj : ∀ q ∈ d.ys ++ d.zs, ∀ q' ∈ d.ys ++ d.zs,
      (⟨q.1, Ys q⟩ : Sigma α) = ⟨q'.1, Ys q'⟩ → q = q')
    (hnd : xs.Nodup) (hxsfresh : ∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ Γ₂)) :
    XSysWF (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) := by
  classical
  rw [Decomp.block₂]
  have hmemC : ∀ q ∈ d.ys, XItem.ded (Ys q) (fun _ => q.2 : Val S α ι q.1)
      ∈ d.constraints (ι := ι) Ys := fun q hq => List.mem_map.mpr ⟨q, hq, rfl⟩
  refine xSysWF_context h hYnew hYinj ?_ ?_ hnd hxsfresh
  · intro p hp
    rw [xIntro_singleton, XItem.intro_eqn] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨q, hq, rfl⟩
  · intro B₁ jt B₂ hB
    obtain ⟨rfl, rfl, rfl⟩ := eq_of_singleton_split hB
    rw [List.append_nil]
    refine ⟨fun p hp hc => ?_, fun p hp =>
      absurd hp (by simp [XItem.ruleVars, imgVars]), ?_⟩
    · rw [XItem.intro_eqn] at hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      have heq : xIntro (Γ₁ ++ (d.constraints (ι := ι) Ys ++ d.norms))
          = xIntro Γ₁ ∪ xIntro (d.constraints (ι := ι) Ys) := by
        simp [xIntro_append, xIntro_norms]
      rw [heq] at hc
      rcases hc with hc | hc
      · exact hYnew q (List.mem_append_right _ hq) (Or.inl (by
          rw [xIntro_append]
          exact Or.inl hc))
      · obtain ⟨q', hq', hq'eq⟩ := xIntro_constraints d Ys hc
        have hqq' : q = q' := hYinj q (List.mem_append_right _ hq) q'
          (List.mem_append_left _ hq') hq'eq
        have hnd' := d.ysznd
        rw [List.nodup_append] at hnd'
        exact hnd'.2.2 q' hq' q' (hqq' ▸ hq) rfl
    · have hls : ∀ q ∈ d.ls, RecipeIn (xPars (Γ₁ ++ (d.constraints (ι := ι) Ys ++ d.norms)) ∪
          xDed (Γ₁ ++ (d.constraints (ι := ι) Ys ++ d.norms)) ∪
            {p : Sigma α | p ∈ d.binders Ys}) (rcp q.1 q.2) := by
        intro q hq
        refine RecipeIn.mono ?_ (hleg q hq)
        intro p hp
        simp only [xPars_append, xDed_append, Set.mem_union] at hp ⊢
        tauto
      have hys : ∀ q ∈ d.ys, RecipeIn (xPars (Γ₁ ++ (d.constraints (ι := ι) Ys ++ d.norms)) ∪
          xDed (Γ₁ ++ (d.constraints (ι := ι) Ys ++ d.norms)) ∪
            {p : Sigma α | p ∈ d.binders Ys}) (rcp q.1 q.2) := by
        intro q hq
        rw [hfresh q (List.mem_append_left _ hq)]
        exact RecipeIn.mono Set.subset_union_left
          (recipeIn_var_Ys (List.mem_append_right _ (List.mem_append_left _ (hmemC q hq))))
      have hzs : ∀ q ∈ d.zs, RecipeIn (xPars (Γ₁ ++ (d.constraints (ι := ι) Ys ++ d.norms)) ∪
          xDed (Γ₁ ++ (d.constraints (ι := ι) Ys ++ d.norms)) ∪
            {p : Sigma α | p ∈ d.binders Ys}) (rcp q.1 q.2) := by
        intro q hq
        rw [hfresh q (List.mem_append_right _ hq)]
        refine ⟨pubTerm_var _, fun p hp => ?_⟩
        rw [Finset.mem_coe, Term.varFinset_var, Finset.mem_singleton] at hp
        subst hp
        exact Or.inr (List.mem_map.mpr ⟨q, hq, rfl⟩)
      exact ⟨recipeIn_ctx d hls hys hzs, recipeIn_ctxOf d hpub' hvars' hls hys hzs⟩

end ContextWF

/-! ## Proposition 4.19 -/

/-- **Proposition 4.19 (the stratification invariant).** Every system reachable from an initial one
is well formed: each item introduces variables no earlier item introduced, the values of its
environment rule are covered by constraints that come before it, and its recipes are legal at its
position. This is what lets Proposition 4.5(1), Lemma 4.8 and the freshness construction of §4.1.1
be applied to a *reachable* system.

The two invariants of §4.3 travel together: `Narrowing`'s case needs Proposition 4.16, which says
the replacement leaves the deduction constraints alone. -/
theorem xSysWF_of_derivation' [Kinds S] [DecidableEq (Sigma α)] [Nonempty ι] {R : Rules S α}
    {Γs : XSystem S α ι} (hwfs : XSysWF Γs) (hnps : XNpsOk Γs) {Γ : XSystem S α ι}
    (hder : XTransStar R Γs Γ) : XSysWF Γ := by
  induction hder with
  | refl => exact hwfs
  | tail hder' hstep ih =>
    have hok := xNpsOk_of_derivation' hnps hder'
    cases hstep with
    | pre hpre =>
      cases hpre with
      | coalesce hne => exact xSysWF_coalesce hne ih
      | imitate hf hpub Xs ts hXs hXsnd =>
        exact xSysWF_imitate hpub (fun i hc => hXs i (mem_xVars_of_mem_xIntro hc)) hXsnd ih
      | project hf ts hrule hleg hX hcovt hunif hμ hsupp hxs hxsnd hxsfresh =>
        exact xSysWF_project ih hleg hX (imgVars_of_unif hunif hcovt) hxsnd hxsfresh
    | main hmain =>
      cases hmain with
      | narrowing hR hl hrvars hunif hnar hμ hsupp hxs hnorm hxsnd hxsfresh =>
        exact xSysWF_narrowing hrvars hunif hnar hnorm hxsnd hxsfresh hok ih
      | constrain hunif hμ hsupp hxs hxsnd hxsfresh => exact ih.constrain hxsnd hxsfresh
      | relate X₀ hrule hX₀ =>
        exact ih.relate hrule fun hc => hX₀ (mem_xVars_of_mem_xIntro hc)
      | discard hded hN => exact ih.discard hN
      | context₁ hR d hproper hr rcp rcp' zc Ys hrules hfresh hsame hzpub hzc hzfix hunif hμ
          hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh =>
        refine xSysWF_context₁ ih ?_ hsame hfresh
          (fun q hq => pubClosed_of_pubCst (hzpub q hq)) hleg hunif hcovls
          (fun q hq hc => hYnew q hq (Or.inl (((Set.mem_union ..).mp hc).imp
            mem_xVars_of_mem_xIntro id))) hYinj hxsnd hxsfresh
        rcases hr with ⟨q, hq, hsub, -⟩ | ⟨hcl, -⟩
        · exact fun p hp => ⟨q, hq, Term.varFinset_subset_of_mem_subterms hsub hp⟩
        · intro p hp
          rw [hcl] at hp
          exact absurd hp (by simp)
      | context₂ hR d hproper ctx' hpub' hinst' hvars' rcp Ys hrules hfresh hunif hμ hsupp hxs
          hleg hcovls hYnew hYinj hxsnd hxsfresh =>
        exact xSysWF_context₂ ih hpub' hvars' hfresh hleg
          (fun q hq hc => hYnew q hq (Or.inl (((Set.mem_union ..).mp hc).imp
            mem_xVars_of_mem_xIntro id))) hYinj hxsnd hxsfresh

/-! ## What well-formedness gives the equations

Lemma 4.11(3) asks that an equation's bound variables be fresh for the initial frame. For a
well-formed system half of that is free: what an equation binds, no other item introduces, so in
particular no `pub` item publishes it. The other half is about the assignment, and holds of any
assignment whose images are closed — the canonical one of §4.1.1 among them.
-/

section Binders

variable [Kinds S] [DecidableEq (Sigma α)] {Γ Δ : XSystem S α ι}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- The same, read from an initial system, which is where §4.3 states it. -/
theorem xSysWF_of_derivation [Nonempty ι] {R : Rules S α} {Γ₀ : CSystem S α ι}
    (hwf₀ : SysWF Γ₀) {Γ : XSystem S α ι} (hder : XTransStar R (ofCSystem Γ₀) Γ) :
    XSysWF Γ :=
  xSysWF_of_derivation' (xSysWF_ofCSystem hwf₀) (xNpsOk_ofCSystem Γ₀) hder

/-- **What an equation of a well-formed system binds, no item of it binds.** -/
theorem not_mem_of_binder (h : XSysWF Γ) (f : XItem S α ι → Option (Sigma α))
    (hf : ∀ (it : XItem S α ι) (q : Sigma α), f it = some q → XItem.bound it = some q)
    (hfe : ∀ (Zs' : List (Sigma α)) {τ : S.Srt} (M N : Term S α τ) (q : Sigma α),
      f (XItem.eqn (ι := ι) Zs' M N) ≠ some q)
    {Zs : List (Sigma α)} (hZs : Zs ∈ xBinders Γ) {p : Sigma α} (hp : p ∈ Zs) :
    some p ∉ Γ.map f := by
  intro hc
  obtain ⟨τ, M, N, hmem⟩ := hZs
  obtain ⟨it, hit, heq⟩ := List.mem_map.mp hc
  have hne : XItem.eqn Zs M N ≠ it := fun hcontra => hfe Zs M N p (hcontra ▸ heq)
  obtain ⟨Γ₁, Γ₂, Γ₃, hsplit⟩ := exists_split hmem hit hne
  rcases hsplit with hs | hs
  · exact h.intro_ne hs (by rw [XItem.intro_eqn]; exact hp)
      (XItem.mem_intro_of_bound (hf it p heq))
  · exact h.intro_ne hs (XItem.mem_intro_of_bound (hf it p heq))
      (by rw [XItem.intro_eqn]; exact hp)

/-- In particular it is not a parameter. -/
theorem not_mem_xPars_of_binder (h : XSysWF Γ) {Zs : List (Sigma α)} (hZs : Zs ∈ xBinders Γ)
    {p : Sigma α} (hp : p ∈ Zs) : p ∉ xPars Γ :=
  not_mem_of_binder h XItem.par (fun it q hq => by
    cases it <;> simp_all [XItem.par, XItem.bound]) (fun _ _ _ _ => by simp [XItem.par]) hZs hp

/-- Nor a constraint's variable. -/
theorem not_mem_xDed_of_binder (h : XSysWF Γ) {Zs : List (Sigma α)} (hZs : Zs ∈ xBinders Γ)
    {p : Sigma α} (hp : p ∈ Zs) : p ∉ xDed Γ :=
  not_mem_of_binder h XItem.dedVar (fun it q hq => by
    cases it <;> simp_all [XItem.dedVar, XItem.bound]) (fun _ _ _ _ => by simp [XItem.dedVar])
    hZs hp

/-- Nor a variable `σ` has resolved. -/
theorem not_mem_xSolvedSo_of_binder (h : XSysWF Γ) {Zs : List (Sigma α)}
    (hZs : Zs ∈ xBinders Γ) {p : Sigma α} (hp : p ∈ Zs) : p ∉ xSolvedSo Γ :=
  not_mem_of_binder h XItem.solvedSo (fun it q hq => by
    cases it <;> simp_all [XItem.solvedSo, XItem.bound]) (fun _ _ _ _ => by simp [XItem.solvedSo])
    hZs hp

/-- **So the equations of a well-formed system are fresh for any frame it publishes the parameters
of, under any assignment whose images are closed.** -/
theorem frameFresh_of_wf (h : XSysWF Γ) (hpars : xPars Δ ⊆ xPars Γ)
    (hlv : ∀ (τ : S.Srt) (x : α τ) (i : ι), ((lv τ x) i).varFinset = ∅)
    {Zs : List (Sigma α)} (hZs : Zs ∈ xBinders Γ) : FrameFresh Δ lv Zs where
  not_par := fun p hp hc => not_mem_xPars_of_binder h hZs hp (hpars hc)
  not_val := by
    intro τ w t hmem i p hp
    rw [Val.isubst, Term.varFinset_subst] at hp
    obtain ⟨q, -, hq⟩ := Finset.mem_biUnion.mp hp
    rw [hlv q.1 q.2 i] at hq
    exact absurd hq (by simp)

end Binders

/-! ## The frame only grows -/

section Pars

/-- Replacing an item by one that publishes the same parameter changes no parameter. -/
theorem xPars_replace {Γ₁ Γ₂ : XSystem S α ι} {it it' : XItem S α ι}
    (h : XItem.par it = XItem.par it') : xPars (Γ₁ ++ it :: Γ₂) = xPars (Γ₁ ++ it' :: Γ₂) := by
  ext p
  simp only [xPars, List.map_append, List.map_cons, h, Set.mem_ofPred_eq]

/-- Nor does inserting items that publish none. -/
theorem xPars_insert {Γ₁ Γ₂ Δ : XSystem S α ι} (h : ∀ it ∈ Δ, XItem.par it = none) :
    xPars (Γ₁ ++ Δ ++ Γ₂) = xPars (Γ₁ ++ Γ₂) := by
  ext p
  simp only [xPars_append, Set.mem_union]
  constructor
  · rintro ((hp | hp) | hp)
    exacts [Or.inl hp, absurd hp (by
      intro hc
      obtain ⟨it, hit, heq⟩ := List.mem_map.mp hc
      rw [h it hit] at heq
      exact absurd heq (by simp)), Or.inr hp]
  · rintro (hp | hp)
    exacts [Or.inl (Or.inl hp), Or.inr hp]

/-- Appending items that publish nothing changes no parameter. -/
theorem xPars_append_none {Γ Δ : XSystem S α ι} (h : ∀ it ∈ Δ, XItem.par it = none) :
    xPars (Γ ++ Δ) = xPars Γ := by
  have h1 := xPars_insert (Γ₁ := Γ) (Γ₂ := ([] : XSystem S α ι)) (Δ := Δ) h
  simpa using h1

variable [Kinds S] [DecidableEq (Sigma α)]

/-- The items `Context-1` inserts publish nothing. -/
theorem par_block₁_eq_none {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l)
    (Ys : (q : Sigma (Hole S α)) → α q.1) (rcp rcp' : Subst S (Hole S α) α) :
    ∀ it ∈ d.block₁ (ι := ι) Ys rcp rcp' r, XItem.par it = none := by
  intro it hit
  rw [Decomp.block₁] at hit
  rcases List.mem_append.mp hit with hit' | hit'
  · rcases List.mem_append.mp hit' with hit'' | hit''
    · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hit''
      rfl
    · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hit''
      rfl
  · rcases List.mem_cons.mp hit' with rfl | hit''
    · rfl
    · rw [List.mem_singleton] at hit''
      subst hit''
      rfl

/-- And so do the items `Context-2` inserts. -/
theorem par_block₂_eq_none {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    (Ys : (q : Sigma (Hole S α)) → α q.1) (rcp : Subst S (Hole S α) α)
    (ctx' : Term S (Hole S α) τ₀) :
    ∀ it ∈ d.block₂ (ι := ι) Ys rcp ctx', XItem.par it = none := by
  intro it hit
  rw [Decomp.block₂] at hit
  rcases List.mem_append.mp hit with hit' | hit'
  · rcases List.mem_append.mp hit' with hit'' | hit''
    · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hit''
      rfl
    · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hit''
      rfl
  · rw [List.mem_singleton] at hit'
    subst hit'
    rfl

/-- **No rule unpublishes a parameter.** -/
theorem xPars_eq_of_step {R : Rules S α} {Γ Γ' : XSystem S α ι} (h : XTrans R Γ Γ') :
    xPars Γ' = xPars Γ := by
  have hrec : ∀ (μ : Subst S α α) (xs : List (Sigma α)) (Δ : XSystem S α ι),
      xPars (xSubstFo μ Δ ++ xRecordsFo xs μ) = xPars Δ := by
    intro μ xs Δ
    rw [xPars_append, xPars_xRecordsFo, Set.union_empty, xPars_substFo]
  cases h with
  | pre hpre =>
    cases hpre with
    | @coalesce Γ₁ Γ₂ Γ₃ τ X₁ X₂ t hne =>
      rw [xPars_substSo, show Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)
        = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃ by simp,
        show Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)
        = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.ded X₂ t :: Γ₃ by simp,
        xPars_replace (it := XItem.ded X₂ t) (it' := XItem.solSo X₂ (Term.var X₁)) rfl]
    | @imitate Γ₁ Γ₂ τ X f hf hpub Xs ts hXs hXsnd =>
      rw [xPars_substSo, show Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂
        = Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          (XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂) by simp,
        xPars_insert (Δ := List.ofFn fun i => XItem.ded (Xs i) (ts i)) (by
          intro it hit
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hit
          rfl),
        xPars_replace (it := XItem.ded X (fun j => Term.app f hf fun i => ts i j))
          (it' := XItem.solSo X (Term.app f hf fun i => Term.var (Xs i))) rfl]
    | @project Γ₁ Γ₂ τ X t M f hf ts μ xs hrule hleg hX hcovt hunif hμ hsupp hxs hnd hfresh =>
      rw [hrec, xPars_substSo,
        xPars_replace (it := XItem.ded X (fun j => Term.app f hf fun i => ts i j))
          (it' := XItem.solSo X M) rfl]
  | main hmain =>
    cases hmain with
    | @narrowing Γ Γ' ρ l μ xs hR hl hrvars hunif hnar hμ hsupp hxs hnorm hnd hfresh =>
      rw [hrec, xPars_append_none (Δ := xNorms (ι := ι) ρ) (by
          intro it hit
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hit
          rfl), xPars_forall₂ hnar]
    | @constrain Γ₁ Γ₂ τ u v μ xs hunif hμ hsupp hxs hnd hfresh =>
      rw [hrec, xPars_append_none (Γ := Γ₁ ++ Γ₂) (Δ := [XItem.norm u]) (by
          intro it hit
          rw [List.mem_singleton] at hit
          subst hit
          rfl),
        show Γ₁ ++ XItem.eq u v :: Γ₂ = Γ₁ ++ [XItem.eq u v] ++ Γ₂ by simp,
        xPars_insert (Δ := [XItem.eq u v]) (by
          intro it hit
          rw [List.mem_singleton] at hit
          subst hit
          rfl)]
    | @relate Γ τ X₀ M₀ t₀ hrule hX₀ =>
      rw [xPars_append_none (Δ := [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀,
        XItem.norm t₀]) (by
          intro it hit
          rcases List.mem_cons.mp hit with rfl | hit'
          · rfl
          · rcases List.mem_cons.mp hit' with rfl | hit''
            · rfl
            · rw [List.mem_singleton] at hit''
              subst hit''
              rfl)]
    | @discard Γ₁ Γ₂ τ M N t hded hN =>
      rw [xPars_replace (it := XItem.know M t) (it' := XItem.eqn [] N M) rfl]
    | context₁ hR d hproper hr rcp rcp' zc Ys hrules hfresh hsame hzpub hzc hzfix hunif hμ
        hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh =>
      rw [hrec, xPars_insert (par_block₁_eq_none d Ys rcp rcp')]
    | context₂ hR d hproper ctx' hpub' hinst' hvars' rcp Ys hrules hfresh hunif hμ hsupp hxs
        hleg hcovls hYnew hYinj hxsnd hxsfresh =>
      rw [hrec, xPars_insert (par_block₂_eq_none d Ys rcp ctx')]

/-- **So a rule publishes nothing and loses nothing**, and in particular the parameters of a
system a derivation reaches are the ones it started with. -/
theorem xPars_of_step {R : Rules S α} {Γ Γ' : XSystem S α ι} (h : XTrans R Γ Γ') :
    xPars Γ ⊆ xPars Γ' := (xPars_eq_of_step h).symm.subset

/-- **So the parameters the derivation starts with are published all along it.** -/
theorem xPars_eq_of_derivation' {R : Rules S α} {Γs Γ : XSystem S α ι}
    (hder : XTransStar R Γs Γ) : xPars Γ = xPars Γs := by
  induction hder with
  | refl => rfl
  | tail _ hstep ih => rw [xPars_eq_of_step hstep, ih]

theorem xPars_of_derivation' {R : Rules S α} {Γs Γ : XSystem S α ι}
    (hder : XTransStar R Γs Γ) : xPars Γs ⊆ xPars Γ :=
  (xPars_eq_of_derivation' hder).symm.subset

/-- **So the initial frame's parameters are published all along a derivation.** -/
theorem xPars_of_derivation {R : Rules S α} {Γ₀ : CSystem S α ι} {Γ : XSystem S α ι}
    (hder : XTransStar R (ofCSystem Γ₀) Γ) : xPars (ofCSystem Γ₀) ⊆ xPars Γ :=
  xPars_of_derivation' hder

end Pars

/-! ## What well-formedness gives the records of `σ` -/

section Sigma

variable {Γ : XSystem S α ι}

theorem bound_of_solvedFo {it : XItem S α ι} {p : Sigma α} (h : XItem.solvedFo it = some p) :
    XItem.bound it = some p := by cases it <;> simp_all [XItem.solvedFo, XItem.bound]

theorem bound_of_solvedSo {it : XItem S α ι} {p : Sigma α} (h : XItem.solvedSo it = some p) :
    XItem.bound it = some p := by cases it <;> simp_all [XItem.solvedSo, XItem.bound]

/-- **And all four are variables the system mentions.** -/
theorem mem_xVars_of_mem_xRcDom [DecidableEq (Sigma α)] {Γ : XSystem S α ι} {p : Sigma α}
    (h : p ∈ XRcDom Γ) : p ∈ xVars Γ := by
  rcases h with ((h | h) | h) | ⟨it, hit, h⟩
  · exact mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xPars_subset_xBound _ h))
  · exact mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ h))
  · obtain ⟨jt, hjt, hs⟩ := List.mem_map.mp h
    exact mem_xVars_of_mem_xIntro (xBound_subset_xIntro _
      (List.mem_map.mpr ⟨jt, hjt, bound_of_solvedSo hs⟩))
  · exact mem_xVars_of_mem_recipeVars hit h

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **A parameter is not a variable `σ` has resolved.** -/
theorem not_mem_xSolvedSo_of_mem_xPars (h : XSysWF Γ) {p : Sigma α} (hp : p ∈ xPars Γ) :
    p ∉ xSolvedSo Γ :=
  fun hc => XSysWF.disjoint_of_bound
    (fun it q hq => by cases it <;> simp_all [XItem.par, XItem.bound])
    (fun it q hq => bound_of_solvedSo hq)
    (fun it q q' hq hq' => by cases it <;> simp_all [XItem.par, XItem.solvedSo]) h p hp hc

/-- **Nor is a constraint's.** -/
theorem not_mem_xSolvedSo_of_mem_xDed (h : XSysWF Γ) {p : Sigma α} (hp : p ∈ xDed Γ) :
    p ∉ xSolvedSo Γ :=
  fun hc => XSysWF.disjoint_of_bound
    (fun it q hq => by cases it <;> simp_all [XItem.dedVar, XItem.bound])
    (fun it q hq => bound_of_solvedSo hq)
    (fun it q q' hq hq' => by cases it <;> simp_all [XItem.dedVar, XItem.solvedSo]) h p hp hc

/-- **Three of the four conditions on `σ` are well-formedness.** A recipe of a well-formed system
mentions only parameters, constraint variables and its own equation's binders, and an item
introduces what no other item introduces — so no recipe names a variable `σ` has resolved, no
constraint's variable is resolved, and `σ` records each variable once. What is left to prove along a
derivation is the first condition alone: that no *value* mentions a resolved variable. -/
theorem xSigmaOk_of_vals (hwf : XSysWF Γ)
    (hvals : ∀ it ∈ Γ, ∀ p ∈ XItem.valVars it, p ∉ xSolvedFo Γ) : XSigmaOk Γ where
  vals := hvals
  recipes := by
    intro it hit p hp hc
    obtain ⟨Γ₁, Γ₂, hdec⟩ := List.append_of_mem hit
    obtain ⟨-, -, hr⟩ := hwf.at_pos hdec
    have hmono : ∀ q ∈ xPars Γ₁ ∪ xDed Γ₁, q ∈ xPars Γ ∪ xDed Γ := by
      intro q hq
      rw [hdec, xPars_append, xDed_append]
      rcases hq with hq | hq
      · exact Or.inl (Or.inl hq)
      · exact Or.inr (Or.inl hq)
    have hend : ∀ q ∈ xPars Γ ∪ xDed Γ, q ∉ xSolvedSo Γ := by
      intro q hq
      rcases hq with hq | hq
      exacts [not_mem_xSolvedSo_of_mem_xPars hwf hq, not_mem_xSolvedSo_of_mem_xDed hwf hq]
    cases it with
    | know M t =>
      exact hend p (hmono p (hr.2 (by rw [XItem.recipeVars] at hp; exact hp))) hc
    | solSo X M =>
      exact hend p (hmono p (hr.2 (by rw [XItem.recipeVars] at hp; exact hp))) hc
    | eqn Zs M N =>
      rw [XItem.recipeVars] at hp
      rcases hp with hp | hp
      · rcases hr.1.2 hp with hq | hq
        · exact hend p (hmono p hq) hc
        · exact not_mem_xSolvedSo_of_binder hwf ⟨_, M, N, hit⟩ hq hc
      · rcases hr.2.2 hp with hq | hq
        · exact hend p (hmono p hq) hc
        · exact not_mem_xSolvedSo_of_binder hwf ⟨_, M, N, hit⟩ hq hc
    | _ => exact absurd hp (by simp [XItem.recipeVars])
  deds := by
    intro it hit p hp
    exact not_mem_xSolvedSo_of_mem_xDed hwf (List.mem_map.mpr ⟨it, hit, hp⟩)
  nodup := by
    intro Γ₁ Γ₂ Γ₃ it it' hdec
    exact ⟨fun p hp hp' => hwf.intro_ne hdec (XItem.mem_intro_of_bound (bound_of_solvedFo hp))
        (XItem.mem_intro_of_bound (bound_of_solvedFo hp')),
      fun p hp hp' => hwf.intro_ne hdec (XItem.mem_intro_of_bound (bound_of_solvedSo hp))
        (XItem.mem_intro_of_bound (bound_of_solvedSo hp'))⟩

end Sigma

/-! ## No value mentions a variable `σ` has resolved -/

section Vals

theorem xSolvedFo_subset_xSolved (Γ : XSystem S α ι) : xSolvedFo Γ ⊆ xSolved Γ := by
  intro p hp
  obtain ⟨it, hit, heq⟩ := List.mem_map.mp hp
  refine List.mem_map.mpr ⟨it, hit, ?_⟩
  cases it <;> simp_all [XItem.solvedFo, XItem.solvedVar]

@[simp] theorem xSolvedFo_append (Γ Δ : XSystem S α ι) :
    xSolvedFo (Γ ++ Δ) = xSolvedFo Γ ∪ xSolvedFo Δ := by
  ext p; simp [xSolvedFo, List.mem_append]

@[simp] theorem xSolvedFo_substSo (ρ : Subst S α α) (Γ : XSystem S α ι) :
    xSolvedFo (xSubstSo ρ Γ) = xSolvedFo Γ := by
  ext p
  simp only [xSolvedFo, xSubstSo, List.map_map, Function.comp_def, Set.mem_ofPred_eq]
  constructor
  · intro hp
    obtain ⟨it, hit, heq⟩ := List.mem_map.mp hp
    exact List.mem_map.mpr ⟨it, hit, by cases it <;> simp_all [XItem.substSo, XItem.solvedFo]⟩
  · intro hp
    obtain ⟨it, hit, heq⟩ := List.mem_map.mp hp
    exact List.mem_map.mpr ⟨it, hit, by cases it <;> simp_all [XItem.substSo, XItem.solvedFo]⟩

@[simp] theorem xSolvedFo_substFo (μ : Subst S α α) (Γ : XSystem S α ι) :
    xSolvedFo (xSubstFo μ Γ) = xSolvedFo Γ := by
  ext p
  simp only [xSolvedFo, xSubstFo, List.map_map, Function.comp_def, Set.mem_ofPred_eq]
  constructor
  · intro hp
    obtain ⟨it, hit, heq⟩ := List.mem_map.mp hp
    exact List.mem_map.mpr ⟨it, hit, by cases it <;> simp_all [XItem.substFo, XItem.solvedFo]⟩
  · intro hp
    obtain ⟨it, hit, heq⟩ := List.mem_map.mp hp
    exact List.mem_map.mpr ⟨it, hit, by cases it <;> simp_all [XItem.substFo, XItem.solvedFo]⟩

@[simp] theorem xSolvedFo_xRecordsFo (xs : List (Sigma α)) (μ : Subst S α α) :
    xSolvedFo (xRecordsFo (ι := ι) xs μ) = {p : Sigma α | p ∈ xs} := by
  ext p
  simp only [xSolvedFo, xRecordsFo, List.map_map, Function.comp_def, Set.mem_ofPred_eq]
  constructor
  · intro hp
    obtain ⟨q, hq, heq⟩ := List.mem_map.mp hp
    rw [XItem.solvedFo] at heq
    obtain rfl : q = p := by simpa using heq
    exact hq
  · intro hp
    exact List.mem_map.mpr ⟨p, hp, by rw [XItem.solvedFo]⟩

variable [DecidableEq (Sigma α)]

/-- `XSigmaOk`'s first condition, on its own. -/
def XValsOk (Γ : XSystem S α ι) : Prop :=
  ∀ it ∈ Γ, ∀ p ∈ XItem.valVars it, p ∉ xSolvedFo Γ

@[simp] theorem XItem.valVars_substSo (ρ : Subst S α α) (it : XItem S α ι) :
    XItem.valVars (XItem.substSo ρ it) = XItem.valVars it := by cases it <;> rfl

theorem XItem.valVars_substFo (μ : Subst S α α) (it : XItem S α ι) :
    XItem.valVars (XItem.substFo μ it) = imgVars μ (XItem.valVars it) := by
  cases it with
  | pub w => simp [XItem.substFo, XItem.valVars, imgVars]
  | ded X t => exact Val.vars_isubst_diag μ t
  | know M t => exact Val.vars_isubst_diag μ t
  | norm t => exact Val.vars_isubst_diag μ t
  | solFo x t => exact Val.vars_isubst_diag μ t
  | eq u v =>
    rw [XItem.substFo, XItem.valVars, XItem.valVars, Val.vars_isubst_diag, Val.vars_isubst_diag,
      imgVars_union]
  | neq u v =>
    rw [XItem.substFo, XItem.valVars, XItem.valVars, Val.vars_isubst_diag, Val.vars_isubst_diag,
      imgVars_union]
  | eqn Zs M N => simp [XItem.substFo, XItem.valVars, imgVars]
  | solSo X M => simp [XItem.substFo, XItem.valVars, imgVars]

/-- **A rule that inserts and deletes items keeps the condition**, as soon as the values it brings
mention nothing `σ` had resolved. -/
theorem xValsOk_of_items {Γ Δ : XSystem S α ι}
    (hΔ : ∀ it ∈ Δ, ∀ p ∈ XItem.valVars it, p ∉ xSolvedFo Γ)
    (hsol : xSolvedFo Δ ⊆ xSolvedFo Γ) : XValsOk Δ :=
  fun it hit p hp hc => hΔ it hit p hp (hsol hc)

/-- **And a rule that unifies keeps it** — this is where the unifier's idempotence is used, and
where its images have to stay clear of what `σ` has already resolved. -/
theorem xValsOk_substFo {Γ Δ : XSystem S α ι} {μ : Subst S α α} {xs : List (Sigma α)}
    (hΔ : ∀ it ∈ Δ, ∀ p ∈ XItem.valVars it, p ∉ xSolvedFo Γ)
    (hsol : xSolvedFo Δ ⊆ xSolvedFo Γ)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = .var p.2)
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧ q ∉ xSolved Γ) :
    XValsOk (xSubstFo μ Δ ++ xRecordsFo xs μ) := by
  intro it hit q hq hc
  rw [xSolvedFo_append, xSolvedFo_substFo, xSolvedFo_xRecordsFo] at hc
  rcases List.mem_append.mp hit with h | h
  · -- an item of the substituted system
    obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp h
    rw [XItem.valVars_substFo] at hq
    obtain ⟨p, hp, hq'⟩ := Set.mem_iUnion₂.mp hq
    by_cases hpxs : p ∈ xs
    · rcases (hμimg p hpxs q (Finset.mem_coe.mp hq')) with ⟨h1, h2⟩
      rcases hc with hc | hc
      · exact h2 (xSolvedFo_subset_xSolved Γ (hsol hc))
      · exact h1 hc
    · rw [hsupp p hpxs] at hq'
      rw [Finset.mem_coe, Term.varFinset_var, Finset.mem_singleton] at hq'
      subst hq'
      rcases hc with hc | hc
      · exact hΔ jt hjt p hp (hsol hc)
      · exact hpxs hc
  · -- one of the records
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    rw [XItem.valVars] at hq
    obtain ⟨i, hq'⟩ := Set.mem_iUnion.mp hq
    rcases (hμimg p hp q (Finset.mem_coe.mp hq')) with ⟨h1, h2⟩
    rcases hc with hc | hc
    · exact h2 (xSolvedFo_subset_xSolved Γ (hsol hc))
    · exact h1 hc

end Vals

/-! ## The last condition, rule by rule -/

section ValsRules

variable {μ : Subst S α α} {xs : List (Sigma α)}

/-- The replacement resolves nothing new. -/
theorem xSolvedFo_forall₂ {ρ : ElemRepl S α} {B A : XSystem S α ι}
    (h : List.Forall₂ (XItem.Narrows ρ) B A) : xSolvedFo A = xSolvedFo B := by
  ext p
  rw [xSolvedFo, xSolvedFo, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    map_forall₂_eq (f := XItem.solvedFo) (fun it jt hij => by cases hij <;> rfl) h]

/-- An item other than the one replaced survives the replacement. -/
theorem mem_of_mem_replace {Γ₁ Γ₂ : XSystem S α ι} {it it' jt : XItem S α ι}
    (h : jt ∈ Γ₁ ++ it :: Γ₂) (hne : jt ≠ it) : jt ∈ Γ₁ ++ it' :: Γ₂ :=
  mem_cons_of_mem_append (mem_append_of_ne h hne)

/-- Replacing an item that records nothing resolves nothing new. -/
theorem xSolvedFo_replace_subset {Γ₁ Γ₂ : XSystem S α ι} {it it' : XItem S α ι}
    (hit : XItem.solvedFo it' = none) :
    xSolvedFo (Γ₁ ++ it' :: Γ₂) ⊆ xSolvedFo (Γ₁ ++ it :: Γ₂) := by
  intro q hq
  obtain ⟨jt, hjt, heq⟩ := List.mem_map.mp hq
  have hne : jt ≠ it' := fun hc => by
    rw [hc, hit] at heq
    exact absurd heq (by simp)
  exact List.mem_map.mpr ⟨jt, mem_of_mem_replace hjt hne, heq⟩

/-- Inserting items that record nothing resolves nothing new. -/
theorem xSolvedFo_insert_subset {Γ₁ Γ₂ Δ : XSystem S α ι}
    (h : ∀ it ∈ Δ, XItem.solvedFo it = none) :
    xSolvedFo (Γ₁ ++ Δ ++ Γ₂) ⊆ xSolvedFo (Γ₁ ++ Γ₂) := by
  intro q hq
  obtain ⟨jt, hjt, heq⟩ := List.mem_map.mp hq
  refine List.mem_map.mpr ⟨jt, mem_append_of_not_mem hjt fun hc => ?_, heq⟩
  rw [h jt hc] at heq
  exact absurd heq (by simp)

variable [DecidableEq (Sigma α)]

/-- The replacement's values mention only what the old ones did and what the rule's right-hand side
brings. -/
theorem valVars_narrows {ρ : ElemRepl S α} {it it' : XItem S α ι} (h : XItem.Narrows ρ it it') :
    XItem.valVars it' ⊆ XItem.valVars it ∪ ↑ρ.target.varFinset := by
  have hval : ∀ {τ : S.Srt} {t t' : Val S α ι τ}, (∀ i, SynReplaces ρ (t i) (t' i)) →
      Val.vars t' ⊆ Val.vars t ∪ ↑ρ.target.varFinset := by
    intro τ t t' hrep p hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    rcases varFinset_synReplaces (hrep i) (Finset.mem_coe.mp hi) with hc | ⟨hc, -⟩
    · exact Or.inl (Val.mem_vars_of_mem_varFinset hc)
    · exact Or.inr (Finset.mem_coe.mpr hc)
  cases h with
  | pub w => simp
  | ded X hrep => exact hval hrep
  | know M hrep => exact hval hrep
  | eq hu hv =>
    intro p hp
    rcases hp with hp | hp
    · rcases hval hu hp with hc | hc
      exacts [Or.inl (Or.inl hc), Or.inr hc]
    · rcases hval hv hp with hc | hc
      exacts [Or.inl (Or.inr hc), Or.inr hc]
  | neq hu hv =>
    intro p hp
    rcases hp with hp | hp
    · rcases hval hu hp with hc | hc
      exacts [Or.inl (Or.inl hc), Or.inr hc]
    · rcases hval hv hp with hc | hc
      exacts [Or.inl (Or.inr hc), Or.inr hc]
  | eqn Zs M N => exact fun p hp => absurd hp (by simp [XItem.valVars])
  | norm t => exact fun p hp => Or.inl hp
  | solFo x t => exact fun p hp => Or.inl hp
  | solSo X M => exact fun p hp => absurd hp (by simp [XItem.valVars])

/-- And an item with a value to mention survives it too. -/
theorem mem_of_valVars_replace {Γ₁ Γ₂ : XSystem S α ι} {it it' jt : XItem S α ι}
    (hval : XItem.valVars it' = ∅) (hjt : jt ∈ Γ₁ ++ it' :: Γ₂) {p : Sigma α}
    (hp : p ∈ XItem.valVars jt) : jt ∈ Γ₁ ++ it :: Γ₂ := by
  refine mem_of_mem_replace hjt fun hc => ?_
  rw [hc, hval] at hp
  exact absurd hp (Set.notMem_empty p)

variable [Kinds S]

/-- The items `Context-1` inserts record nothing. -/
theorem solvedFo_block₁ {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l)
    (Ys : (q : Sigma (Hole S α)) → α q.1) (rcp rcp' : Subst S (Hole S α) α) :
    ∀ it ∈ d.block₁ (ι := ι) Ys rcp rcp' r, XItem.solvedFo it = none := by
  intro it hit
  rw [Decomp.block₁] at hit
  rcases List.mem_append.mp hit with hit' | hit'
  · rcases List.mem_append.mp hit' with hit'' | hit''
    · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hit''
      rfl
    · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hit''
      rfl
  · rcases List.mem_cons.mp hit' with rfl | hit''
    · rfl
    · rw [List.mem_singleton] at hit''
      subst hit''
      rfl

/-- And so do the items `Context-2` inserts. -/
theorem solvedFo_block₂ {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    (Ys : (q : Sigma (Hole S α)) → α q.1) (rcp : Subst S (Hole S α) α)
    (ctx' : Term S (Hole S α) τ₀) :
    ∀ it ∈ d.block₂ (ι := ι) Ys rcp ctx', XItem.solvedFo it = none := by
  intro it hit
  rw [Decomp.block₂] at hit
  rcases List.mem_append.mp hit with hit' | hit'
  · rcases List.mem_append.mp hit' with hit'' | hit''
    · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hit''
      rfl
    · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hit''
      rfl
  · rw [List.mem_singleton] at hit'
    subst hit'
    rfl

/-- **No rule lets a value mention a variable `σ` has resolved.** -/
theorem xValsOk_of_step {R : Rules S α} {Γ Γ' : XSystem S α ι} (hold : XValsOk Γ)
    (h : XTrans R Γ Γ') : XValsOk Γ' := by
  cases h with
  | pre hpre =>
    cases hpre with
    | @coalesce Γ₁ Γ₂ Γ₃ τ X₁ X₂ t hne =>
      have e1 : Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)
          = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃ := by simp
      have e2 : Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)
          = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.ded X₂ t :: Γ₃ := by simp
      refine xValsOk_of_items (Γ := Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))
        (fun it hit p hp => ?_) ?_
      · obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
        rw [XItem.valVars_substSo] at hp
        rw [e1] at hjt
        refine hold jt ?_ p hp
        rw [e2]
        exact mem_of_valVars_replace (by simp [XItem.valVars]) hjt hp
      · rw [xSolvedFo_substSo, e1, e2]
        exact xSolvedFo_replace_subset (by rfl)
    | @imitate Γ₁ Γ₂ τ X f hf hpub Xs ts hXs hXsnd =>
      have hins : ∀ it ∈ (List.ofFn fun i => XItem.ded (Xs i) (ts i) : XSystem S α ι),
          XItem.solvedFo it = none := by
        intro it hit
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hit
        rfl
      refine xValsOk_of_items
        (Γ := Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
        (fun it hit p hp => ?_) ?_
      · obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
        rw [XItem.valVars_substSo] at hp
        rw [show Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
            XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂
          = Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
            (XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂) by simp] at hjt
        rcases List.mem_append.mp hjt with hjt' | hjt'
        · rcases List.mem_append.mp hjt' with hjt'' | hjt''
          · exact hold jt (List.mem_append_left _ hjt'') p hp
          · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hjt''
            refine hold (XItem.ded X (fun j => Term.app f hf fun i => ts i j))
              (List.mem_append_right _ (List.mem_cons_self ..)) p ?_
            rw [XItem.valVars, Val.vars_app]
            exact Set.mem_iUnion.mpr ⟨i, hp⟩
        · rcases List.mem_cons.mp hjt' with rfl | hjt''
          · exact absurd hp (by simp [XItem.valVars])
          · exact hold jt (List.mem_append_right _ (List.mem_cons_of_mem _ hjt'')) p hp
      · rw [xSolvedFo_substSo, show Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
            XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂
          = Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
            (XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂) by simp]
        exact (xSolvedFo_insert_subset hins).trans (xSolvedFo_replace_subset (by rfl))
    | @project Γ₁ Γ₂ τ X t M f hf ts μ xs hrule hleg hX hcovt hunif hμ hsupp hxs hnd hfresh
        himg =>
      refine xValsOk_substFo
        (Γ := Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
        (fun it hit p hp => ?_) ?_ hsupp himg
      · obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
        rw [XItem.valVars_substSo] at hp
        exact hold jt (mem_of_valVars_replace (by simp [XItem.valVars]) hjt hp) p hp
      · rw [xSolvedFo_substSo]
        exact xSolvedFo_replace_subset (by rfl)
  | main hmain =>
    cases hmain with
    | @narrowing Γ Γ' ρ l μ xs hR hl hrvars hunif hnar hμ hsupp hxs hnorm hnd hfresh himg
        hvfo =>
      have hnorms : ∀ it ∈ (xNorms (ι := ι) ρ), XItem.solvedFo it = none := by
        intro it hit
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hit
        rfl
      refine xValsOk_substFo (Γ := Γ) (fun it hit p hp => ?_) ?_ hsupp himg
      · rcases List.mem_append.mp hit with hit' | hit'
        · obtain ⟨jt, hjt, hnarrow⟩ := forall₂_narrows_mem hnar it hit'
          rcases valVars_narrows hnarrow hp with hc | hc
          · exact hold jt hjt p hc
          · exact fun hcon => hvfo p
              (Finset.mem_union.mpr (Or.inr (hrvars (Finset.mem_coe.mp hc))))
              (xSolvedFo_subset_xSolved Γ hcon)
        · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hit'
          rw [XItem.valVars] at hp
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
          refine fun hcon => hvfo p (Finset.mem_union.mpr (Or.inl ?_))
            (xSolvedFo_subset_xSolved Γ hcon)
          rw [Term.varFinset_app]
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_coe.mp hj⟩
      · rw [xSolvedFo_append, xSolvedFo_forall₂ hnar]
        intro q hq
        rcases hq with hq | hq
        · exact hq
        · obtain ⟨jt, hjt, heq⟩ := List.mem_map.mp hq
          rw [hnorms jt hjt] at heq
          exact absurd heq (by simp)
    | @constrain Γ₁ Γ₂ τ u v μ xs hunif hμ hsupp hxs hnd hfresh himg =>
      refine xValsOk_substFo (Γ := Γ₁ ++ XItem.eq u v :: Γ₂) (fun it hit p hp => ?_) ?_ hsupp himg
      · rcases List.mem_append.mp hit with hit' | hit'
        · rcases List.mem_append.mp hit' with hit'' | hit''
          · exact hold it (List.mem_append_left _ hit'') p hp
          · exact hold it (List.mem_append_right _ (List.mem_cons_of_mem _ hit'')) p hp
        · rw [List.mem_singleton] at hit'
          subst hit'
          refine hold (XItem.eq u v) (List.mem_append_right _ (List.mem_cons_self ..)) p ?_
          exact Or.inl hp
      · intro q hq
        obtain ⟨jt, hjt, heq⟩ := List.mem_map.mp hq
        refine List.mem_map.mpr ⟨jt, ?_, heq⟩
        rcases List.mem_append.mp hjt with hjt' | hjt'
        · exact mem_cons_of_mem_append hjt'
        · rw [List.mem_singleton] at hjt'
          subst hjt'
          exact absurd heq (by simp [XItem.solvedFo])
    | @relate Γ τ X₀ M₀ t₀ hrule hX₀ =>
      have hitem : ∃ jt ∈ Γ, XItem.valVars jt = Val.vars t₀ := by
        exact ⟨XItem.know M₀ t₀, hrule, rfl⟩
      obtain ⟨jt₀, hjt₀, hval₀⟩ := hitem
      refine xValsOk_of_items (Γ := Γ) (fun it hit p hp => ?_) ?_
      · rcases List.mem_append.mp hit with hit' | hit'
        · exact hold it hit' p hp
        · rcases List.mem_cons.mp hit' with rfl | hit''
          · exact hold jt₀ hjt₀ p (by rw [hval₀]; exact hp)
          · rcases List.mem_cons.mp hit'' with rfl | hit₃
            · exact absurd hp (by simp [XItem.valVars])
            · rw [List.mem_singleton] at hit₃
              subst hit₃
              exact hold jt₀ hjt₀ p (by rw [hval₀]; exact hp)
      · intro q hq
        rw [xSolvedFo_append] at hq
        rcases hq with hq | hq
        · exact hq
        · obtain ⟨jt, hjt, heq⟩ := List.mem_map.mp hq
          rcases List.mem_cons.mp hjt with rfl | hjt'
          · exact absurd heq (by simp [XItem.solvedFo])
          · rcases List.mem_cons.mp hjt' with rfl | hjt''
            · exact absurd heq (by simp [XItem.solvedFo])
            · rw [List.mem_singleton] at hjt''
              subst hjt''
              exact absurd heq (by simp [XItem.solvedFo])
    | @discard Γ₁ Γ₂ τ M N t hded hN =>
      refine xValsOk_of_items (Γ := Γ₁ ++ XItem.know M t :: Γ₂) (fun it hit p hp => ?_)
        (xSolvedFo_replace_subset (by rfl))
      exact hold it (mem_of_valVars_replace (by simp [XItem.valVars]) hit hp) p hp
    | context₁ hR d hproper hr rcp rcp' zc Ys hrules hfresh hsame hzpub hzc hzfix hunif hμ
        hsupp hxs hleg hcovls hYnew hYinj hnd hxsfresh himg hqfo =>
      refine xValsOk_substFo (fun it hit p hp => ?_)
        (xSolvedFo_insert_subset (solvedFo_block₁ d Ys rcp rcp')) hsupp himg
      rcases List.mem_append.mp hit with hit' | hit'
      · rcases List.mem_append.mp hit' with hit'' | hit''
        · exact hold it (List.mem_append_left _ hit'') p hp
        · rw [Decomp.block₁] at hit''
          rcases List.mem_append.mp hit'' with h1 | h1
          · rcases List.mem_append.mp h1 with h2 | h2
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h2
              rw [XItem.valVars] at hp
              obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
              have hqp : q ∈ d.pars := by
                rw [Decomp.pars]
                exact List.mem_append_left _ (List.mem_append_right _ hq)
              exact fun hc => hqfo q hqp p (Finset.mem_coe.mp hi)
                (xSolvedFo_subset_xSolved _ hc)
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h2
              rw [XItem.valVars] at hp
              obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
              have hqp : q ∈ d.pars := by
                rw [Decomp.pars]
                exact List.mem_append_left _ (List.mem_append_left _ hq)
              exact fun hc => hqfo q hqp p (Finset.mem_coe.mp hi)
                (xSolvedFo_subset_xSolved _ hc)
          · rcases List.mem_cons.mp h1 with rfl | h2
            · rw [XItem.valVars] at hp
              obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
              rcases hr with ⟨q, hq, hsub, -⟩ | ⟨hcl, -⟩
              · have hqp : q ∈ d.pars := by
                  rw [Decomp.pars]
                  exact List.mem_append_left _ (List.mem_append_left _ hq)
                exact fun hc => hqfo q hqp p
                  (Term.varFinset_subset_of_mem_subterms hsub (Finset.mem_coe.mp hi))
                  (xSolvedFo_subset_xSolved _ hc)
              · rw [Finset.mem_coe, hcl] at hi
                exact absurd hi (by simp)
            · rw [List.mem_singleton] at h2
              subst h2
              exact absurd hp (by simp [XItem.valVars])
      · exact hold it (List.mem_append_right _ hit') p hp
    | context₂ hR d hproper ctx' hpub' hinst' hvars' rcp Ys hrules hfresh hunif hμ hsupp hxs
        hleg hcovls hYnew hYinj hnd hxsfresh himg hqfo =>
      refine xValsOk_substFo (fun it hit p hp => ?_)
        (xSolvedFo_insert_subset (solvedFo_block₂ d Ys rcp ctx')) hsupp himg
      rcases List.mem_append.mp hit with hit' | hit'
      · rcases List.mem_append.mp hit' with hit'' | hit''
        · exact hold it (List.mem_append_left _ hit'') p hp
        · rw [Decomp.block₂] at hit''
          rcases List.mem_append.mp hit'' with h1 | h1
          · rcases List.mem_append.mp h1 with h2 | h2
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h2
              rw [XItem.valVars] at hp
              obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
              have hqp : q ∈ d.pars := by
                rw [Decomp.pars]
                exact List.mem_append_left _ (List.mem_append_right _ hq)
              exact fun hc => hqfo q hqp p (Finset.mem_coe.mp hi)
                (xSolvedFo_subset_xSolved _ hc)
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h2
              rw [XItem.valVars] at hp
              obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
              have hqp : q ∈ d.pars := by
                rw [Decomp.pars]
                exact List.mem_append_left _ (List.mem_append_left _ hq)
              exact fun hc => hqfo q hqp p (Finset.mem_coe.mp hi)
                (xSolvedFo_subset_xSolved _ hc)
          · rw [List.mem_singleton] at h1
            subst h1
            exact absurd hp (by simp [XItem.valVars])
      · exact hold it (List.mem_append_right _ hit') p hp

end ValsRules

/-! ## Proposition 4.5(1) applies to a reachable system -/

/-- **`σ` stays a substitution along a derivation.** -/
theorem xValsOk_of_derivation' [Kinds S] [DecidableEq (Sigma α)] [Nonempty ι] {R : Rules S α}
    {Γs Γ : XSystem S α ι} (hbase : XValsOk Γs) (hder : XTransStar R Γs Γ) :
    XValsOk Γ := by
  induction hder with
  | refl => exact hbase
  | tail _ hstep ih => exact xValsOk_of_step ih hstep

/-- The same, read from an initial system: its only values are the frame's and the constraints'
variables, and it records nothing. -/
theorem xValsOk_of_derivation [Kinds S] [DecidableEq (Sigma α)] [Nonempty ι] {R : Rules S α}
    {Γ₀ : CSystem S α ι} {Γ : XSystem S α ι} (hder : XTransStar R (ofCSystem Γ₀) Γ) :
    XValsOk Γ := by
  refine xValsOk_of_derivation' (fun it hit p hp hc => ?_) hder
  obtain ⟨jt, hjt, heq⟩ := List.mem_map.mp hc
  obtain ⟨kt, -, hmem⟩ := List.mem_flatMap.mp hjt
  cases kt <;> (simp only [ofItem, List.mem_cons, List.not_mem_nil, or_false] at hmem) <;>
    rcases hmem with rfl | rfl <;> exact absurd heq (by simp [XItem.solvedFo])

/-- **The records of `σ` are a substitution, all along a derivation** — `XSigmaOk`, which is what
Proposition 4.5(1) asks of a system besides being resolved. -/
theorem xSigmaOk_of_derivation' [Kinds S] [DecidableEq (Sigma α)] [Nonempty ι] {R : Rules S α}
    {Γs : XSystem S α ι} (hwfs : XSysWF Γs) (hnps : XNpsOk Γs) (hvals : XValsOk Γs)
    {Γ : XSystem S α ι} (hder : XTransStar R Γs Γ) : XSigmaOk Γ :=
  xSigmaOk_of_vals (xSysWF_of_derivation' hwfs hnps hder) (xValsOk_of_derivation' hvals hder)

/-- The same, read from an initial system. -/
theorem xSigmaOk_of_derivation [Kinds S] [DecidableEq (Sigma α)] [Nonempty ι] {R : Rules S α}
    {Γ₀ : CSystem S α ι} (hwf₀ : SysWF Γ₀) {Γ : XSystem S α ι}
    (hder : XTransStar R (ofCSystem Γ₀) Γ) : XSigmaOk Γ :=
  xSigmaOk_of_vals (xSysWF_of_derivation hwf₀ hder) (xValsOk_of_derivation hder)

/-- **The procedure's answer is correct.** A derivation that reaches a resolved system says the
system it reached is satisfiable — Proposition 4.5(1), which now applies because the two invariants
it needs, well-formedness and `σ` being a substitution, hold of every reachable system. -/
theorem xSatisfiable_of_resolved_derivation [Kinds S] [DecidableEq (Sigma α)] [Nonempty ι]
    [∀ τ : S.Srt, Infinite (α τ)] {E R : Rules S α} {Y : Set (Sigma α)} {Γ₀ : CSystem S α ι}
    (hRfree : ∀ p ∈ R, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem E f) (hwf₀ : SysWF Γ₀)
    {Γ : XSystem S α ι} (hder : XTransStar R (ofCSystem Γ₀) Γ) (hres : XResolved E R Γ)
    (hc : FreshConsts E Γ) : XSatisfiable E R Y Γ :=
  xSatisfiable_of_resolved hRfree (xSysWF_of_derivation hwf₀ hder)
    (xSigmaOk_of_derivation hwf₀ hder) hres hc

/-! ## Where a solution's recipes are legal

Proposition 4.12 asks a solution's recipes to be legal *at their position in the initial system*: a
`Recipe Γ'` for every constraint `Γ₀ = Γ' ++ X ▷? x :: Δ`. What a derivation hands over is the
recipes of the system it reached, legal at their position *there* — and for the record of `σ` that
may by then have replaced the constraint. The two agree because no rule ever publishes a parameter
in front of a constraint that did not already precede it: a rule replaces a constraint by its record
at the very same place, inserts blocks that publish nothing, and appends. `XKeepsSo` is that
bookkeeping, and it is the last piece the correctness chain needs.
-/

section Legal

/-- The second-order variable whose recipe an item fixes: the `X` of a constraint, or of the record
of `σ` that resolved it. A rule turns the one into the other, so this is what it keeps. -/
def XItem.soVar : XItem S α ι → Option (Sigma α)
  | .ded (τ := τ) X _ => some ⟨τ, X⟩
  | .solSo (τ := τ) X _ => some ⟨τ, X⟩
  | _ => none

theorem XItem.soVar_of_dedVar {it : XItem S α ι} {p : Sigma α} (h : it.dedVar = some p) :
    it.soVar = some p := by cases it <;> simp_all [XItem.dedVar, XItem.soVar]

theorem XItem.soVar_substFo (μ : Subst S α α) (it : XItem S α ι) :
    (XItem.substFo μ it).soVar = it.soVar := by cases it <;> rfl

theorem XItem.soVar_substSo (ρ : Subst S α α) (it : XItem S α ι) :
    (XItem.substSo ρ it).soVar = it.soVar := by cases it <;> rfl

theorem XItem.soVar_narrows {ρ : ElemRepl S α} {it jt : XItem S α ι}
    (h : XItem.Narrows ρ it jt) : jt.soVar = it.soVar := by cases h <;> rfl

/-- Two items publishing the same parameter publish the same parameters. -/
theorem xPars_one_congr {it jt : XItem S α ι} (h : XItem.par jt = XItem.par it) :
    xPars [jt] = xPars [it] := by
  ext q
  simp only [xPars, List.map_cons, List.map_nil, h]

/-- **Where a variable's recipe is fixed.** `XSoAt V p Γ` says that `Γ` has the item that fixes
`p`'s recipe — its constraint, or the record of `σ` that resolved it — at a position where every
parameter published so far lies in `V`. It is read recursively rather than through a splitting,
because the rules rebuild the list and every combinator below is then one induction. -/
def XSoAt (V : Set (Sigma α)) (p : Sigma α) : XSystem S α ι → Prop
  | [] => False
  | it :: rest => XItem.soVar it = some p ∨ (xPars [it] ⊆ V ∧ XSoAt V p rest)

variable {V : Set (Sigma α)} {p : Sigma α}

theorem xSoAt_nil : ¬ XSoAt V p ([] : XSystem S α ι) := id

theorem xSoAt_cons {it : XItem S α ι} {Δ : XSystem S α ι} :
    XSoAt V p (it :: Δ) ↔ XItem.soVar it = some p ∨ (xPars [it] ⊆ V ∧ XSoAt V p Δ) := Iff.rfl

theorem xSoAt_append {Δ Θ : XSystem S α ι} :
    XSoAt V p (Δ ++ Θ) ↔ XSoAt V p Δ ∨ (xPars Δ ⊆ V ∧ XSoAt V p Θ) := by
  induction Δ with
  | nil =>
    refine ⟨fun h => Or.inr ⟨by rw [xPars_nil]; exact Set.empty_subset V, h⟩, ?_⟩
    rintro (h | ⟨-, h⟩)
    · exact absurd h xSoAt_nil
    · exact h
  | cons it rest ih =>
    rw [List.cons_append, xSoAt_cons, xSoAt_cons, ih, xPars_cons it rest]
    constructor
    · rintro (h | ⟨hp, h | ⟨hp', h⟩⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨hp, h⟩)
      · exact Or.inr ⟨Set.union_subset hp hp', h⟩
    · rintro ((h | ⟨hp, h⟩) | ⟨hp, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hp, Or.inl h⟩
      · exact Or.inr ⟨(Set.union_subset_iff.mp hp).1,
          Or.inr ⟨(Set.union_subset_iff.mp hp).2, h⟩⟩

/-- The splitting form: the item that fixes `p`'s recipe, in a prefix publishing only into `V`. -/
theorem xSoAt_of_dec {Γ₁ : XSystem S α ι} {it : XItem S α ι} {Γ₂ : XSystem S α ι}
    (hso : XItem.soVar it = some p) (hp : xPars Γ₁ ⊆ V) : XSoAt V p (Γ₁ ++ it :: Γ₂) :=
  xSoAt_append.mpr (Or.inr ⟨hp, xSoAt_cons.mpr (Or.inl hso)⟩)

/-- And back. -/
theorem xSoAt_dec : ∀ {Γ : XSystem S α ι}, XSoAt V p Γ →
    ∃ (Γ₁ : XSystem S α ι) (it : XItem S α ι) (Γ₂ : XSystem S α ι),
      Γ = Γ₁ ++ it :: Γ₂ ∧ XItem.soVar it = some p ∧ xPars Γ₁ ⊆ V
  | [], h => absurd h xSoAt_nil
  | it :: rest, h => by
    rcases xSoAt_cons.mp h with h1 | ⟨hp, h2⟩
    · exact ⟨[], it, rest, rfl, h1, by rw [xPars_nil]; exact Set.empty_subset V⟩
    · obtain ⟨Γ₁, jt, Γ₂, hdec, hso, hp'⟩ := xSoAt_dec h2
      exact ⟨it :: Γ₁, jt, Γ₂, by rw [hdec]; rfl, hso, by
        rw [xPars_cons it Γ₁]; exact Set.union_subset hp hp'⟩

/-- **What every rule preserves**: each recipe the system fixes is still fixed, at a position that
publishes no more parameters than before. -/
def XKeepsSo (Γ Γ' : XSystem S α ι) : Prop :=
  ∀ (V : Set (Sigma α)) (p : Sigma α), XSoAt V p Γ → XSoAt V p Γ'

theorem xKeepsSo_rfl (Γ : XSystem S α ι) : XKeepsSo Γ Γ := fun _ _ h => h

theorem XKeepsSo.trans {Γ Γ' Γ'' : XSystem S α ι} (h : XKeepsSo Γ Γ') (h' : XKeepsSo Γ' Γ'') :
    XKeepsSo Γ Γ'' := fun V q hq => h' V q (h V q hq)

/-- A block appended at the end changes no position. -/
theorem xKeepsSo_tail (Γ Θ : XSystem S α ι) : XKeepsSo Γ (Γ ++ Θ) :=
  fun _ _ h => xSoAt_append.mpr (Or.inl h)

/-- A segment replaced by one that fixes the same recipes and publishes no more. -/
theorem XKeepsSo.middle {C C' : XSystem S α ι} (h : XKeepsSo C C') (hp : xPars C' ⊆ xPars C)
    (Δ₁ Δ₂ : XSystem S α ι) : XKeepsSo (Δ₁ ++ C ++ Δ₂) (Δ₁ ++ C' ++ Δ₂) := by
  intro V q hq
  rcases xSoAt_append.mp hq with h1 | ⟨hpars, h2⟩
  · rcases xSoAt_append.mp h1 with h1' | ⟨hpars', h2'⟩
    · exact xSoAt_append.mpr (Or.inl (xSoAt_append.mpr (Or.inl h1')))
    · exact xSoAt_append.mpr (Or.inl (xSoAt_append.mpr (Or.inr ⟨hpars', h V q h2'⟩)))
  · rw [xPars_append] at hpars
    refine xSoAt_append.mpr (Or.inr ⟨?_, h2⟩)
    rw [xPars_append]
    exact Set.union_subset (Set.union_subset_iff.mp hpars).1
      (hp.trans (Set.union_subset_iff.mp hpars).2)

/-- One item replaced by one that fixes the same recipe. -/
theorem xKeepsSo_one {it jt : XItem S α ι} (h : XItem.soVar jt = XItem.soVar it) :
    XKeepsSo [it] [jt] := by
  intro V q hq
  rcases xSoAt_cons.mp hq with h1 | ⟨-, h2⟩
  · exact xSoAt_cons.mpr (Or.inl (by rw [h, h1]))
  · exact absurd h2 xSoAt_nil

/-- A segment that fixes no recipe may be replaced by anything. -/
theorem xKeepsSo_of_soVar_none {C C' : XSystem S α ι} (h : ∀ it ∈ C, XItem.soVar it = none) :
    XKeepsSo C C' := by
  intro V q hq
  obtain ⟨Γ₁, it, Γ₂, hdec, hit, -⟩ := xSoAt_dec hq
  rw [h it (by rw [hdec]; exact List.mem_append_right _ (List.mem_cons_self ..))] at hit
  exact absurd hit (by simp)

/-- A pointwise change of the items, each keeping its recipe and its parameter. -/
theorem xKeepsSo_forall₂ {P : XItem S α ι → XItem S α ι → Prop}
    (hso : ∀ it jt : XItem S α ι, P it jt → XItem.soVar jt = XItem.soVar it)
    (hpar : ∀ it jt : XItem S α ι, P it jt → XItem.par jt = XItem.par it) :
    ∀ {Γ Γ' : XSystem S α ι}, List.Forall₂ P Γ Γ' → XKeepsSo Γ Γ'
  | _, _, .nil => xKeepsSo_rfl _
  | _, _, .cons hhd htl => by
    intro V q hq
    rcases xSoAt_cons.mp hq with h1 | ⟨h2, h3⟩
    · exact xSoAt_cons.mpr (Or.inl (by rw [hso _ _ hhd, h1]))
    · exact xSoAt_cons.mpr (Or.inr ⟨by rwa [xPars_one_congr (hpar _ _ hhd)],
        xKeepsSo_forall₂ hso hpar htl V q h3⟩)

/-- The same, for a map. -/
theorem xKeepsSo_map {g : XItem S α ι → XItem S α ι}
    (hso : ∀ it : XItem S α ι, XItem.soVar (g it) = XItem.soVar it)
    (hpar : ∀ it : XItem S α ι, XItem.par (g it) = XItem.par it) :
    ∀ Γ : XSystem S α ι, XKeepsSo Γ (Γ.map g)
  | [] => fun _ _ h => absurd h xSoAt_nil
  | it :: rest => by
    intro V q hq
    rcases xSoAt_cons.mp hq with h1 | ⟨h2, h3⟩
    · exact xSoAt_cons.mpr (Or.inl (by rw [hso it, h1]))
    · exact xSoAt_cons.mpr (Or.inr ⟨by rwa [xPars_one_congr (hpar it)],
        xKeepsSo_map hso hpar rest V q h3⟩)

/-- Items that publish nothing publish no more than any others. -/
theorem xPars_subset_of_par_none {C C' : XSystem S α ι} (h : ∀ it ∈ C', XItem.par it = none) :
    xPars C' ⊆ xPars C := by
  rw [xPars_eq_empty h]
  exact Set.empty_subset _

/-- A block inserted in the middle, publishing nothing, keeps every position. -/
theorem xKeepsSo_insert {Δ : XSystem S α ι} (h : ∀ it ∈ Δ, XItem.par it = none)
    (Δ₁ Δ₂ : XSystem S α ι) : XKeepsSo (Δ₁ ++ Δ₂) (Δ₁ ++ Δ ++ Δ₂) := by
  have h2 := XKeepsSo.middle (C := ([] : XSystem S α ι)) (C' := Δ)
    (xKeepsSo_of_soVar_none (by simp)) (xPars_subset_of_par_none h) Δ₁ Δ₂
  simpa using h2

theorem xKeepsSo_substFo (μ : Subst S α α) (Γ : XSystem S α ι) : XKeepsSo Γ (xSubstFo μ Γ) :=
  xKeepsSo_map (XItem.soVar_substFo μ) (XItem.par_substFo μ) Γ

theorem xKeepsSo_substSo (ρ : Subst S α α) (Γ : XSystem S α ι) : XKeepsSo Γ (xSubstSo ρ Γ) :=
  xKeepsSo_map (XItem.soVar_substSo ρ) (XItem.par_substSo ρ) Γ

section Step

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **No rule moves a recipe to a position that publishes more.** Each rule replaces the constraint
it resolves by the record of `σ` at the same place — `Imitate` after the constraints it inserts,
which publish nothing — narrows or substitutes the items one by one, and appends. -/
theorem xKeepsSo_of_step {R : Rules S α} {Γ Γ' : XSystem S α ι} (h : XTrans R Γ Γ') :
    XKeepsSo Γ Γ' := by
  cases h with
  | pre hpre =>
    cases hpre with
    | @coalesce Γ₁ Γ₂ Γ₃ τ X₁ X₂ t hne =>
      have h2 := (XKeepsSo.middle (C := [XItem.ded X₂ t])
        (C' := [XItem.solSo X₂ (Term.var X₁)]) (xKeepsSo_one rfl) (by simp)
        (Γ₁ ++ XItem.ded X₁ t :: Γ₂) Γ₃).trans
        (xKeepsSo_substSo (oneSubst X₂ (Term.var X₁)) _)
      simpa using h2
    | @imitate Γ₁ Γ₂ τ X f hf hpub Xs ts hXs hXsnd =>
      have hmid : XKeepsSo [XItem.ded X (fun j => Term.app f hf fun i => ts i j)]
          ((List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
            [XItem.solSo X (Term.app f hf fun i => Term.var (Xs i))]) := by
        intro V q hq
        rcases xSoAt_cons.mp hq with h1 | ⟨-, h2⟩
        · exact xSoAt_append.mpr (Or.inr ⟨by simp, xSoAt_cons.mpr (Or.inl h1)⟩)
        · exact absurd h2 xSoAt_nil
      have h2 := (XKeepsSo.middle hmid (by simp) Γ₁ Γ₂).trans
        (xKeepsSo_substSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i))) _)
      simpa using h2
    | @project Γ₁ Γ₂ τ X t M f hf ts μ xs hrule hleg hX hcovt hunif hμ hsupp hxs hnd hfresh =>
      have h2 := (((XKeepsSo.middle
        (C := [XItem.ded X (fun j => Term.app f hf fun i => ts i j)])
        (C' := [XItem.solSo X M]) (xKeepsSo_one rfl) (by simp) Γ₁ Γ₂).trans
        (xKeepsSo_substSo (oneSubst X M) _)).trans (xKeepsSo_substFo μ _)).trans
        (xKeepsSo_tail _ (xRecordsFo xs μ))
      simpa using h2
  | main hmain =>
    cases hmain with
    | @narrowing Γ Γ' ρ l μ xs hR hl hrvars hunif hnar hμ hsupp hxs hnorm hnd hfresh =>
      exact (((xKeepsSo_forall₂ (fun _ _ h => XItem.soVar_narrows h)
        (fun _ _ h => XItem.par_narrows h) hnar).trans
        (xKeepsSo_tail Γ' (xNorms ρ))).trans (xKeepsSo_substFo μ _)).trans
        (xKeepsSo_tail _ (xRecordsFo xs μ))
    | @constrain Γ₁ Γ₂ τ u v μ xs hunif hμ hsupp hxs hnd hfresh =>
      have hmid : XKeepsSo [XItem.eq u v] ([] : XSystem S α ι) :=
        xKeepsSo_of_soVar_none (by
          intro it hit
          rw [List.mem_singleton] at hit
          subst hit
          rfl)
      have h2 := (((XKeepsSo.middle hmid (by simp) Γ₁ Γ₂).trans
        (xKeepsSo_tail _ [XItem.norm u])).trans (xKeepsSo_substFo μ _)).trans
        (xKeepsSo_tail _ (xRecordsFo xs μ))
      simpa using h2
    | @relate Γ τ X₀ M₀ t₀ hrule hX₀ =>
      exact xKeepsSo_tail _ _
    | @discard Γ₁ Γ₂ τ M N t hded hN =>
      have hmid : XKeepsSo [XItem.know M t] [XItem.eqn [] N M] :=
        xKeepsSo_of_soVar_none (by
          intro it hit
          rw [List.mem_singleton] at hit
          subst hit
          rfl)
      have h2 := XKeepsSo.middle hmid (xPars_subset_of_par_none (by
        intro it hit
        rw [List.mem_singleton] at hit
        subst hit
        rfl)) Γ₁ Γ₂
      simpa using h2
    | context₁ hR d hproper hr rcp rcp' zc Ys hrules hfresh hsame hzpub hzc hzfix hunif hμ
        hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh =>
      exact ((xKeepsSo_insert (par_block₁_eq_none d Ys rcp rcp') _ _).trans
        (xKeepsSo_substFo _ _)).trans (xKeepsSo_tail _ _)
    | context₂ hR d hproper ctx' hpub' hinst' hvars' rcp Ys hrules hfresh hunif hμ hsupp hxs
        hleg hcovls hYnew hYinj hxsnd hxsfresh =>
      exact ((xKeepsSo_insert (par_block₂_eq_none d Ys rcp ctx') _ _).trans
        (xKeepsSo_substFo _ _)).trans (xKeepsSo_tail _ _)

/-- **So a derivation never does.** -/
theorem xKeepsSo_of_derivation {R : Rules S α} {Γ Γ' : XSystem S α ι}
    (hder : XTransStar R Γ Γ') : XKeepsSo Γ Γ' := by
  induction hder with
  | refl => exact xKeepsSo_rfl _
  | tail _ hstep ih => exact ih.trans (xKeepsSo_of_step hstep)

end Step

/-! ### The recipes of a satisfying pair -/

section Recipes

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {weak : Bool} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The recipe a pair gives a variable is legal at the variable's own position**: a constraint
says so outright, and a record of `σ` says its recipe is legal there, whose own variables are
constraints that come before. -/
theorem xRecipe_of_soVar (hwf : XSysWF Γ) (hrc : RcOk rc Γ) (hsat : XSatBy E R weak rc lv Γ)
    {Γ₁ Γ₂ : XSystem S α ι} {it : XItem S α ι} {p : Sigma α} (hdec : Γ = Γ₁ ++ it :: Γ₂)
    (hso : XItem.soVar it = some p) : XRecipe Γ₁ (rc p.1 p.2) := by
  subst hdec
  have hrun : XRunsFrom E R weak rc lv (Γ₁ ++ it :: Γ₂) [] Γ₁ :=
    ((XRunsFrom_append (Γ₁ ++ it :: Γ₂) [] Γ₁ (it :: Γ₂)).mp hsat).1
  have hrc₁ : RcOk rc Γ₁ := RcOk.mono (by rw [xPars_append]; exact Set.subset_union_left) hrc
  have hok := hsat.ok_of_eq (Θ := Γ₁) (it := it) (Θ' := Γ₂) rfl
  cases it with
  | ded X t =>
    rw [XItem.soVar, Option.some.injEq] at hso
    subst hso
    exact hok.1
  | solSo X M =>
    rw [XItem.soVar, Option.some.injEq] at hso
    subst hso
    have hM : XRecipeOpen Γ₁ M := (hwf.at_pos (Γ₁ := Γ₁) (it := XItem.solSo X M) rfl).2.2
    have heq : rc _ X = M.subst rc := hok
    rw [heq]
    exact xRecipe_subst hrc₁ hrun hM
  | _ => exact absurd hso (by simp [XItem.soVar])

/-- Read at a position the system publishes only `V` before. -/
theorem recipeIn_of_xSoAt (hwf : XSysWF Γ) (hrc : RcOk rc Γ) (hsat : XSatBy E R weak rc lv Γ)
    {V : Set (Sigma α)} {p : Sigma α} (h : XSoAt V p Γ) : RecipeIn V (rc p.1 p.2) := by
  obtain ⟨Γ₁, it, Γ₂, hdec, hso, hp⟩ := xSoAt_dec h
  exact RecipeIn.mono hp (xRecipe_of_soVar hwf hrc hsat hdec hso)

end Recipes

end Legal

/-! ## The solution of the initial system

The two halves of the chain meet here. `xSatBy_canonFrom` gives the resolved system its canonical
pair; `sol_of_derivation'` turns that pair into a solution of the initial system, provided its
recipes are legal at their initial positions — which is `XKeepsSo` — and provided the equations the
derivation added are fresh for the initial frame — which is `frameFresh_of_wf`, applied to the
canonical values, closed because every variable receives a constant.
-/

section Back

variable [DecidableEq (Sigma α)]

/-- Instantiating under a closed assignment gives a closed value. -/
theorem varFinset_isubst {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (hlv : ∀ (τ : S.Srt) (x : α τ) (i : ι), ((lv τ x) i).varFinset = ∅) {τ : S.Srt}
    (t : Val S α ι τ) (i : ι) : ((Val.isubst lv t) i).varFinset = ∅ := by
  rw [Val.isubst, Term.varFinset_subst]
  refine Finset.eq_empty_iff_forall_notMem.mpr fun q hq => ?_
  obtain ⟨r, -, hr⟩ := Finset.mem_biUnion.mp hq
  rw [hlv r.1 r.2 i] at hr
  exact absurd hr (by simp)

/-- **The canonical assignment's values are closed.** A variable gets its own constant, or the value
a record of `σ` gives it read under the assignment built so far, which brings in no variable. -/
theorem varFinset_canonFrom : ∀ (Δ : XSystem S α ι) {rc : Subst S α α}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ},
      (∀ (τ : S.Srt) (x : α τ) (i : ι), ((lv τ x) i).varFinset = ∅) →
        ∀ (τ : S.Srt) (x : α τ) (i : ι), (((canonFrom rc lv Δ).2 τ x) i).varFinset = ∅
  | [], _, _, hlv => hlv
  | it :: rest, rc, lv, hlv => by
    have hstep : canonFrom rc lv (it :: rest)
        = canonFrom (canonStep (rc, lv) it).1 (canonStep (rc, lv) it).2 rest := by
      simp [canonFrom, List.foldl_cons]
    rw [hstep]
    refine varFinset_canonFrom rest ?_
    cases it with
    | solFo y t =>
      intro τ x i
      rw [canonStep_solFo_snd]
      by_cases hxy : (⟨τ, x⟩ : Sigma α) = ⟨_, y⟩
      · rw [Sigma.mk.injEq] at hxy
        obtain ⟨rfl, hxy'⟩ := hxy
        rw [eq_of_heq hxy', updSubst_self]
        exact varFinset_isubst hlv t i
      · rw [updSubst_of_ne _ _ _ _ hxy]
        exact hlv τ x i
    | _ => exact hlv

variable [Kinds S]

/-- The values the canonical pair of a resolved system assigns are closed. -/
theorem varFinset_canonFrom_freshConsts {E : Rules S α} {Γ : XSystem S α ι}
    (hc : FreshConsts E Γ) (Δ : XSystem S α ι) (τ : S.Srt) (x : α τ) (i : ι) :
    (((canonFrom hc.rc₀ hc.lv₀ Δ).2 τ x) i).varFinset = ∅ :=
  varFinset_canonFrom Δ (fun _ _ _ => varFinset_constTerm _ _) τ x i

/-- **The procedure's answer is correct.** A derivation from an intruder constraint system that
reaches a resolved system says that system had a solution: §4.1.1 gives the reached system its
canonical pair — Proposition 4.5(1), which applies because well-formedness and `σ` being a
substitution hold all along a derivation — and Proposition 4.12 carries that pair back to the
initial system. Its recipes are legal where the initial system asks them to be because no rule
publishes a parameter in front of a constraint that did not already precede it (`XKeepsSo`), and the
equations the derivation collected are fresh for the initial frame because the canonical values are
closed (`frameFresh_of_wf`). -/
theorem sol_of_resolved_derivation [Nonempty ι] [∀ τ : S.Srt, Infinite (α τ)] {E R : Rules S α}
    {Γ₀ : CSystem S α ι} {Γ : XSystem S α ι} (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs)
    (hRfree : ∀ p ∈ R, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem E f) (hwf₀ : SysWF Γ₀)
    (hder : XTransStar R (ofCSystem Γ₀) Γ) (hres : XResolved E R Γ) (hc : FreshConsts E Γ) :
    ∃ θ, Sol E Γ₀ θ := by
  classical
  have hwf := xSysWF_of_derivation hwf₀ hder
  obtain ⟨hrc, hsat⟩ := xSatBy_canonFrom hRfree hwf (xSigmaOk_of_derivation hwf₀ hder) hres hc
  refine ⟨(canonFrom hc.rc₀ hc.lv₀ Γ).1,
    sol_of_derivation' hRE hwf₀ hder ?_ ?_ (xPars_of_derivation hder)
      (RcOk.mono (xPars_of_derivation hder) hrc) hrc hsat.weaken fun p _ => XEqv.refl _⟩
  · intro Γ' Δ υ x hΓ₀
    have hdec : ofCSystem Γ₀
        = ofCSystem Γ' ++ XItem.ded x (fun _ => Term.var x) :: ofCSystem Δ := by
      rw [hΓ₀]
      simp [ofCSystem, ofItem]
    have hat : XSoAt (csPars Γ') (⟨υ, x⟩ : Sigma α) (ofCSystem Γ₀) := by
      rw [hdec]
      exact xSoAt_of_dec rfl (by rw [xPars_ofCSystem])
    have h1 : RecipeIn (csPars Γ') ((canonFrom hc.rc₀ hc.lv₀ Γ).1 υ x) :=
      recipeIn_of_xSoAt hwf hrc hsat (xKeepsSo_of_derivation hder _ _ hat)
    exact ⟨h1.1, h1.2⟩
  · intro Zs hZs
    exact frameFresh_of_wf hwf (xPars_of_derivation hder)
      (varFinset_canonFrom_freshConsts hc Γ) hZs

end Back

end Procedure
