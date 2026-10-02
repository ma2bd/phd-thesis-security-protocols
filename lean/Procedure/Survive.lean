import Procedure.MarkInv
import Procedure.Reduce

/-!
# §4.4's other conclusion: the assignment survives a step

Each of §4.4's ten lemmas concludes, besides the measure comparison, that `θ, λ' ⊨ Σ'` — the
assignment the step produces satisfies the system it produces. `Procedure/Main.lean` has the tools
for the part where the assignment does not move (`XSatBy.insert_one`, `XSatBy.of_replace`,
`XSatBy.erase_middle`), which is how §4.2 read the rules in the *other* direction.

What those tools do not cover is a rule that opens a **fresh second-order variable** — `Relate`,
`Imitate`, the `Context` rules — because the assignment of recipes then changes. This file says that
satisfaction does not notice: it reads the recipes only at the variables the system mentions, so
extending `λ` at a variable fresh for `var(Σ)` leaves every item's condition as it was.
-/

namespace Procedure

open Preliminaires Specification

section Survive

variable {S : Signature} {α : S.Srt → Type} {ι : Type} {E R : Rules S α} {weak : Bool}
  {rc rc' ρ μ : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-! ## Substituting the recipes

The rules that resolve a second-order variable apply their record to the whole system. If the
assignment *absorbs* the record — the thesis' `σ'λ' = λ'` — then every recipe's instance is what it
was, so satisfaction survives; that is `XSatBy_substSo` of `Procedure/Extended.lean`, an
equivalence, and §4.2 read it in the other direction. All that is missing here is the bridge
between the two ways the condition is written: `SoClosed`, as that file states it, and
`compSo ρ rc = rc`, as §4.4's toolkit carries it. -/
theorem soClosed_of_compSo (hrc : compSo ρ rc = rc) : SoClosed ρ rc :=
  fun τ y => congrFun (congrFun hrc τ) y

/-- **Items that offer no fact change none.** -/
theorem xFacts_insert_of_fact_none {Δ : XSystem S α ι}
    (hΔ : ∀ it ∈ Δ, XItem.fact rc lv it = none) (Γ₁ Γ₂ : XSystem S α ι) :
    xFacts rc lv (Γ₁ ++ Δ ++ Γ₂) = xFacts rc lv (Γ₁ ++ Γ₂) := by
  rw [xFacts_append, xFacts_append, xFacts_append, xFacts_eq_empty rc lv hΔ, Set.union_empty]

/-- **And so does one such item.** -/
theorem xFacts_cons_of_fact_none {it : XItem S α ι} (hit : XItem.fact rc lv it = none)
    (Γ₁ Γ₂ : XSystem S α ι) : xFacts rc lv (Γ₁ ++ it :: Γ₂) = xFacts rc lv (Γ₁ ++ Γ₂) := by
  have h := xFacts_insert_of_fact_none (Δ := [it]) (by simpa using hit) Γ₁ Γ₂
  simpa using h

variable [DecidableEq (Sigma α)]


/-- **The facts a system offers read the recipes only where its own recipes do.** -/
theorem xFacts_congr_rc {Γ : XSystem S α ι}
    (h : ∀ it ∈ Γ, ∀ p ∈ XItem.recipeVars it, rc' p.1 p.2 = rc p.1 p.2) :
    xFacts rc' lv Γ = xFacts rc lv Γ := by
  have hitem : ∀ it ∈ Γ, XItem.fact rc' lv it = XItem.fact rc lv it := by
    intro it hit
    cases it with
    | know M t =>
      have hM : M.subst rc' = M.subst rc :=
        Term.subst_congr fun p hp => h _ hit p (Finset.mem_coe.mpr hp)
      rw [XItem.fact, XItem.fact, hM]
    | _ => rfl
  ext F
  constructor
  · intro hF
    obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hF
    exact List.mem_map.mpr ⟨it, hit, (hitem it hit) ▸ hfact⟩
  · intro hF
    obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hF
    exact List.mem_map.mpr ⟨it, hit, (hitem it hit).symm ▸ hfact⟩

/-- The variables an item's *environment rule* mentions are among the ones its values do. -/
theorem ruleVars_subset_valVars (it : XItem S α ι) : XItem.ruleVars it ⊆ XItem.valVars it := by
  cases it <;> simp [XItem.ruleVars, XItem.valVars]

/-- **And the values only where its *environment rules'* values do.** The facts are the rules, so
a variable only a constraint or an equation mentions may move without the facts noticing — which is
what `Normalize-free-variables` does. -/
theorem xFacts_congr_lv_of_ruleVars {Γ : XSystem S α ι} {lv' : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (h : ∀ it ∈ Γ, ∀ p ∈ XItem.ruleVars it, lv' p.1 p.2 = lv p.1 p.2) :
    xFacts rc lv' Γ = xFacts rc lv Γ := by
  have hitem : ∀ it ∈ Γ, XItem.fact rc lv' it = XItem.fact rc lv it := by
    intro it hit
    have hval : ∀ {υ : S.Srt} (t : Val S α ι υ), (∀ p ∈ Val.vars t, lv' p.1 p.2 = lv p.1 p.2) →
        Val.isubst lv' t = Val.isubst lv t := by
      intro υ t ht
      funext i
      exact subst_congr_of_vars fun ν y hy =>
        congrFun (ht ⟨ν, y⟩ (Set.mem_iUnion.mpr ⟨i, by simpa using hy⟩)) i
    cases it with
    | pub w t => rw [XItem.fact, XItem.fact, hval t (h _ hit)]
    | know M t => rw [XItem.fact, XItem.fact, hval t (h _ hit)]
    | _ => rfl
  ext F
  constructor
  · intro hF
    obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hF
    exact List.mem_map.mpr ⟨it, hit, (hitem it hit) ▸ hfact⟩
  · intro hF
    obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hF
    exact List.mem_map.mpr ⟨it, hit, (hitem it hit).symm ▸ hfact⟩

/-- **And so, the values only where its own values do.** -/
theorem xFacts_congr_lv {Γ : XSystem S α ι} {lv' : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (h : ∀ it ∈ Γ, ∀ p ∈ XItem.valVars it, lv' p.1 p.2 = lv p.1 p.2) :
    xFacts rc lv' Γ = xFacts rc lv Γ :=
  xFacts_congr_lv_of_ruleVars fun it hit p hp => h it hit p (ruleVars_subset_valVars it hp)

variable [Kinds S]

/-- **And so does an item's condition.** -/
theorem XItemOk.congr_rc {Γ pre : XSystem S α ι} (h : ∀ p ∈ xVars Γ, rc' p.1 p.2 = rc p.1 p.2)
    {it : XItem S α ι} (hit : it ∈ Γ) (hok : XItemOk E R weak rc lv Γ pre it) :
    XItemOk E R weak rc' lv Γ pre it := by
  have hfacts : xFacts rc' lv Γ = xFacts rc lv Γ :=
    xFacts_congr_rc fun jt hjt p hp => h p (mem_xVars_of_mem_recipeVars hjt hp)
  cases it with
  | ded X t =>
    have hX : rc' _ X = rc _ X := h _ (mem_xVars_of_dedVar hit rfl)
    simp only [XItemOk] at hok ⊢
    rw [hX, hfacts]
    exact hok
  | solSo X M =>
    have hX : rc' _ X = rc _ X := h _
      (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (List.mem_map.mpr ⟨_, hit, rfl⟩)))
    have hM : M.subst rc' = M.subst rc :=
      Term.subst_congr fun p hp =>
        h p (mem_xVars_of_mem_recipeVars hit (Finset.mem_coe.mpr hp))
    simp only [XItemOk] at hok ⊢
    rw [hX, hM]
    exact hok
  | pub w t => exact trivial
  | know M t => exact trivial
  | eqn Zs M N => exact trivial
  | eq u v => exact hok
  | neq u v => exact hok
  | norm t => exact hok
  | solFo x t => exact hok

/-- **And it reads them only where the system actually puts a recipe.** This is the sharp reading
of the lemma above, and the three places `XItemOk` names `rc` at: a constraint's own variable, a
record's own variable, and the recipes the items carry. Nothing else is read — a parameter's rule is
the parameter itself, not its image — so an assignment may be *trimmed* to the identity everywhere
else without disturbing the solution, which is the thesis' convention that `dom(λ)` is the
second-order variables the system has introduced (finding 80). -/
theorem XItemOk.congr_rc_of_dom {Γ pre : XSystem S α ι}
    (hded : ∀ p ∈ xDed Γ, rc' p.1 p.2 = rc p.1 p.2)
    (hsol : ∀ p ∈ xSolvedSo Γ, rc' p.1 p.2 = rc p.1 p.2)
    (hrec : ∀ jt ∈ Γ, ∀ p ∈ XItem.recipeVars jt, rc' p.1 p.2 = rc p.1 p.2)
    {it : XItem S α ι} (hit : it ∈ Γ) (hok : XItemOk E R weak rc lv Γ pre it) :
    XItemOk E R weak rc' lv Γ pre it := by
  have hfacts : xFacts rc' lv Γ = xFacts rc lv Γ := xFacts_congr_rc hrec
  cases it with
  | ded X t =>
    have hX : rc' _ X = rc _ X := hded _ (List.mem_map.mpr ⟨_, hit, rfl⟩)
    simp only [XItemOk] at hok ⊢
    rw [hX, hfacts]
    exact hok
  | solSo X M =>
    have hX : rc' _ X = rc _ X := hsol _ (List.mem_map.mpr ⟨_, hit, rfl⟩)
    have hM : M.subst rc' = M.subst rc :=
      Term.subst_congr fun p hp => hrec _ hit p (Finset.mem_coe.mpr hp)
    simp only [XItemOk] at hok ⊢
    rw [hX, hM]
    exact hok
  | pub w t => exact trivial
  | know M t => exact trivial
  | eqn Zs M N => exact trivial
  | eq u v => exact hok
  | neq u v => exact hok
  | norm t => exact hok
  | solFo x t => exact hok

/-- **And so does the solution.** -/
theorem XSatBy.congr_rc_of_dom {Γ : XSystem S α ι}
    (hded : ∀ p ∈ xDed Γ, rc' p.1 p.2 = rc p.1 p.2)
    (hsol : ∀ p ∈ xSolvedSo Γ, rc' p.1 p.2 = rc p.1 p.2)
    (hrec : ∀ jt ∈ Γ, ∀ p ∈ XItem.recipeVars jt, rc' p.1 p.2 = rc p.1 p.2)
    (hsat : XSatBy E R weak rc lv Γ) : XSatBy E R weak rc' lv Γ := by
  have key : ∀ (Δ pre : XSystem S α ι), (∀ it ∈ Δ, it ∈ Γ) →
      XRunsFrom E R weak rc lv Γ pre Δ → XRunsFrom E R weak rc' lv Γ pre Δ := by
    intro Δ
    induction Δ with
    | nil => intro _ _ _; exact trivial
    | cons it rest ih =>
      intro pre hmem hrun
      exact ⟨XItemOk.congr_rc_of_dom hded hsol hrec (hmem it (List.mem_cons_self ..)) hrun.1,
        ih _ (fun jt hjt => hmem jt (List.mem_cons_of_mem _ hjt)) hrun.2⟩
  exact key Γ [] (fun _ hit => hit) hsat

/-- **And an item's condition reads the values only at the variables the system mentions.** -/
theorem XItemOk.congr_lv {Γ pre : XSystem S α ι} {lv' : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (h : ∀ p ∈ xVars Γ, lv' p.1 p.2 = lv p.1 p.2) {it : XItem S α ι} (hit : it ∈ Γ)
    (hok : XItemOk E R weak rc lv Γ pre it) : XItemOk E R weak rc lv' Γ pre it := by
  have hfacts : xFacts rc lv' Γ = xFacts rc lv Γ :=
    xFacts_congr_lv fun jt hjt p hp => h p (mem_xVars_of_mem_xValVars (Set.mem_biUnion hjt hp))
  have hval : ∀ {υ : S.Srt} (t : Val S α ι υ), (∀ p ∈ Val.vars t, p ∈ xVars Γ) →
      Val.isubst lv' t = Val.isubst lv t := by
    intro υ t ht
    funext i
    exact subst_congr_of_vars fun ν y hy =>
      congrFun (h ⟨ν, y⟩ (ht ⟨ν, y⟩ (Set.mem_iUnion.mpr ⟨i, by simpa using hy⟩))) i
  have hmem : ∀ {υ : S.Srt} (t : Val S α ι υ), Val.vars t ⊆ XItem.valVars it →
      ∀ p ∈ Val.vars t, p ∈ xVars Γ :=
    fun t hsub p hp => mem_xVars_of_mem_xValVars (Set.mem_biUnion hit (hsub hp))
  cases it with
  | pub w t => exact trivial
  | know M t => exact trivial
  | eqn Zs M N => exact trivial
  | @ded υ X t =>
    simp only [XItemOk] at hok ⊢
    rw [hfacts, hval t (hmem t (by rw [XItem.valVars]))]
    exact hok
  | @eq υ u v =>
    simp only [XItemOk] at hok ⊢
    rw [hval u (hmem u (by rw [XItem.valVars]; exact Set.subset_union_left)),
      hval v (hmem v (by rw [XItem.valVars]; exact Set.subset_union_right))]
    exact hok
  | @neq υ u v =>
    simp only [XItemOk] at hok ⊢
    rw [hval u (hmem u (by rw [XItem.valVars]; exact Set.subset_union_left)),
      hval v (hmem v (by rw [XItem.valVars]; exact Set.subset_union_right))]
    exact hok
  | @norm υ t =>
    simp only [XItemOk] at hok ⊢
    rw [hval t (hmem t (by rw [XItem.valVars]))]
    exact hok
  | @solFo υ x t =>
    simp only [XItemOk] at hok ⊢
    have hx : lv' υ x = lv υ x := h _
      (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (List.mem_map.mpr ⟨_, hit, rfl⟩)))
    rw [hx, hval t (hmem t (by rw [XItem.valVars]))]
    exact hok
  | solSo X M => exact hok

/-- **So satisfaction reads the recipes only there**: an assignment that agrees with a satisfying
one at the variables the system mentions satisfies it too. -/
theorem XSatBy.congr_rc {Γ : XSystem S α ι} (h : ∀ p ∈ xVars Γ, rc' p.1 p.2 = rc p.1 p.2)
    (hsat : XSatBy E R weak rc lv Γ) : XSatBy E R weak rc' lv Γ := by
  have key : ∀ (Δ pre : XSystem S α ι), (∀ it ∈ Δ, it ∈ Γ) →
      XRunsFrom E R weak rc lv Γ pre Δ → XRunsFrom E R weak rc' lv Γ pre Δ := by
    intro Δ
    induction Δ with
    | nil => intro _ _ _; exact trivial
    | cons it rest ih =>
      intro pre hmem hrun
      exact ⟨XItemOk.congr_rc h (hmem it (List.mem_cons_self ..)) hrun.1,
        ih _ (fun jt hjt => hmem jt (List.mem_cons_of_mem _ hjt)) hrun.2⟩
  exact key Γ [] (fun _ hit => hit) hsat

/-- **And the values only there**, which is what a rule that *extends* the assignment at variables
fresh for the system needs: the extension is invisible to it. -/
theorem XSatBy.congr_lv {Γ : XSystem S α ι} {lv' : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (h : ∀ p ∈ xVars Γ, lv' p.1 p.2 = lv p.1 p.2) (hsat : XSatBy E R weak rc lv Γ) :
    XSatBy E R weak rc lv' Γ := by
  have key : ∀ (Δ pre : XSystem S α ι), (∀ it ∈ Δ, it ∈ Γ) →
      XRunsFrom E R weak rc lv Γ pre Δ → XRunsFrom E R weak rc lv' Γ pre Δ := by
    intro Δ
    induction Δ with
    | nil => intro _ _ _; exact trivial
    | cons it rest ih =>
      intro pre hmem hrun
      exact ⟨XItemOk.congr_lv h (hmem it (List.mem_cons_self ..)) hrun.1,
        ih _ (fun jt hjt => hmem jt (List.mem_cons_of_mem _ hjt)) hrun.2⟩
  exact key Γ [] (fun _ hit => hit) hsat

/-! ## Replacing an item, and inserting a block

`Procedure/Main.lean` reads the rules in the direction soundness needs: from the system a step
produces to the system it started from. Completeness needs the other direction, and for the rules
that *resolve* a constraint it is the same bookkeeping with the roles swapped — the item that
replaces the constraint carries its own condition, and the facts do not shrink, a constraint
offering none.
-/

/-- **Replacing one item by another whose condition holds**, the facts not shrinking. -/
theorem XSatBy.replace {Γ₁ Γ₂ : XSystem S α ι} {it it' : XItem S α ι}
    (hpar : XItem.par it' = XItem.par it)
    (hok : XItemOk E R weak rc lv (Γ₁ ++ it' :: Γ₂) Γ₁ it')
    (hfacts : xFacts rc lv (Γ₁ ++ it :: Γ₂) ⊆ xFacts rc lv (Γ₁ ++ it' :: Γ₂))
    (h : XSatBy E R weak rc lv (Γ₁ ++ it :: Γ₂)) :
    XSatBy E R weak rc lv (Γ₁ ++ it' :: Γ₂) := by
  rw [XSatBy, XRunsFrom_append, XRunsFrom_cons] at h
  rw [XSatBy, XRunsFrom_append, XRunsFrom_cons]
  refine ⟨h.1.mono_facts hfacts, hok, XRunsFrom.mono_pre ?_ (h.2.2.mono_facts hfacts)⟩
  simp only [List.nil_append, xPars_append, xPars_eq_of_par_eq hpar]
  exact subset_rfl

/-- **Inserting a block that runs**: if its items hold, each read in the prefix that stands before
it, satisfaction survives. -/
theorem XSatBy.insert_block {Γ₁ Γ₂ Δ : XSystem S α ι}
    (hrun : XRunsFrom E R weak rc lv (Γ₁ ++ Δ ++ Γ₂) Γ₁ Δ)
    (h : XSatBy E R weak rc lv (Γ₁ ++ Γ₂)) : XSatBy E R weak rc lv (Γ₁ ++ Δ ++ Γ₂) := by
  have hassoc : (Γ₁ ++ Δ ++ Γ₂ : XSystem S α ι) = Γ₁ ++ (Δ ++ Γ₂) := List.append_assoc Γ₁ Δ Γ₂
  rw [hassoc] at hrun
  have hsub : xFacts rc lv (Γ₁ ++ Γ₂) ⊆ xFacts rc lv (Γ₁ ++ (Δ ++ Γ₂)) :=
    xFacts_mono rc lv fun kt hkt => by
      rcases List.mem_append.mp hkt with hj | hj
      · exact List.mem_append_left _ hj
      · exact List.mem_append_right _ (List.mem_append_right _ hj)
  rw [XSatBy, XRunsFrom_append] at h
  rw [XSatBy, hassoc, XRunsFrom_append, XRunsFrom_append]
  refine ⟨h.1.mono_facts hsub, by simpa using hrun, ?_⟩
  refine XRunsFrom.mono_pre ?_ (h.2.mono_facts hsub)
  simp only [List.nil_append, xPars_append]
  exact Set.subset_union_left

/-- **Inserting a block when the old items' conditions are already read in the new system**: the
form `Context-1` needs, its own added rule being what derives the reduct, so that the designated
constraint's condition cannot be read in the old system at all (finding 59). Everything is in the
definition: a run of the concatenation is the runs of the parts, and a longer prefix publishes at
least as much. -/
theorem XSatBy.of_runs_insert {Γ₁ Γ₂ Δ : XSystem S α ι}
    (hold : XRunsFrom E R weak rc lv (Γ₁ ++ Δ ++ Γ₂) [] (Γ₁ ++ Γ₂))
    (hblock : XRunsFrom E R weak rc lv (Γ₁ ++ Δ ++ Γ₂) Γ₁ Δ) :
    XSatBy E R weak rc lv (Γ₁ ++ Δ ++ Γ₂) := by
  have hassoc : (Γ₁ ++ Δ ++ Γ₂ : XSystem S α ι) = Γ₁ ++ (Δ ++ Γ₂) := List.append_assoc Γ₁ Δ Γ₂
  rw [hassoc] at hold hblock
  rw [XRunsFrom_append] at hold
  rw [XSatBy, hassoc, XRunsFrom_append, XRunsFrom_append]
  refine ⟨hold.1, by simpa using hblock, XRunsFrom.mono_pre ?_ (by simpa using hold.2)⟩
  simp only [List.nil_append, xPars_append]
  exact Set.subset_union_left

/-- **A block whose items all hold at the prefix it starts from runs.** Reading an item further
along only offers more parameters, so nothing has to be said about what the block itself publishes —
unlike `XRunsFrom.ok_of_mem_of_noPars`, which goes the other way. -/
theorem XRunsFrom.of_forall_mem {Γ : XSystem S α ι} :
    ∀ {pre Δ : XSystem S α ι}, (∀ it ∈ Δ, XItemOk E R weak rc lv Γ pre it) →
      XRunsFrom E R weak rc lv Γ pre Δ
  | _, [], _ => trivial
  | _, _ :: _, h => ⟨h _ (List.mem_cons_self ..), XRunsFrom.of_forall_mem fun jt hjt =>
      XItemOk.mono_pre (by rw [xPars_append]; exact Set.subset_union_left)
        (h jt (List.mem_cons_of_mem _ hjt))⟩

/-! ## Relate

The rule that opens a fresh second-order variable and records what it is equal to. Its three items
hold for the assignment extended at that variable: the constraint by the deduction the step was
guessed from, the equation freely — `Ψ` carries no condition on the assignment, the thesis' relation
between `θ` and `λ` being a separate clause — and the normalisation condition because the value's
instance is `R`-reduced.
-/

/-- **The assignment survives a `Relate` step.** -/
theorem XSatBy.relate {Γ : XSystem S α ι} {τ : S.Srt} {X₀ : α τ} {M₀ : Term S α τ}
    {t₀ : Val S α ι τ} (hagree : ∀ p ∈ xVars Γ, rc' p.1 p.2 = rc p.1 p.2)
    (hrecipe : XRecipe Γ (rc' τ X₀))
    (hded : XDed (xFacts rc' lv Γ) (rc' τ X₀) (Val.isubst lv t₀))
    (hnorm : ∀ i : ι, Normal R (Val.isubst lv t₀ i)) (hsat : XSatBy E R weak rc lv Γ) :
    XSatBy E R weak rc' lv
      (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) := by
  -- the old items do not notice the new variable
  have h0 : XSatBy E R weak rc' lv Γ := hsat.congr_rc hagree
  -- the constraint the step opens, read in any system that contains the old one
  have hok₁ : ∀ Δ : XSystem S α ι, Γ ⊆ Δ →
      XItemOk E R weak rc' lv Δ Γ (XItem.ded X₀ t₀ : XItem S α ι) := by
    intro Δ hsub
    have hmono : XDed (xFacts rc' lv Δ) (rc' τ X₀) (Val.isubst lv t₀) :=
      hded.mono (xFacts_mono rc' lv hsub)
    cases weak with
    | true => exact ⟨hrecipe, Val.isubst lv t₀, hmono, Val.Eqv.refl _⟩
    | false => exact ⟨hrecipe, hmono⟩
  -- and the three items go in one at a time
  have h1 : XSatBy E R weak rc' lv (Γ ++ [XItem.ded X₀ t₀]) := by
    have := XSatBy.insert_one (Γ₁ := Γ) (Γ₂ := []) (it := XItem.ded X₀ t₀)
      (hok₁ _ (by simp)) (by simpa using h0)
    simpa using this
  have h2 : XSatBy E R weak rc' lv
      (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀]) := by
    have := XSatBy.insert_one (Γ₁ := Γ ++ [XItem.ded X₀ t₀]) (Γ₂ := [])
      (it := (XItem.eqn [] (Term.var X₀) M₀ : XItem S α ι)) trivial (by simpa using h1)
    simpa using this
  have := XSatBy.insert_one
    (Γ₁ := Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀]) (Γ₂ := [])
    (it := (XItem.norm t₀ : XItem S α ι)) ?_ (by simpa using h2)
  · simpa using this
  · cases weak with
    | true => exact trivial
    | false => exact hnorm

/-! ## Imitate

The rule that lets the attacker apply a public symbol. Its `λ'` sends the fresh `Xᵢ` to the recipes
the old `λ(X)` was built from — the hypothesis `λ'(X) = f(λ'(X₁),…,λ'(Xₙ))`, which is at once what
the record asks of the assignment and what makes the new constraints add up to the old one — and
keeps `λ` elsewhere. So the old items do not notice, the record is absorbed, and what is left is the
new constraints' own conditions, read at the position the old constraint stood in.
-/

/-- **The assignment survives an `Imitate` step.** -/
theorem XSatBy.imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    (hf : S.resSort f = τ) {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hagree : ∀ p ∈ xVars (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂),
      rc' p.1 p.2 = rc p.1 p.2)
    (hX : rc' τ X = .app f hf fun i => rc' _ (Xs i))
    (hnew : ∀ i, XItemOk E R weak rc' lv
      (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂) Γ₁
      (XItem.ded (Xs i) (ts i)))
    (hsat : XSatBy E R weak rc lv
      (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂)) :
    XSatBy E R weak rc' lv (xSubstSo (oneSubst X (.app f hf fun i => .var (Xs i)))
      (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (.app f hf fun i => .var (Xs i)) :: Γ₂)) := by
  set N : Term S α τ := .app f hf fun i => .var (Xs i) with hN
  set D : XSystem S α ι := List.ofFn fun i => XItem.ded (Xs i) (ts i) with hD
  -- the record is absorbed: that is the hypothesis on `λ'(X)`
  have hsc : SoClosed (oneSubst X N) rc' := by
    refine soClosed_oneSubst ?_
    rw [hX, hN, Term.subst_app]
    exact congrArg _ (funext fun i => (Term.subst_var ..).symm)
  rw [XSatBy_substSo hsc]
  -- the facts are those of the two blocks the step does not touch
  have hold : xFacts rc' lv (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂)
      = xFacts rc' lv (Γ₁ ++ Γ₂) := xFacts_cons_of_fact_none rfl Γ₁ Γ₂
  have hmid : xFacts rc' lv (Γ₁ ++ XItem.solSo X N :: Γ₂) = xFacts rc' lv (Γ₁ ++ Γ₂) :=
    xFacts_cons_of_fact_none rfl Γ₁ Γ₂
  have hnewf : xFacts rc' lv (Γ₁ ++ D ++ XItem.solSo X N :: Γ₂) = xFacts rc' lv (Γ₁ ++ Γ₂) := by
    have h1 : (Γ₁ ++ D ++ XItem.solSo X N :: Γ₂ : XSystem S α ι)
        = Γ₁ ++ (D ++ [XItem.solSo X N]) ++ Γ₂ := by simp
    rw [h1]
    refine xFacts_insert_of_fact_none (fun it hit => ?_) Γ₁ Γ₂
    rcases List.mem_append.mp hit with hit | hit
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hit
      rfl
    · rw [List.mem_singleton.mp hit]
      rfl
  -- the old items do not notice the fresh variables
  have h0 : XSatBy E R weak rc' lv
      (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂) := hsat.congr_rc hagree
  -- the constraint becomes the record it is resolved by
  have h1 : XSatBy E R weak rc' lv (Γ₁ ++ XItem.solSo X N :: Γ₂) := by
    refine XSatBy.replace (it := XItem.ded X fun j => .app f hf fun i => ts i j) rfl ?_
      (hold.trans hmid.symm).subset h0
    change rc' τ X = N.subst rc'
    rw [hX, hN, Term.subst_app]
    exact congrArg _ (funext fun i => (Term.subst_var ..).symm)
  -- and the fresh constraints go in, each read where the old one stood
  refine XSatBy.insert_block (Γ₁ := Γ₁) (Γ₂ := XItem.solSo X N :: Γ₂) (Δ := D) ?_ h1
  refine XRunsFrom.of_forall_mem fun it hit => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hit
  exact (hnew i).mono_facts (hold.trans hnewf.symm).subset

/-! ## Resolving a constraint: Coalesce and Project

Three rules replace a constraint `X ▷? t` by a record `X := M` and apply it — `Coalesce`, where `M`
is the other constraint's variable, `Imitate`, where it is the public symbol applied to the fresh
variables, and `Project`, where it is the environment rule's recipe. What all three ask of the
assignment is that it already read the record as an equation, `λ(X) = Mλ`, which is how the step was
guessed; the assignment itself does not move, so one lemma does the bookkeeping.
-/

/-- **Resolving a constraint by a record the assignment already reads as an equation.** -/
theorem XSatBy.resolve {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {M : Term S α τ}
    {t : Val S α ι τ} (hX : rc τ X = M.subst rc)
    (hsat : XSatBy E R weak rc lv (Γ₁ ++ XItem.ded X t :: Γ₂)) :
    XSatBy E R weak rc lv (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) :=
  (XSatBy_substSo (soClosed_oneSubst hX) _).mpr
    (XSatBy.replace (it := XItem.ded X t) rfl hX
      ((xFacts_cons_of_fact_none rfl Γ₁ Γ₂).trans
        (xFacts_cons_of_fact_none (it := XItem.solSo X M) rfl Γ₁ Γ₂).symm).subset hsat)

/-- **The assignment survives a `Coalesce` step** as soon as it identifies the two recipes. What the
thesis does with a case analysis on `maxpar(X₁λ)` and `maxpar(X₂λ)` is to *build* such an
assignment; this is the bookkeeping that follows. -/
theorem XSatBy.coalesce {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ} {t : Val S α ι τ}
    (hX : rc τ X₂ = rc τ X₁)
    (hsat : XSatBy E R weak rc lv (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))) :
    XSatBy E R weak rc lv (xSubstSo (oneSubst X₂ (Term.var X₁))
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) := by
  have h1 : (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) : XSystem S α ι)
      = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.ded X₂ t :: Γ₃ := by simp
  have h2 : (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃) : XSystem S α ι)
      = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃ := by simp
  rw [h2]
  exact XSatBy.resolve (by rw [hX, Term.subst_var]) (h1 ▸ hsat)

/-! ## The unifier a rule applies

`Project`, `Constrain`, `Narrowing` and the two `Context` rules unify, apply the unifier to the
whole system and record it at the variables of its support. Here too the assignment does not move:
an idempotent most general unifier divides every unifier, so `λ` already absorbs `μ` —
`compFo μ λ = λ`, which is also the hypothesis §4.4's measure comparisons carry. Each record then
says exactly what absorbing the unifier says at one variable, and `XSatBy_substFo` reads the
substituted system through `compFo`.
-/

/-- **Appending a block that runs.** -/
theorem XSatBy.append_tail {Γ Δ : XSystem S α ι} (hrun : XRunsFrom E R weak rc lv (Γ ++ Δ) Γ Δ)
    (h : XSatBy E R weak rc lv Γ) : XSatBy E R weak rc lv (Γ ++ Δ) := by
  have h1 := XSatBy.insert_block (Γ₁ := Γ) (Γ₂ := ([] : XSystem S α ι)) (Δ := Δ)
    (by simpa using hrun) (by simpa using h)
  simpa using h1

/-- **A record of the unifier holds** wherever it is read, the assignment absorbing the unifier. -/
theorem xItemOk_records (hlv : compFo μ lv = lv) {xs : List (Sigma α)} {Γ pre : XSystem S α ι}
    {it : XItem S α ι} (hit : it ∈ xRecordsFo (ι := ι) xs μ) :
    XItemOk E R weak rc lv Γ pre it := by
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hit
  have heq : Val.isubst lv (fun _ => μ p.1 p.2) = lv p.1 p.2 := by
    change compFo μ lv p.1 p.2 = lv p.1 p.2
    rw [hlv]
  cases weak with
  | false => exact heq.symm
  | true =>
    change Val.Eqv E (lv p.1 p.2) (Val.isubst lv fun _ => μ p.1 p.2)
    rw [heq]
    exact Val.Eqv.refl _

/-- **The assignment survives the unifier, records and all.** -/
theorem XSatBy.substFo_records (hlv : compFo μ lv = lv) {Γ : XSystem S α ι} (hμ : FoOk μ Γ)
    (xs : List (Sigma α)) (hsat : XSatBy E R weak rc lv Γ) :
    XSatBy E R weak rc lv (xSubstFo μ Γ ++ xRecordsFo xs μ) :=
  XSatBy.append_tail (XRunsFrom.of_forall_mem fun _ hit => xItemOk_records hlv hit)
    ((XSatBy_substFo hμ).mpr (by rw [hlv]; exact hsat))

/-- **The assignment survives a `Project` step.** -/
theorem XSatBy.project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {M : Term S α τ}
    {t : Val S α ι τ} (xs : List (Sigma α)) (hX : rc τ X = M.subst rc) (hlv : compFo μ lv = lv)
    (hμ : FoOk μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)))
    (hsat : XSatBy E R weak rc lv (Γ₁ ++ XItem.ded X t :: Γ₂)) :
    XSatBy E R weak rc lv (xSubstFo μ (xSubstSo (oneSubst X M)
      (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++ xRecordsFo xs μ) :=
  XSatBy.substFo_records hlv hμ xs (XSatBy.resolve hX hsat)

/-- **The assignment survives a `Constrain` step.** The equality it solves goes away — an equality
offers no fact and publishes nothing — the normalisation condition it adds holds of the value's
instance, and the unifier is absorbed. -/
theorem XSatBy.constrain {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {u v : Val S α ι τ}
    (xs : List (Sigma α)) (hlv : compFo μ lv = lv)
    (hμ : FoOk μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]))
    (hnorm : ∀ i : ι, Normal R (Val.isubst lv u i))
    (hsat : XSatBy E R weak rc lv (Γ₁ ++ XItem.eq u v :: Γ₂)) :
    XSatBy E R weak rc lv (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) := by
  refine XSatBy.substFo_records hlv hμ xs ?_
  have h1 : XSatBy E R weak rc lv (Γ₁ ++ Γ₂) := by
    refine XSatBy.erase_middle (Δ := [XItem.eq u v])
      (xPars_eq_empty fun it hit => by rw [List.mem_singleton.mp hit]; rfl)
      (xFacts_eq_empty rc lv fun it hit => by rw [List.mem_singleton.mp hit]; rfl) ?_
    simpa using hsat
  refine XSatBy.append_tail (XRunsFrom.of_forall_mem fun it hit => ?_) h1
  rw [List.mem_singleton.mp hit]
  cases weak with
  | true => exact trivial
  | false => exact hnorm

/-! ## The Context rules

Both insert a block at the position the step chooses — a constraint for each variable of the `lᵢ`,
a normalisation condition for each `lᵢ`, an equation between the two recipes, and, for
`Context-1`, the rule it derives — open a fresh second-order variable for each hole, and apply a
unifier. The three ingredients are already here: `congr_rc` for the fresh variables,
`insert_block` for the block and `substFo_records` for the unifier.
-/

/-- **The shape the two `Context` rules share.** -/
theorem XSatBy.insert_block_substFo {Γ₁ Γ₂ Δ : XSystem S α ι} (xs : List (Sigma α))
    (hagree : ∀ p ∈ xVars (Γ₁ ++ Γ₂), rc' p.1 p.2 = rc p.1 p.2) (hlv : compFo μ lv = lv)
    (hμ : FoOk μ (Γ₁ ++ Δ ++ Γ₂)) (hrun : XRunsFrom E R weak rc' lv (Γ₁ ++ Δ ++ Γ₂) Γ₁ Δ)
    (hsat : XSatBy E R weak rc lv (Γ₁ ++ Γ₂)) :
    XSatBy E R weak rc' lv (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂) ++ xRecordsFo xs μ) :=
  XSatBy.substFo_records hlv hμ xs (XSatBy.insert_block hrun (hsat.congr_rc hagree))

/-- **A `Context-2` block runs** when its fresh constraints and its normalisation conditions hold at
the position the step chooses; the equation it records asks nothing of the assignment. -/
theorem xRunsFrom_block₂ {Γ pre : XSystem S α ι} {τ₀ : S.Srt} {l : Term S α τ₀} {d : Decomp l}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    {ctx' : Term S (Hole S α) τ₀}
    (hys : ∀ q ∈ d.ys,
      XItemOk E R weak rc lv Γ pre (XItem.ded (Ys q) (fun _ => q.2) : XItem S α ι))
    (hls : ∀ q ∈ d.ls,
      XItemOk E R weak rc lv Γ pre (XItem.norm (fun _ => q.2) : XItem S α ι)) :
    XRunsFrom E R weak rc lv Γ pre (d.block₂ (ι := ι) Ys rcp ctx') := by
  refine XRunsFrom.of_forall_mem fun it hit => ?_
  simp only [Decomp.block₂, Decomp.constraints, Decomp.norms, List.append_assoc, List.mem_append,
    List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | rfl
  · exact hys q hq
  · exact hls q hq
  · exact trivial

/-- **And so does a `Context-1` block**, the rule it adds asking nothing of the assignment
either. -/
theorem xRunsFrom_block₁ {Γ pre : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀} {d : Decomp l}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α}
    (hys : ∀ q ∈ d.ys,
      XItemOk E R weak rc lv Γ pre (XItem.ded (Ys q) (fun _ => q.2) : XItem S α ι))
    (hls : ∀ q ∈ d.ls,
      XItemOk E R weak rc lv Γ pre (XItem.norm (fun _ => q.2) : XItem S α ι)) :
    XRunsFrom E R weak rc lv Γ pre (d.block₁ (ι := ι) Ys rcp rcp' r) := by
  refine XRunsFrom.of_forall_mem fun it hit => ?_
  simp only [Decomp.block₁, Decomp.constraints, Decomp.norms, List.append_assoc, List.mem_append,
    List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | rfl | rfl
  · exact hys q hq
  · exact hls q hq
  · exact trivial
  · exact trivial

/-- **The assignment survives a `Context-1` step.** -/
theorem XSatBy.context₁ {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀} {d : Decomp l}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α} (xs : List (Sigma α))
    (hagree : ∀ p ∈ xVars (Γ₁ ++ Γ₂), rc' p.1 p.2 = rc p.1 p.2) (hlv : compFo μ lv = lv)
    (hμ : FoOk μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂))
    (hys : ∀ q ∈ d.ys, XItemOk E R weak rc' lv (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) Γ₁
      (XItem.ded (Ys q) (fun _ => q.2) : XItem S α ι))
    (hls : ∀ q ∈ d.ls, XItemOk E R weak rc' lv (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) Γ₁
      (XItem.norm (fun _ => q.2) : XItem S α ι))
    (hsat : XSatBy E R weak rc lv (Γ₁ ++ Γ₂)) :
    XSatBy E R weak rc' lv
      (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) :=
  XSatBy.insert_block_substFo xs hagree hlv hμ (xRunsFrom_block₁ hys hls) hsat

/-- **The assignment survives a `Context-2` step.** -/
theorem XSatBy.context₂ {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l : Term S α τ₀} {d : Decomp l}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    {ctx' : Term S (Hole S α) τ₀} (xs : List (Sigma α))
    (hagree : ∀ p ∈ xVars (Γ₁ ++ Γ₂), rc' p.1 p.2 = rc p.1 p.2) (hlv : compFo μ lv = lv)
    (hμ : FoOk μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂))
    (hys : ∀ q ∈ d.ys, XItemOk E R weak rc' lv (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) Γ₁
      (XItem.ded (Ys q) (fun _ => q.2) : XItem S α ι))
    (hls : ∀ q ∈ d.ls, XItemOk E R weak rc' lv (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) Γ₁
      (XItem.norm (fun _ => q.2) : XItem S α ι))
    (hsat : XSatBy E R weak rc lv (Γ₁ ++ Γ₂)) :
    XSatBy E R weak rc' lv (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) :=
  XSatBy.insert_block_substFo xs hagree hlv hμ (xRunsFrom_block₂ hys hls) hsat

/-! ### The two halves, read in the system the step builds

`XSatBy.context₁`/`₂` above read the old items' conditions in the *old* system and transfer them.
That is not available to `Context-1`, whose designated constraint is met only through the rule the
step adds (finding 59), so the old items' conditions are read in the new system from the start —
which is what `exists_xSatBy_context` returns. Gluing them to the block's own conditions is then the
definition unfolded: `XSatBy.of_runs_insert`. -/

/-- **The system a `Context-1` step builds is satisfied**, the old items' conditions being read
there and the block's two own conditions holding. -/
theorem xSatBy_block₁ {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀} {d : Decomp l}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α}
    (hold : XRunsFrom E R weak rc lv (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) [] (Γ₁ ++ Γ₂))
    (hys : ∀ q ∈ d.ys, XItemOk E R weak rc lv (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) Γ₁
      (XItem.ded (Ys q) (fun _ => q.2) : XItem S α ι))
    (hls : ∀ q ∈ d.ls, XItemOk E R weak rc lv (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) Γ₁
      (XItem.norm (fun _ => q.2) : XItem S α ι)) :
    XSatBy E R weak rc lv (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) :=
  XSatBy.of_runs_insert hold (xRunsFrom_block₁ hys hls)

/-- **And so is the one a `Context-2` step builds.** -/
theorem xSatBy_block₂ {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l : Term S α τ₀} {d : Decomp l}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    {ctx' : Term S (Hole S α) τ₀}
    (hold : XRunsFrom E R weak rc lv (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) [] (Γ₁ ++ Γ₂))
    (hys : ∀ q ∈ d.ys, XItemOk E R weak rc lv (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) Γ₁
      (XItem.ded (Ys q) (fun _ => q.2) : XItem S α ι))
    (hls : ∀ q ∈ d.ls, XItemOk E R weak rc lv (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) Γ₁
      (XItem.norm (fun _ => q.2) : XItem S α ι)) :
    XSatBy E R weak rc lv (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) :=
  XSatBy.of_runs_insert hold (xRunsFrom_block₂ hys hls)

end Survive

end Procedure
