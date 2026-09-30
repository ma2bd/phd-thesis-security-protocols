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
  {rc rc' ρ : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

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

variable [DecidableEq (Sigma α)]


/-- **The facts a system offers read the recipes only at the variables it mentions.** -/
theorem xFacts_congr_rc {Γ : XSystem S α ι} (h : ∀ p ∈ xVars Γ, rc' p.1 p.2 = rc p.1 p.2) :
    xFacts rc' lv Γ = xFacts rc lv Γ := by
  have hitem : ∀ it ∈ Γ, XItem.fact rc' lv it = XItem.fact rc lv it := by
    intro it hit
    cases it with
    | know M t =>
      have hM : M.subst rc' = M.subst rc :=
        Term.subst_congr fun p hp =>
          h p (mem_xVars_of_mem_recipeVars hit (Finset.mem_coe.mpr hp))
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

variable [Kinds S]

/-- **And so does an item's condition.** -/
theorem XItemOk.congr_rc {Γ pre : XSystem S α ι} (h : ∀ p ∈ xVars Γ, rc' p.1 p.2 = rc p.1 p.2)
    {it : XItem S α ι} (hit : it ∈ Γ) (hok : XItemOk E R weak rc lv Γ pre it) :
    XItemOk E R weak rc' lv Γ pre it := by
  have hfacts : xFacts rc' lv Γ = xFacts rc lv Γ := xFacts_congr_rc h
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
  have hfnone : ∀ it : XItem S α ι, XItem.fact rc' lv it = none →
      xFacts rc' lv (Γ₁ ++ it :: Γ₂) = xFacts rc' lv (Γ₁ ++ Γ₂) := by
    intro it hit
    have h := xFacts_insert_of_fact_none (Δ := [it]) (by simpa using hit) Γ₁ Γ₂
    simpa using h
  have hold : xFacts rc' lv (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂)
      = xFacts rc' lv (Γ₁ ++ Γ₂) := hfnone _ rfl
  have hmid : xFacts rc' lv (Γ₁ ++ XItem.solSo X N :: Γ₂) = xFacts rc' lv (Γ₁ ++ Γ₂) :=
    hfnone _ rfl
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

end Survive

end Procedure
