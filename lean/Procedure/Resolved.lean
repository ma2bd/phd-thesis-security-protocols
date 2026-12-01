import Procedure.Extended

/-!
# Pre-resolved and resolved systems, and `prop:syst_resolus`(1)

§4.1.1 singles out the systems the procedure aims at. A system is *pre-resolved* when the right-hand
sides of its deduction constraints are pairwise distinct variables, and *resolved* when moreover it
has no equality constraint, its disequality constraints hold outright, and the terms it asks to be
normal are normal. `prop:syst_resolus`(1) then says every resolved system is satisfiable — which is
what makes the whole procedure worth running.

The proof of §4.1.1 gives every variable a fresh free public constant, the second-order variable of
a constraint getting the constant of the variable it deduces, so that its recipe is that constant
and the value it must compute is the same constant. The records of `σ` are the one place the
assignment is not simply a constant: a resolved variable takes the value its record gives it, which
is `canonFrom` below, read along the list exactly as chapter 3's `fo` is.

`lem:preres_sat` is the equivalence: pre-resolved is saturated for the pre-resolution rules.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## Pre-resolved and resolved systems -/

/-- The right-hand side of a deduction constraint is a variable. -/
def XItem.VarRhs : XItem S α ι → Prop
  | .ded (τ := τ) _ t => ∃ x : α τ, t = fun _ => .var x
  | _ => True

/-- An equality constraint. -/
def XItem.IsEq : XItem S α ι → Prop
  | .eq _ _ => True
  | _ => False

section Resolved

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **Pre-resolved** (`def:syst_particuliers`): the right-hand sides of the deduction constraints
are pairwise distinct variables. Distinctness says the variables two constraints cover are disjoint.
-/
structure XPreResolved (Γ : XSystem S α ι) : Prop where
  /-- Every deduction constraint asks for a bare variable. -/
  varRhs : ∀ it ∈ Γ, XItem.VarRhs it
  /-- And two constraints standing one before the other cover disjoint sets of variables, which on
  constraints asking for a variable is distinctness of those variables. -/
  disj : ∀ (Γ₁ Γ₂ Γ₃ : XSystem S α ι) (it it' : XItem S α ι),
    Γ = Γ₁ ++ it :: (Γ₂ ++ it' :: Γ₃) → Disjoint (XItem.covered it) (XItem.covered it')

/-- **Resolved** (`def:syst_particuliers`). -/
structure XResolved (E R : Rules S α) (Γ : XSystem S α ι) : Prop where
  /-- It is pre-resolved. -/
  pre : XPreResolved Γ
  /-- No equality constraint is left: `Constrain` has solved them all. -/
  noEq : ∀ it ∈ Γ, ¬ XItem.IsEq it
  /-- Every disequality it carries is true in the theory. -/
  neq : ∀ {τ : S.Srt} {u v : Val S α ι τ}, XItem.neq u v ∈ Γ → Val.Neqv E u v
  /-- And every value it marks normal is in `R`-normal form. -/
  norm : ∀ {τ : S.Srt} {t : Val S α ι τ}, XItem.norm t ∈ Γ → ∀ i, Normal R (t i)

/-! ## The freshness the conventions of §4.1 provide -/

/-- The variables the records of `σ` resolve, first-order part. -/
def XItem.solvedFo : XItem S α ι → Option (Sigma α)
  | .solFo (τ := τ) x _ => some ⟨τ, x⟩
  | _ => none

/-- The support of `σ` on the first-order side. -/
def xSolvedFo (Γ : XSystem S α ι) : Set (Sigma α) := {p | some p ∈ Γ.map XItem.solvedFo}

/-- The variables the records of `σ` resolve, second-order part. -/
def XItem.solvedSo : XItem S α ι → Option (Sigma α)
  | .solSo (τ := τ) X _ => some ⟨τ, X⟩
  | _ => none

/-- The support of `σ` on the second-order side. -/
def xSolvedSo (Γ : XSystem S α ι) : Set (Sigma α) := {p | some p ∈ Γ.map XItem.solvedSo}

/-- **The second-order side of a system's variables**: those it mentions otherwise than in a value —
as a constraint's variable, as one `σ` resolves, or inside a recipe. §4.1.1's construction is
injective there (`paired` identifies a constraint's constant with the constant of the variable it
deduces, so it is the *values*' side that the two inverses disagree on), and that is where
`prop:syst_resolus`(2)'s `ρ²` inverts. -/
def xSoVars (Γ : XSystem S α ι) : Set (Sigma α) :=
  {p | (p ∈ xDed Γ ∨ p ∈ xSolvedSo Γ ∨ ∃ it ∈ Γ, p ∈ XItem.recipeVars it) ∧ p ∉ xValVars Γ}

/-- **No item binds a variable the items after it use**: the freshness conventions of §4.1,
together with the idempotence of `σ` (whose records are exactly the `sol` items). -/
def XFresh (Γ : XSystem S α ι) : Prop :=
  ∀ (Γ₁ Γ₂ : XSystem S α ι) (it : XItem S α ι), Γ = Γ₁ ++ it :: Γ₂ →
    (∀ p ∈ XItem.valVars it, p ∉ xSolvedFo Γ₂) ∧
      (∀ p, XItem.solvedFo it = some p → p ∉ xSolvedFo Γ₂) ∧
      (∀ p, XItem.dedVar it = some p → p ∉ xSolvedSo Γ₂) ∧
      (∀ p ∈ XItem.recipeVars it, p ∉ xSolvedSo Γ₂)

end Resolved

section PreResolvedEq

variable [DecidableEq (Sigma α)]

/-- **`def:syst_particuliers`'s second half, read as the endgame's invariant asks for it**: at a
pre-resolved system, two constraints asking for the same value **are** the same constraint. Both
cover exactly that value's one variable, and the covered sets of two distinct items are disjoint —
so the two cannot stand at two places of the list. This is the half `Coalesce` needs, and what
`exists_noUnifOk` asks of `𝒞₀`. -/
theorem eq_of_ded_of_preResolved [Nonempty ι] {Γ : XSystem S α ι} (hpre : XPreResolved Γ)
    {τ : S.Srt} {X X' : α τ} {t : Val S α ι τ} (h : XItem.ded X t ∈ Γ)
    (h' : XItem.ded X' t ∈ Γ) : X = X' := by
  classical
  obtain ⟨y, rfl⟩ : ∃ y : α τ, t = fun _ => Term.var y := hpre.varRhs _ h
  -- the one variable both constraints cover
  have hcov : ∀ Y : α τ, (⟨τ, y⟩ : Sigma α) ∈
      XItem.covered (XItem.ded Y (fun _ : ι => Term.var y) : XItem S α ι) := by
    intro Y
    refine Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, ?_⟩
    simp
  have hnd : ∀ (A B C : XSystem S α ι) (Y Y' : α τ),
      Γ = A ++ XItem.ded Y (fun _ : ι => Term.var y) ::
        (B ++ XItem.ded Y' (fun _ : ι => Term.var y) :: C) → False := by
    intro A B C Y Y' hdec
    exact Set.disjoint_left.mp (hpre.disj A B C _ _ hdec) (hcov Y) (hcov Y')
  by_contra hne
  obtain ⟨A, B, rfl⟩ := List.append_of_mem h
  rcases List.mem_append.mp h' with hc | hc
  · obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem hc
    exact hnd A₁ A₂ B X' X (by simp)
  · rcases List.mem_cons.mp hc with heq | hc'
    · have h1 : X' = X := by simpa using heq
      exact hne h1.symm
    · obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem hc'
      exact hnd A B₁ B₂ X X' rfl

end PreResolvedEq

/-! ## Pre-resolvedness as a `Pairwise` -/

section Pairwise

variable [DecidableEq (Sigma α)]

/-- **Where a system reads the assignment**: at its parameters, at its constraints, at the variables
its records resolve, and at the recipes its items carry. Those are the only four places `XItemOk`
and `rStar` name `rc`, so two assignments agreeing there are indistinguishable to the system — which
is what makes the thesis' convention that `dom(λ)` is the second-order variables the system has
*introduced* free rather than a hypothesis. -/
def XRcDom (Γ : XSystem S α ι) : Set (Sigma α) :=
  xPars Γ ∪ xDed Γ ∪ xSolvedSo Γ ∪ {p : Sigma α | ∃ it ∈ Γ, p ∈ XItem.recipeVars it}

theorem mem_xRcDom_of_mem_xPars {Γ : XSystem S α ι} {p : Sigma α} (h : p ∈ xPars Γ) :
    p ∈ XRcDom Γ := Or.inl (Or.inl (Or.inl h))

theorem mem_xRcDom_of_mem_xDed {Γ : XSystem S α ι} {p : Sigma α} (h : p ∈ xDed Γ) :
    p ∈ XRcDom Γ := Or.inl (Or.inl (Or.inr h))

theorem mem_xRcDom_of_mem_xSolvedSo {Γ : XSystem S α ι} {p : Sigma α} (h : p ∈ xSolvedSo Γ) :
    p ∈ XRcDom Γ := Or.inl (Or.inr h)

theorem mem_xRcDom_of_mem_recipeVars {Γ : XSystem S α ι} {it : XItem S α ι} (hit : it ∈ Γ)
    {p : Sigma α} (h : p ∈ XItem.recipeVars it) : p ∈ XRcDom Γ := Or.inr ⟨it, hit, h⟩


/-- Two members of a list at distinct positions are a two-element sublist of it, and conversely:
the form `XPreResolved`'s second field takes and the form `List.Pairwise` takes. -/
theorem sublist_pair_iff {β : Type} {l : List β} {a b : β} :
    List.Sublist [a, b] l ↔ ∃ A B C : List β, l = A ++ a :: (B ++ b :: C) := by
  constructor
  · intro h
    induction l with
    | nil => exact absurd h (by simp)
    | cons x l ih =>
      rcases List.sublist_cons_iff.mp h with h' | ⟨t, ht, h'⟩
      · obtain ⟨A, B, C, hdec⟩ := ih h'
        exact ⟨x :: A, B, C, by rw [hdec]; simp⟩
      · obtain ⟨rfl, rfl⟩ : a = x ∧ t = [b] := by
          refine ⟨?_, ?_⟩
          · exact (by simpa using congrArg List.head? ht.symm : x = a).symm
          · simpa using congrArg List.tail ht.symm
        obtain ⟨B, C, hdec⟩ := List.append_of_mem (List.singleton_sublist.mp h')
        exact ⟨[], B, C, by rw [hdec]; simp⟩
  · rintro ⟨A, B, C, rfl⟩
    refine List.Sublist.trans ?_ (List.sublist_append_right A (a :: (B ++ b :: C)))
    refine List.cons_sublist_cons.mpr ?_
    exact List.singleton_sublist.mpr (List.mem_append_right _ (List.mem_cons_self ..))

/-- **Pre-resolvedness, read as a `Pairwise`**: `List.Pairwise`'s API — in particular
`List.pairwise_append` — is what makes a rule's preservation of it a short argument. -/
theorem xPreResolved_iff_pairwise {Γ : XSystem S α ι} :
    XPreResolved Γ ↔ (∀ it ∈ Γ, XItem.VarRhs it) ∧
      Γ.Pairwise fun it it' => Disjoint (XItem.covered it) (XItem.covered it') := by
  constructor
  · intro h
    refine ⟨h.varRhs, List.pairwise_iff_forall_sublist.mpr fun hsub => ?_⟩
    obtain ⟨A, B, C, hdec⟩ := sublist_pair_iff.mp hsub
    exact h.disj A B C _ _ hdec
  · rintro ⟨hvar, hpw⟩
    exact ⟨hvar, fun A B C it it' hdec =>
      List.pairwise_iff_forall_sublist.mp hpw (sublist_pair_iff.mpr ⟨A, B, C, hdec⟩)⟩

/-- **A block of constraints asking for fresh, pairwise distinct variables keeps a system
pre-resolved.** This is what the two `Context` rules need of the system they build, before the
unifier: the constraints they insert ask for the decomposition's variable holes, distinct because
the decomposition lists each hole once and fresh by §4.1's renaming convention. -/
theorem xPreResolved_insert {Γ₁ Γ₂ Δ : XSystem S α ι} (hpre : XPreResolved (Γ₁ ++ Γ₂))
    (hvarΔ : ∀ it ∈ Δ, XItem.VarRhs it)
    (hpwΔ : Δ.Pairwise fun it it' => Disjoint (XItem.covered it) (XItem.covered it'))
    (hdisj : ∀ it ∈ Δ, ∀ jt ∈ Γ₁ ++ Γ₂, Disjoint (XItem.covered it) (XItem.covered jt)) :
    XPreResolved (Γ₁ ++ Δ ++ Γ₂) := by
  rw [xPreResolved_iff_pairwise] at hpre
  obtain ⟨hvar, hpw⟩ := hpre
  rw [List.pairwise_append] at hpw
  obtain ⟨hpw₁, hpw₂, hcross⟩ := hpw
  rw [xPreResolved_iff_pairwise, List.append_assoc, List.pairwise_append,
    List.pairwise_append]
  refine ⟨fun it hit => ?_, hpw₁, ⟨hpwΔ, hpw₂, fun a ha b hb => ?_⟩, fun a ha b hb => ?_⟩
  · rcases List.mem_append.mp hit with hit | hit
    · exact hvar it (List.mem_append_left _ hit)
    · rcases List.mem_append.mp hit with hit | hit
      · exact hvarΔ it hit
      · exact hvar it (List.mem_append_right _ hit)
  · exact hdisj a ha b (List.mem_append_right _ hb)
  · rcases List.mem_append.mp hb with hb | hb
    · exact (hdisj b hb a (List.mem_append_left _ ha)).symm
    · exact hcross a ha b hb

end Pairwise


/-! ## `lem:preres_sat`: pre-resolved is saturated

A system is pre-resolved exactly when no pre-resolution rule applies to it. The second half reads
the shape of a constraint's right-hand side, so it is stated in the single-component setting of
chapter 4 (`Subsingleton ι`), where a value *is* a term. -/

section PreResSat

variable [Kinds S] [DecidableEq (Sigma α)] {Γ : XSystem S α ι}

/-- Reading the well-formedness of a prefix. -/
theorem XSysWF.append_inv {Δ : XSystem S α ι} :
    ∀ {Θ : XSystem S α ι}, XSysWF (Δ ++ Θ) → XSysWF Δ := by
  intro Θ
  induction Θ using List.reverseRecOn with
  | nil =>
    intro h
    simpa using h
  | append_singleton Θ it ih =>
    intro h
    rw [← List.append_assoc] at h
    exact ih h.snoc_inv.1

/-- In a well-formed system two items bind different variables. -/
theorem XSysWF.bound_ne (hwf : XSysWF Γ) {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {it it' : XItem S α ι}
    (hdec : Γ = Γ₁ ++ it :: (Γ₂ ++ it' :: Γ₃)) {p : Sigma α}
    (hb : XItem.bound it = some p) (hb' : XItem.bound it' = some p) : False := by
  have hsplit : Γ = ((Γ₁ ++ it :: Γ₂) ++ [it']) ++ Γ₃ := by
    rw [hdec]
    simp
  rw [hsplit] at hwf
  obtain ⟨hwf', hbnd, -, -⟩ := hwf.append_inv.snoc_inv
  refine hbnd p (XItem.mem_intro_of_bound hb') (xBound_subset_xIntro _ ?_)
  exact List.mem_map.mpr ⟨it, List.mem_append_right _ (List.mem_cons_self ..), hb⟩

variable [Nonempty ι]

/-- **`lem:preres_sat`, the easy half**: no pre-resolution rule applies to a pre-resolved system. -/
theorem not_xStep_of_preResolved (hres : XPreResolved Γ) {r : Option (XSystem S α ι)}
    (hstep : XStep Γ r) : False := by
  cases hstep with
  | @coalesce Γ₁ Γ₂ Γ₃ τ X₁ X₂ t hne =>
    obtain ⟨x, rfl⟩ := hres.varRhs _ (List.mem_append_right _ (List.mem_cons_self ..))
    have hdisj := hres.disj Γ₁ Γ₂ Γ₃ (XItem.ded X₁ fun _ => Term.var x)
      (XItem.ded X₂ fun _ => Term.var x) rfl
    have hmem : (⟨τ, x⟩ : Sigma α)
        ∈ XItem.covered (XItem.ded X₁ (fun _ => Term.var x) : XItem S α ι) := by
      refine Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, ?_⟩
      simp
    exact (Set.disjoint_left.mp hdisj hmem) hmem
  | @imitate Γ₁ Γ₂ τ X f hf hpub Xs ts =>
    obtain ⟨x, hx⟩ := hres.varRhs _ (List.mem_append_right _ (List.mem_cons_self ..))
    simpa using congrFun hx (Classical.arbitrary ι)
  | @project Γ₁ Γ₂ τ X t M f hf ts μ hrule hleg hX hunif =>
    obtain ⟨x, hx⟩ := hres.varRhs _ (List.mem_append_right _ (List.mem_cons_self ..))
    simpa using congrFun hx (Classical.arbitrary ι)
  | @fail Γ₁ Γ₂ τ X f hf hnpub ts hnorule =>
    obtain ⟨x, hx⟩ := hres.varRhs _ (List.mem_append_right _ (List.mem_cons_self ..))
    simpa using congrFun hx (Classical.arbitrary ι)

variable [Subsingleton ι] [∀ τ : S.Srt, Infinite (α τ)]

/-- A saturated system has a variable on the right of every constraint: otherwise the right-hand
side is an application, and Imitate, Project or Fail applies. -/
theorem xVarRhs_of_not_xStep (h : ∀ r, ¬ XStep Γ r) : ∀ it ∈ Γ, XItem.VarRhs it := by
  classical
  intro it hit
  cases it with
  | ded X t =>
    obtain ⟨Γ₁, Γ₂, rfl⟩ := List.append_of_mem hit
    cases ht : t (Classical.arbitrary ι) with
    | var x =>
      exact ⟨x, funext fun i => by rw [Subsingleton.elim i (Classical.arbitrary ι), ht]⟩
    | app f hf us =>
      have hshape : t = fun j => Term.app f hf fun i => (fun _ : ι => us i) j := by
        funext j
        rw [Subsingleton.elim j (Classical.arbitrary ι), ht]
      subst hshape
      by_cases hpub : Kinds.Pub f
      · obtain ⟨Xs, hXs, hXsnd⟩ := exists_fresh_family (fun i => S.argSort f i)
          (xVars_finite (Γ₁ ++ XItem.ded X (fun _ => Term.app f hf fun i => us i) :: Γ₂))
        exact absurd (XStep.imitate hf hpub Xs (fun i _ => us i) hXs hXsnd) (h _)
      · by_cases hrule : ∃ (M : Term S α _) (t' : Val S α ι _) (μ : Subst S α α)
            (xs : List (Sigma α)),
            XRule (Γ₁ ++ XItem.ded X (fun _ => Term.app f hf fun i => us i) :: Γ₂) M t' ∧
              XRecipeOpen Γ₁ M ∧ (⟨_, X⟩ : Sigma α) ∉ M.varFinset ∧
                Val.vars t' ⊆ xCovered Γ₁ ∧
                FoOk μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ∧
                (∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = .var p.2) ∧
                (∀ p ∈ xs, p ∈ Val.vars t' ∪
                  Val.vars (fun _ => Term.app f hf fun i => us i : Val S α ι _)) ∧
                xs.Nodup ∧
                (∀ p ∈ xs, p ∉ xIntro (Γ₁ ++
                  XItem.ded X (fun _ => Term.app f hf fun i => us i) :: Γ₂)) ∧
                (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧
                  q ∉ xSolved (Γ₁ ++
                    XItem.ded X (fun _ => Term.app f hf fun i => us i) :: Γ₂)) ∧
                (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ Val.vars t' ∪
                  Val.vars (fun _ => Term.app f hf fun i => us i : Val S α ι _)) ∧
                (∀ i : ι, Mgu μ [(⟨_, t' i, Term.app f hf fun k => us k⟩ : Rule S α)]) ∧
                Val.isubst (diag μ) t'
                  = Val.isubst (diag μ) fun _ => Term.app f hf fun i => us i
        · obtain ⟨M, t', μ, xs, hr, hleg, hX, hcovt, hμ, hsupp, hxs, hnd, hfresh, himg, hvars,
            hmgu, hunif⟩ := hrule
          exact absurd (XStep.project hf (fun i _ => us i) hr hleg hX hcovt hunif hμ hsupp hxs hnd
            hfresh himg hvars hmgu) (h _)
        · refine absurd (XStep.fail hf hpub (fun i _ => us i)
            fun M t' hr hleg hX hcovt μ xs hμ hsupp hxs hnd hfresh himg hvars hmgu hu => ?_)
            (h _)
          exact hrule ⟨M, t', μ, xs, hr, hleg, hX, hcovt, hμ, hsupp, hxs, hnd, hfresh, himg,
            hvars, hmgu, hu⟩
  | _ => trivial

/-- And its constraints cover disjoint variables: otherwise Coalesce applies. -/
theorem xDisj_of_not_xStep (hwf : XSysWF Γ) (h : ∀ r, ¬ XStep Γ r) :
    ∀ (Γ₁ Γ₂ Γ₃ : XSystem S α ι) (it it' : XItem S α ι),
      Γ = Γ₁ ++ it :: (Γ₂ ++ it' :: Γ₃) → Disjoint (XItem.covered it) (XItem.covered it') := by
  intro Γ₁ Γ₂ Γ₃ it it' hdec
  have hvar := xVarRhs_of_not_xStep h
  have hmem : it ∈ Γ := by
    rw [hdec]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  have hmem' : it' ∈ Γ := by
    rw [hdec]
    exact List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..)))
  rw [Set.disjoint_left]
  intro p hp hp'
  cases it with
  | ded X t =>
    cases it' with
    | ded X' t' =>
      obtain ⟨x, rfl⟩ := hvar _ hmem
      obtain ⟨x', rfl⟩ := hvar _ hmem'
      have hx : p = (⟨_, x⟩ : Sigma α) := by
        simp only [XItem.covered, Val.vars, Set.mem_iUnion, Term.varFinset_var,
          Finset.coe_singleton, Set.mem_singleton_iff, exists_const] at hp
        exact hp
      have hx' : p = (⟨_, x'⟩ : Sigma α) := by
        simp only [XItem.covered, Val.vars, Set.mem_iUnion, Term.varFinset_var,
          Finset.coe_singleton, Set.mem_singleton_iff, exists_const] at hp'
        exact hp'
      have hxx : (⟨_, x⟩ : Sigma α) = ⟨_, x'⟩ := hx.symm.trans hx'
      obtain ⟨rfl, hxv⟩ := Sigma.mk.injEq .. ▸ hxx
      have hx'' : x = x' := by simpa using hxv
      subst hx''
      have hne : (⟨_, X⟩ : Sigma α) ≠ ⟨_, X'⟩ := fun hc =>
        hwf.bound_ne hdec (p := ⟨_, X⟩) rfl (by rw [XItem.bound, ← hc])
      rw [hdec] at h
      exact h _ (XStep.coalesce hne)
    | _ => simp [XItem.covered] at hp'
  | _ => simp [XItem.covered] at hp

/-- **`lem:preres_sat`**: a system is pre-resolved exactly when no pre-resolution rule applies. -/
theorem xPreResolved_iff (hwf : XSysWF Γ) : XPreResolved Γ ↔ ∀ r, ¬ XStep Γ r :=
  ⟨fun hres _ hstep => not_xStep_of_preResolved hres hstep,
    fun h => ⟨xVarRhs_of_not_xStep h, xDisj_of_not_xStep hwf h⟩⟩

end PreResSat

/-! ## The canonical assignment -/

section Canon

variable [DecidableEq (Sigma α)]

/-- A one-point update of a substitution, as `updSubst` is of an assignment of values. -/
def updT (rc : Subst S α α) {τ₀ : S.Srt} (X : α τ₀) (M : Term S α τ₀) :
    Subst S α α := fun τ y =>
  if h : (⟨τ, y⟩ : Sigma α) = ⟨τ₀, X⟩ then
    cast (congrArg (Term S α) (congrArg Sigma.fst h).symm) M
  else rc τ y

@[simp] theorem updT_self (rc : Subst S α α) {τ₀ : S.Srt} (X : α τ₀) (M : Term S α τ₀) :
    updT rc X M τ₀ X = M := by simp [updT]

theorem updT_of_ne (rc : Subst S α α) {τ₀ τ : S.Srt} (X : α τ₀) (M : Term S α τ₀) (y : α τ)
    (h : (⟨τ, y⟩ : Sigma α) ≠ ⟨τ₀, X⟩) : updT rc X M τ y = rc τ y := by simp [updT, h]

/-- One step of the assignment: a record of `σ` gives the variable it resolves the value it
records, every other item changes nothing. -/
def canonStep (q : (Subst S α α) × (∀ τ : S.Srt, α τ → Val S α ι τ))
    (it : XItem S α ι) : (Subst S α α) × (∀ τ : S.Srt, α τ → Val S α ι τ) :=
  match it with
  | .solFo x t => (q.1, updSubst q.2 x (Val.isubst q.2 t))
  | .solSo X M => (updT q.1 X (M.subst q.1), q.2)
  | _ => q

/-- The assignment of §4.1.1's proof, read along the system: the records of `σ` give the variables
they resolve the values they record, and every other variable keeps the value it starts with — its
own fresh constant. -/
def canonFrom (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (Δ : XSystem S α ι) : (Subst S α α) × (∀ τ : S.Srt, α τ → Val S α ι τ) :=
  Δ.foldl canonStep (rc, lv)

@[simp] theorem canonFrom_nil (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    canonFrom rc lv ([] : XSystem S α ι) = (rc, lv) := rfl

@[simp] theorem canonFrom_append (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (Δ : XSystem S α ι) (it : XItem S α ι) :
    canonFrom rc lv (Δ ++ [it]) = canonStep (canonFrom rc lv Δ) it := by
  simp [canonFrom]

/-- A step changes the value of a variable only if a record of `σ` resolves it. -/
theorem canonStep_lv_of_ne {q : (Subst S α α) × (∀ τ : S.Srt, α τ → Val S α ι τ)}
    {it : XItem S α ι} {τ : S.Srt} {x : α τ}
    (hne : ∀ p, XItem.solvedFo it = some p → p ≠ ⟨τ, x⟩) :
    (canonStep q it).2 τ x = q.2 τ x := by
  cases it with
  | solFo y t =>
    have h1 : (⟨_, y⟩ : Sigma α) ≠ ⟨τ, x⟩ := hne _ rfl
    exact updSubst_of_ne _ _ _ _ (Ne.symm h1)
  | _ => rfl

/-- And a step changes the recipe of a variable only if a record of `σ` resolves it. -/
theorem canonStep_rc_of_ne {q : (Subst S α α) × (∀ τ : S.Srt, α τ → Val S α ι τ)}
    {it : XItem S α ι} {τ : S.Srt} {X : α τ}
    (hne : ∀ p, XItem.solvedSo it = some p → p ≠ ⟨τ, X⟩) :
    (canonStep q it).1 τ X = q.1 τ X := by
  cases it with
  | solSo Y M =>
    have h1 : (⟨_, Y⟩ : Sigma α) ≠ ⟨τ, X⟩ := hne _ rfl
    exact updT_of_ne _ _ _ _ (Ne.symm h1)
  | _ => rfl

@[simp] theorem canonStep_solFo_snd (q : (Subst S α α) × (∀ τ : S.Srt, α τ → Val S α ι τ))
    {τ : S.Srt} (x : α τ) (t : Val S α ι τ) :
    (canonStep q (XItem.solFo x t)).2 = updSubst q.2 x (Val.isubst q.2 t) := rfl

@[simp] theorem canonStep_solSo_fst (q : (Subst S α α) × (∀ τ : S.Srt, α τ → Val S α ι τ))
    {τ : S.Srt} (X : α τ) (M : Term S α τ) :
    (canonStep q (XItem.solSo X M)).1 = updT q.1 X (M.subst q.1) := rfl

theorem canonFrom_lv_of_not_mem {τ : S.Srt} {x : α τ} :
    ∀ {Δ : XSystem S α ι} {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ},
      (⟨τ, x⟩ : Sigma α) ∉ xSolvedFo Δ → (canonFrom rc lv Δ).2 τ x = lv τ x
  | [], _, _, _ => rfl
  | it :: rest, rc, lv, hx => by
    have hstep : canonFrom rc lv (it :: rest) = canonFrom (canonStep (rc, lv) it).1
        (canonStep (rc, lv) it).2 rest := by
      simp [canonFrom, List.foldl_cons]
    rw [hstep, canonFrom_lv_of_not_mem (fun hc => hx (by
      obtain ⟨it', hit', hs⟩ := List.mem_map.mp hc
      exact List.mem_map.mpr ⟨it', List.mem_cons_of_mem _ hit', hs⟩))]
    exact canonStep_lv_of_ne fun p hp hpx => hx (List.mem_map.mpr ⟨it, List.mem_cons_self .., by
      rw [hp, hpx]⟩)

theorem canonFrom_rc_of_not_mem {τ : S.Srt} {X : α τ} :
    ∀ {Δ : XSystem S α ι} {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ},
      (⟨τ, X⟩ : Sigma α) ∉ xSolvedSo Δ → (canonFrom rc lv Δ).1 τ X = rc τ X
  | [], _, _, _ => rfl
  | it :: rest, rc, lv, hX => by
    have hstep : canonFrom rc lv (it :: rest) = canonFrom (canonStep (rc, lv) it).1
        (canonStep (rc, lv) it).2 rest := by
      simp [canonFrom, List.foldl_cons]
    rw [hstep, canonFrom_rc_of_not_mem (fun hc => hX (by
      obtain ⟨it', hit', hs⟩ := List.mem_map.mp hc
      exact List.mem_map.mpr ⟨it', List.mem_cons_of_mem _ hit', hs⟩))]
    exact canonStep_rc_of_ne fun p hp hpX => hX (List.mem_map.mpr ⟨it, List.mem_cons_self .., by
      rw [hp, hpX]⟩)

end Canon

/-- Two constants of the same symbol are the same term. -/
theorem constTerm_congr {f g : S.Op} (h : f = g) (hf0 : S.arity f = 0) (hg0 : S.arity g = 0)
    {τ : S.Srt} (hfτ : S.resSort f = τ) (hgτ : S.resSort g = τ) :
    (constTerm hf0 hfτ : Term S α τ) = constTerm hg0 hgτ := by
  subst h
  change (Term.app f hfτ fun i => (Fin.cast hf0 i).elim0 : Term S α τ)
    = Term.app f hgτ fun i => (Fin.cast hg0 i).elim0
  exact congrArg (Term.app f hfτ) (funext fun i => (Fin.cast hf0 i).elim0)

/-! ## The data of §4.1.1's construction -/

section Data

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α}

/-- A symbol occurs in an item. -/
def XItem.OccursOp (f : S.Op) : XItem S α ι → Prop
  | .pub _ => False
  | .ded _ t => ∃ i, Occurs f (t i)
  | .eq u v => (∃ i, Occurs f (u i)) ∨ ∃ i, Occurs f (v i)
  | .neq u v => (∃ i, Occurs f (u i)) ∨ ∃ i, Occurs f (v i)
  | .know M t => Occurs f M ∨ ∃ i, Occurs f (t i)
  | .eqn _ M N => Occurs f M ∨ Occurs f N
  | .norm t => ∃ i, Occurs f (t i)
  | .solFo _ t => ∃ i, Occurs f (t i)
  | .solSo _ M => Occurs f M

/-- A symbol occurs in a system. -/
def xOccursOp (f : S.Op) (Γ : XSystem S α ι) : Prop := ∃ it ∈ Γ, XItem.OccursOp f it

/-- **`def:SCE`'s condition on `σ`**: its support meets nothing else the system mentions, so that
`Σσ = Σ` and `σ` is idempotent. -/
structure XSigmaOk (Γ : XSystem S α ι) : Prop where
  /-- No value of the system mentions a resolved variable. -/
  vals : ∀ it ∈ Γ, ∀ p ∈ XItem.valVars it, p ∉ xSolvedFo Γ
  /-- Nor does a recipe. -/
  recipes : ∀ it ∈ Γ, ∀ p ∈ XItem.recipeVars it, p ∉ xSolvedSo Γ
  /-- Nor is a constraint's second-order variable resolved. -/
  deds : ∀ it ∈ Γ, ∀ p, XItem.dedVar it = some p → p ∉ xSolvedSo Γ
  /-- And `σ` is a substitution: one record per variable. -/
  nodup : ∀ (Γ₁ Γ₂ Γ₃ : XSystem S α ι) (it it' : XItem S α ι),
    Γ = Γ₁ ++ it :: (Γ₂ ++ it' :: Γ₃) →
      (∀ p, XItem.solvedFo it = some p → XItem.solvedFo it' ≠ some p) ∧
        ∀ p, XItem.solvedSo it = some p → XItem.solvedSo it' ≠ some p

/-- **The data §4.1.1's construction chooses**: a fresh free public constant for every variable,
the second-order variable of a constraint sharing the constant of the variable it deduces, and a
replacement undoing the substitution on the variables the values mention — which is where the
constants are asked to be pairwise distinct. -/
structure FreshConsts (E : Rules S α) (Γ : XSystem S α ι) where
  /-- The constant of each variable, indexed by its sort so that no cast is needed. -/
  c : ∀ τ : S.Srt, α τ → S.Op
  pub : ∀ (τ : S.Srt) (x : α τ), Kinds.Pub (c τ x)
  arity : ∀ (τ : S.Srt) (x : α τ), S.arity (c τ x) = 0
  sort : ∀ (τ : S.Srt) (x : α τ), S.resSort (c τ x) = τ
  /-- A constraint's second-order variable and the variable it deduces share a constant, so that
  the recipe is that constant and the value it must compute is the same constant. -/
  paired : ∀ {τ : S.Srt} (X x : α τ), XItem.ded X (fun _ => .var x) ∈ Γ → c τ X = c τ x
  /-- The replacement undoing the substitution. -/
  back : ∀ f : S.Op, Option (Term S α (S.resSort f))
  back_free : ∀ f, Replaced back f → FreeSem E f
  back_arity : ∀ f, Replaced back f → S.arity f = 0
  back_notIn : ∀ f, Replaced back f → ¬ xOccursOp f Γ
  back_inv : ∀ (τ : S.Srt) (x : α τ), (⟨τ, x⟩ : Sigma α) ∈ xValVars Γ →
    replaceConsts back (constTerm (arity τ x) (sort τ x)) = .var x
  /-- **And the replacement undoing it on the second-order side**: the thesis' `ρ²`, which
  `prop:syst_resolus`(2) needs. It is *not* `back`: `paired` makes one constant serve both a
  constraint and the variable it deduces, so the two inverses differ on exactly that constant. -/
  backSo : ∀ f : S.Op, Option (Term S α (S.resSort f))
  backSo_free : ∀ f, Replaced backSo f → FreeSem E f
  backSo_arity : ∀ f, Replaced backSo f → S.arity f = 0
  backSo_notIn : ∀ f, Replaced backSo f → ¬ xOccursOp f Γ
  backSo_inv : ∀ (τ : S.Srt) (X : α τ), (⟨τ, X⟩ : Sigma α) ∈ xSoVars Γ →
    replaceConsts backSo (constTerm (arity τ X) (sort τ X)) = .var X

namespace FreshConsts

variable {Γ : XSystem S α ι} (hc : FreshConsts E Γ)

/-- The value the construction gives a variable: its own constant. -/
def lv₀ : ∀ τ : S.Srt, α τ → Val S α ι τ :=
  fun τ x _ => constTerm (hc.arity τ x) (hc.sort τ x)

/-- The recipe it gives a second-order variable: again its own constant, which by `paired` is the
constant of the variable it deduces — *except at a parameter*, which keeps itself. The parameters
are the thesis' constants `𝒲`, which no assignment touches; this encoding has to say so, and
saying it here is what makes the canonical solution a well-formed one (`RcOk`). -/
def rc₀ : Subst S α α := fun τ X =>
  if (⟨τ, X⟩ : Sigma α) ∈ xPars Γ then .var X else constTerm (hc.arity τ X) (hc.sort τ X)

theorem rc₀_of_not_mem {τ : S.Srt} {X : α τ} (h : (⟨τ, X⟩ : Sigma α) ∉ xPars Γ) :
    hc.rc₀ τ X = constTerm (hc.arity τ X) (hc.sort τ X) := by
  classical
  simp [rc₀, h]

theorem rc₀_of_mem {τ : S.Srt} {X : α τ} (h : (⟨τ, X⟩ : Sigma α) ∈ xPars Γ) :
    hc.rc₀ τ X = .var X := by
  classical
  simp [rc₀, h]

theorem isubst_lv₀ {τ : S.Srt} (t : Val S α ι τ) (i : ι) :
    Val.isubst hc.lv₀ t i = (t i).subst fun υ y => constTerm (hc.arity υ y) (hc.sort υ y) := rfl

end FreshConsts

end Data

/-! ## Public constants -/

section Consts

variable [Kinds S]

/-- A public constant is a public term. -/
theorem pubTerm_constTerm {f : S.Op} (h0 : S.arity f = 0) (hpub : Kinds.Pub f) {τ : S.Srt}
    (hτ : S.resSort f = τ) : PubTerm (constTerm h0 hτ : Term S α τ) := fun _ hg =>
  (eq_of_occurs_constTerm h0 hτ hg) ▸ hpub

/-- A public constant computes itself: the attacker can always build it. -/
theorem xDed_constTerm {F : Set (XFact S α ι)} {f : S.Op} (h0 : S.arity f = 0)
    (hpub : Kinds.Pub f) {τ : S.Srt} (hτ : S.resSort f = τ) :
    XDed F (constTerm h0 hτ) (fun _ => constTerm h0 hτ) := by
  have hempty : IsEmpty (Fin (S.arity f)) := by rw [h0]; exact inferInstance
  have h1 : XDed F (.app f hτ fun i => (Fin.cast h0 i).elim0)
      (fun j => .app f hτ fun i => (fun _ : ι => ((Fin.cast h0 i).elim0 : Term S α _)) j) :=
    .app hτ hpub _ _ fun i => hempty.elim i
  exact h1

end Consts

/-! ## The assignment on the system's own terms -/

section Agree

variable {Γ : XSystem S α ι}

/-- Instantiating a value under two assignments that agree on its variables. -/
theorem isubst_congr_of_vars [DecidableEq (Sigma α)]
    {ρ ρ' : ∀ τ : S.Srt, α τ → Val S α ι τ} {τ : S.Srt}
    {t : Val S α ι τ} (h : ∀ p ∈ Val.vars t, ρ p.1 p.2 = ρ' p.1 p.2) :
    Val.isubst ρ t = Val.isubst ρ' t :=
  funext fun i => subst_congr_of_vars fun υ y hy =>
    congrFun (h ⟨υ, y⟩ (Set.mem_iUnion.mpr ⟨i, by simpa using hy⟩)) i

theorem canonFrom_split [DecidableEq (Sigma α)] (rc : Subst S α α)
    (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (Δ Θ : XSystem S α ι) :
    canonFrom rc lv (Δ ++ Θ) = canonFrom (canonFrom rc lv Δ).1 (canonFrom rc lv Δ).2 Θ := by
  simp [canonFrom, List.foldl_append]

theorem xSolvedFo_mono {Δ Θ : XSystem S α ι} (h : Δ ⊆ Θ) : xSolvedFo Δ ⊆ xSolvedFo Θ := by
  intro p hp
  obtain ⟨it, hit, hs⟩ := List.mem_map.mp hp
  exact List.mem_map.mpr ⟨it, h hit, hs⟩

theorem xSolvedSo_mono {Δ Θ : XSystem S α ι} (h : Δ ⊆ Θ) : xSolvedSo Δ ⊆ xSolvedSo Θ := by
  intro p hp
  obtain ⟨it, hit, hs⟩ := List.mem_map.mp hp
  exact List.mem_map.mpr ⟨it, h hit, hs⟩

/-- **The records are read item by item**, so only the items that *are* records matter. -/
theorem xSolvedSo_subset_of_records {Γ Δ : XSystem S α ι}
    (h : ∀ it ∈ Γ, (XItem.solvedSo it).isSome → it ∈ Δ) : xSolvedSo Γ ⊆ xSolvedSo Δ := by
  intro p hp
  obtain ⟨it, hit, he⟩ := List.mem_map.mp hp
  exact List.mem_map.mpr ⟨it, h it hit (by rw [he]; rfl), he⟩

@[simp] theorem xSolvedSo_xSubstSo (ρ : Subst S α α) (Γ : XSystem S α ι) :
    xSolvedSo (xSubstSo ρ Γ) = xSolvedSo Γ := by
  ext p
  simp only [xSolvedSo, Set.mem_ofPred_eq, xSubstSo, List.map_map, List.mem_map,
    Function.comp_apply]
  constructor
  · rintro ⟨it, hit, he⟩
    refine ⟨it, hit, ?_⟩
    cases it <;> simp_all [XItem.solvedSo, XItem.substSo]
  · rintro ⟨it, hit, he⟩
    refine ⟨it, hit, ?_⟩
    cases it <;> simp_all [XItem.solvedSo, XItem.substSo]

@[simp] theorem xSolvedSo_xRecordsFo (xs : List (Sigma α)) (μ : Subst S α α) :
    xSolvedSo (xRecordsFo (ι := ι) xs μ) = ∅ := by
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  obtain ⟨it, hit, he⟩ := List.mem_map.mp h
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp hit
  exact absurd he (by simp [XItem.solvedSo])

/-- **A record is read off one item**, so a record of a concatenation belongs to one side. These
two read `xSolvedSo` positionally, which is what the pre-resolution rules need: each writes its own
record at one place and leaves the rest of the system alone. -/
@[simp] theorem mem_xSolvedSo_append {Δ Θ : XSystem S α ι} {p : Sigma α} :
    p ∈ xSolvedSo (Δ ++ Θ) ↔ p ∈ xSolvedSo Δ ∨ p ∈ xSolvedSo Θ := by
  simp only [xSolvedSo, Set.mem_ofPred_eq, List.map_append, List.mem_append]

@[simp] theorem mem_xSolvedSo_cons {it : XItem S α ι} {Δ : XSystem S α ι} {p : Sigma α} :
    p ∈ xSolvedSo (it :: Δ) ↔ XItem.solvedSo it = some p ∨ p ∈ xSolvedSo Δ := by
  simp only [xSolvedSo, Set.mem_ofPred_eq, List.map_cons, List.mem_cons, eq_comm]

variable [Kinds S] [DecidableEq (Sigma α)] {E : Rules S α}

/-- On a value of the system, the assignment is the substitution of the constants: the records of
`σ` resolve variables the values do not mention. -/
theorem isubst_canonFrom (hσ : XSigmaOk Γ) (hc : FreshConsts E Γ) {it : XItem S α ι}
    (hit : it ∈ Γ) {τ : S.Srt} {t : Val S α ι τ} (ht : Val.vars t ⊆ XItem.valVars it)
    {Δ : XSystem S α ι} (hΔ : Δ ⊆ Γ) :
    Val.isubst (canonFrom hc.rc₀ hc.lv₀ Δ).2 t = Val.isubst hc.lv₀ t :=
  isubst_congr_of_vars fun p hp =>
    canonFrom_lv_of_not_mem fun hmem =>
      hσ.vals it hit p (ht hp) (xSolvedFo_mono hΔ hmem)

/-- And on a recipe of the system it is the substitution of the constants. -/
theorem subst_canonFrom (hσ : XSigmaOk Γ) (hc : FreshConsts E Γ) {it : XItem S α ι}
    (hit : it ∈ Γ) {τ : S.Srt} {M : Term S α τ}
    (hM : ↑M.varFinset ⊆ XItem.recipeVars it) {Δ : XSystem S α ι} (hΔ : Δ ⊆ Γ) :
    M.subst (canonFrom hc.rc₀ hc.lv₀ Δ).1 = M.subst hc.rc₀ :=
  subst_congr_of_vars fun υ y hy =>
    canonFrom_rc_of_not_mem fun hmem =>
      hσ.recipes it hit ⟨υ, y⟩ (hM (by simpa using hy)) (xSolvedSo_mono hΔ hmem)

end Agree

/-- **A parameter is not resolved by `σ`**: a well-formed system binds each variable once, and a
`pub` item and a record of `σ` both bind. -/
theorem XSysWF.not_mem_xSolvedSo [Kinds S] [DecidableEq (Sigma α)] {Γ : XSystem S α ι}
    (h : XSysWF Γ) {p : Sigma α} (hp : p ∈ xPars Γ) : p ∉ xSolvedSo Γ :=
  XSysWF.disjoint_of_bound (fun it q hq => by cases it <;> simp_all [XItem.par, XItem.bound])
    (fun it q hq => by cases it <;> simp_all [XItem.solvedSo, XItem.bound])
    (fun it q q' hq hq' => by cases it <;> simp_all [XItem.par, XItem.solvedSo]) h p hp

/-- **A constraint of a well-formed system is recorded nowhere in it**: its constraint binds it, and
a well-formed system binds each variable once. -/
theorem XSysWF.not_mem_xSolvedSo_of_mem_xDed [Kinds S] [DecidableEq (Sigma α)]
    {Γ : XSystem S α ι} (h : XSysWF Γ) {p : Sigma α}
    (hp : p ∈ xDed Γ) : p ∉ xSolvedSo Γ :=
  XSysWF.disjoint_of_bound (fun it q hq => by cases it <;> simp_all [XItem.dedVar, XItem.bound])
    (fun it q hq => by cases it <;> simp_all [XItem.solvedSo, XItem.bound])
    (fun it q q' hq hq' => by cases it <;> simp_all [XItem.dedVar, XItem.solvedSo]) h p hp

/-! ## `prop:syst_resolus`(1): a resolved system is satisfiable -/

section Main

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {Γ : XSystem S α ι}

/-- No rule mentions a replaced constant: the constants are free, and the rules of `R` contain no
free symbol (the convention of §4.1). -/
theorem back_notIn_rules (hc : FreshConsts E Γ)
    (hRfree : ∀ p ∈ R, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem E f) :
    ∀ p ∈ R, ¬ OccursAny (Replaced hc.back) p.lhs ∧ ¬ OccursAny (Replaced hc.back) p.rhs := by
  intro p hp
  constructor
  · rintro ⟨f, hf, hoc⟩
    exact hRfree p hp f (Or.inl hoc) (hc.back_free f hf)
  · rintro ⟨f, hf, hoc⟩
    exact hRfree p hp f (Or.inr hoc) (hc.back_free f hf)

/-- The constants can be replaced back, on any value of the system. -/
theorem replaceConsts_isubst_lv₀ (hc : FreshConsts E Γ) {it : XItem S α ι} (hit : it ∈ Γ)
    {τ : S.Srt} {t : Val S α ι τ} (ht : Val.vars t ⊆ XItem.valVars it) (i : ι)
    (hoccT : ∀ f, Occurs f (t i) → XItem.OccursOp f it) :
    replaceConsts hc.back ((t i).subst fun υ y =>
      constTerm (hc.arity υ y) (hc.sort υ y)) = t i := by
  refine replaceConsts_subst_inv (fun hocc => ?_) (fun p hp => ?_)
  · obtain ⟨f, hf, hoc⟩ := hocc
    exact hc.back_notIn f hf ⟨it, hit, hoccT f hoc⟩
  · refine hc.back_inv p.1 p.2 (Set.mem_iUnion₂.mpr ⟨it, hit, ?_⟩)
    exact ht (Set.mem_iUnion.mpr ⟨i, by simpa using hp⟩)

variable [Nonempty ι] [∀ τ : S.Srt, Infinite (α τ)]

/-- **The canonical pair of §4.1.1's proof satisfies a resolved system.** Every variable gets its
own fresh free public constant — a record of `σ` giving the variable it resolves the value it
records — and each constraint is met by the constant of the variable it deduces, a public term the
attacker can build. The disequality constraints survive because the constants are free and pairwise
distinct, and the normalisation constraints because no rule mentions them. The pair is named rather
than quantified away, because the second half of the correctness chain reads its recipes. -/
theorem xSatBy_canonFrom
    (hRfree : ∀ p ∈ R, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem E f)
    (hwf : XSysWF Γ) (hσ : XSigmaOk Γ) (hres : XResolved E R Γ) (hc : FreshConsts E Γ) :
    RcOk (canonFrom hc.rc₀ hc.lv₀ Γ).1 Γ ∧
      XSatBy E R false (canonFrom hc.rc₀ hc.lv₀ Γ).1 (canonFrom hc.rc₀ hc.lv₀ Γ).2 Γ := by
  classical
  refine ⟨fun p hp => ?_, XRunsFrom.of_forall fun Θ it Θ' hdec => ?_⟩
  · rw [canonFrom_rc_of_not_mem (hwf.not_mem_xSolvedSo hp), hc.rc₀_of_mem hp]
  subst hdec
  have hit : it ∈ Θ ++ it :: Θ' := List.mem_append_right _ (List.mem_cons_self ..)
  have hΘ : Θ ⊆ Θ ++ it :: Θ' := fun _ h => List.mem_append_left _ h
  cases it with
  | pub w => trivial
  | know M t => trivial
  | eqn Zs M N => trivial
  | eq u v => exact absurd (trivial : XItem.IsEq (XItem.eq u v)) (hres.noEq _ hit)
  | neq u v =>
    intro i hconv
    rw [isubst_canonFrom hσ hc hit (fun _ hp => Set.mem_union_left _ hp) (fun _ h => h),
      isubst_canonFrom hσ hc hit (fun _ hp => Set.mem_union_right _ hp) (fun _ h => h),
      hc.isubst_lv₀, hc.isubst_lv₀] at hconv
    refine hres.neq hit i ?_
    have h1 := conv_replaceConsts hc.back_free hconv
    rwa [replaceConsts_isubst_lv₀ hc hit (fun _ hp => Set.mem_union_left _ hp) i
        (fun f hf => Or.inl ⟨i, hf⟩),
      replaceConsts_isubst_lv₀ hc hit (fun _ hp => Set.mem_union_right _ hp) i
        (fun f hf => Or.inr ⟨i, hf⟩)] at h1
  | norm t =>
    intro i
    rw [isubst_canonFrom hσ hc hit (fun _ h => h) (fun _ h => h), hc.isubst_lv₀]
    exact normal_subst hc.back_arity (back_notIn_rules hc hRfree) (hres.norm hit i)
      (replaceConsts_isubst_lv₀ hc hit (fun _ h => h) i fun f hf => ⟨i, hf⟩)
  | ded X t =>
    obtain ⟨x, rfl⟩ := hres.pre.varRhs _ hit
    have hX : (canonFrom hc.rc₀ hc.lv₀ (Θ ++ XItem.ded X (fun _ => Term.var x) :: Θ')).1 _ X
        = hc.rc₀ _ X := canonFrom_rc_of_not_mem (hσ.deds _ hit _ rfl)
    have hx : (canonFrom hc.rc₀ hc.lv₀ (Θ ++ XItem.ded X (fun _ => Term.var x) :: Θ')).2 _ x
        = hc.lv₀ _ x :=
      canonFrom_lv_of_not_mem (hσ.vals _ hit ⟨_, x⟩ (by
        refine Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, ?_⟩
        simp))
    have hnotpar : (⟨_, X⟩ : Sigma α) ∉ xPars (Θ ++ XItem.ded X (fun _ => Term.var x) :: Θ') :=
      fun hpar => hwf.not_mem_xDed hpar (List.mem_map.mpr ⟨_, hit, rfl⟩)
    have hcst : hc.rc₀ _ X = constTerm (hc.arity _ x) (hc.sort _ x) := by
      rw [hc.rc₀_of_not_mem hnotpar]
      exact constTerm_congr (hc.paired X x hit) _ _ _ _
    have hval : Val.isubst
          (canonFrom hc.rc₀ hc.lv₀ (Θ ++ XItem.ded X (fun _ => Term.var x) :: Θ')).2
          (fun _ => Term.var x)
        = fun _ => constTerm (hc.arity _ x) (hc.sort _ x) := by
      funext i
      rw [Val.isubst, Term.subst_var, hx]
      rfl
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hX, hcst]
      exact pubTerm_constTerm _ (hc.pub _ x) _
    · rw [hX, hcst, varFinset_constTerm]
      simp
    · rw [hX, hcst, hval]
      exact xDed_constTerm _ (hc.pub _ x) _
  | solFo x t =>
    have hnot : (⟨_, x⟩ : Sigma α) ∉ xSolvedFo Θ' := by
      intro hmem
      obtain ⟨it', hit', hs⟩ := List.mem_map.mp hmem
      obtain ⟨Θ₁, Θ₂, hsplit'⟩ := List.append_of_mem hit'
      exact (hσ.nodup Θ Θ₁ Θ₂ (XItem.solFo x t) it' (by rw [hsplit'])).1 ⟨_, x⟩ rfl hs
    have hgoal : (canonFrom hc.rc₀ hc.lv₀ (Θ ++ XItem.solFo x t :: Θ')).2 _ x
        = Val.isubst (canonFrom hc.rc₀ hc.lv₀ (Θ ++ XItem.solFo x t :: Θ')).2 t := by
      have hsplit : canonFrom hc.rc₀ hc.lv₀ (Θ ++ XItem.solFo x t :: Θ')
          = canonFrom (canonStep (canonFrom hc.rc₀ hc.lv₀ Θ) (XItem.solFo x t)).1
              (canonStep (canonFrom hc.rc₀ hc.lv₀ Θ) (XItem.solFo x t)).2 Θ' := by
        rw [canonFrom_split]
        rfl
      rw [isubst_canonFrom hσ hc hit (fun _ h => h) (fun _ h => h)]
      rw [hsplit, canonFrom_lv_of_not_mem hnot, canonStep_solFo_snd, updSubst_self,
        isubst_canonFrom hσ hc hit (fun _ h => h) hΘ]
    exact hgoal
  | solSo X M =>
    have hnot : (⟨_, X⟩ : Sigma α) ∉ xSolvedSo Θ' := by
      intro hmem
      obtain ⟨it', hit', hs⟩ := List.mem_map.mp hmem
      obtain ⟨Θ₁, Θ₂, hsplit'⟩ := List.append_of_mem hit'
      exact (hσ.nodup Θ Θ₁ Θ₂ (XItem.solSo X M) it' (by rw [hsplit'])).2 ⟨_, X⟩ rfl hs
    have hgoal : (canonFrom hc.rc₀ hc.lv₀ (Θ ++ XItem.solSo X M :: Θ')).1 _ X
        = M.subst (canonFrom hc.rc₀ hc.lv₀ (Θ ++ XItem.solSo X M :: Θ')).1 := by
      have hsplit : canonFrom hc.rc₀ hc.lv₀ (Θ ++ XItem.solSo X M :: Θ')
          = canonFrom (canonStep (canonFrom hc.rc₀ hc.lv₀ Θ) (XItem.solSo X M)).1
              (canonStep (canonFrom hc.rc₀ hc.lv₀ Θ) (XItem.solSo X M)).2 Θ' := by
        rw [canonFrom_split]
        rfl
      rw [subst_canonFrom hσ hc hit (fun _ h => h) (fun _ h => h)]
      rw [hsplit, canonFrom_rc_of_not_mem hnot, canonStep_solSo_fst, updT_self,
        subst_canonFrom hσ hc hit (fun _ h => h) hΘ]
    exact hgoal

/-- **`prop:syst_resolus`(1): a resolved system is satisfiable.** -/
theorem xSatisfiable_of_resolved {Y : Set (Sigma α)}
    (hRfree : ∀ p ∈ R, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem E f)
    (hwf : XSysWF Γ) (hσ : XSigmaOk Γ) (hres : XResolved E R Γ) (hc : FreshConsts E Γ) :
    XSatisfiable E R Y Γ :=
  (xSatisfiable_iff E R Y Γ).mpr
    ⟨_, _, (xSatBy_canonFrom hRfree hwf hσ hres hc).1,
      (xSatBy_canonFrom hRfree hwf hσ hres hc).2⟩

end Main

/-! ## The records a system keeps -/

section Solved

theorem bound_of_solvedVar {it : XItem S α ι} {p : Sigma α} (h : XItem.solvedVar it = some p) :
    XItem.bound it = some p := by cases it <;> simp_all [XItem.solvedVar, XItem.bound]

/-- **What a system records as resolved it introduces.** -/
theorem xSolved_subset_xIntro (Γ : XSystem S α ι) : xSolved Γ ⊆ xIntro Γ := fun p hp => by
  obtain ⟨it, hit, hs⟩ := List.mem_map.mp hp
  exact mem_xIntro_of_mem hit (XItem.mem_intro_of_bound (bound_of_solvedVar hs))

theorem solvedVar_substSo (ρ : Subst S α α) (it : XItem S α ι) :
    XItem.solvedVar (XItem.substSo ρ it) = XItem.solvedVar it := by cases it <;> rfl

@[simp] theorem xSolved_substSo (ρ : Subst S α α) (Γ : XSystem S α ι) :
    xSolved (xSubstSo ρ Γ) = xSolved Γ := by
  ext p
  simp only [xSolved, Set.mem_ofPred_eq, xSubstSo, List.map_map, Function.comp_def,
    solvedVar_substSo]

/-- And the record `Project` would write is the variable the constraint it resolves introduced. -/
theorem xSolved_replace_subset_xIntro {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ}
    {M : Term S α τ} {t : Val S α ι τ} :
    xSolved (Γ₁ ++ XItem.solSo X M :: Γ₂) ⊆ xIntro (Γ₁ ++ XItem.ded X t :: Γ₂) := by
  intro p hp
  obtain ⟨it, hit, hs⟩ := List.mem_map.mp hp
  rcases List.mem_append.mp hit with h | h
  · exact mem_xIntro_of_mem (List.mem_append_left _ h)
      (XItem.mem_intro_of_bound (bound_of_solvedVar hs))
  · rcases List.mem_cons.mp h with rfl | h
    · rw [XItem.solvedVar, Option.some.injEq] at hs
      subst hs
      exact mem_xIntro_of_mem (List.mem_append_right _ (List.mem_cons_self ..))
        (XItem.mem_intro_of_bound (rfl : XItem.bound (XItem.ded X t) = some ⟨τ, X⟩))
    · exact mem_xIntro_of_mem (List.mem_append_right _ (List.mem_cons_of_mem _ h))
        (XItem.mem_intro_of_bound (bound_of_solvedVar hs))

end Solved

/-! ## What a satisfied system still owes to be resolved -/

/-- A disequation an assignment satisfies holds outright, conversion being stable under
substitution. -/
theorem neqv_of_isubst {E : Rules S α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {τ : S.Srt}
    {u v : Val S α ι τ} (h : Val.Neqv E (Val.isubst lv u) (Val.isubst lv v)) : Val.Neqv E u v :=
  fun i hc => h i (conv_subst hc _)

/-- And a term whose instance is normal is normal, reduction being stable under substitution. -/
theorem normal_of_isubst {R : Rules S α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {τ : S.Srt}
    {t : Val S α ι τ} (h : ∀ i, Normal R ((Val.isubst lv t) i)) (i : ι) : Normal R (t i) :=
  fun _u hu => h i _ (hu.subst _)

section Open

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **A system a phase is due at**: pre-resolved, the values it marks normal in `R`-normal form, and
yet not resolved. Completeness builds its derivations one phase at a time from such systems only,
stopping at the first resolved one (`exists_resolved_of_phase`), and the derivations it hands over
(`XStdEnum`, the literal chains of `Compute/Prune.lean`) record it at every phase: the search stops
at every system passing the resolvedness test, so a derivation it is to follow must not continue
past one. The normality clause is what lets the record travel to a system subsuming the phase's
start (`XOpen.of_subsumes`): the poorer twin has fewer normality conditions, and if it were resolved
the richer one would be too, its remaining conditions holding by this clause. -/
structure XOpen (E R : Rules S α) (Γ : XSystem S α ι) : Prop where
  /-- Pre-resolved. -/
  pre : XPreResolved Γ
  /-- Every disequality holds outright (in `E`). -/
  neq : ∀ {τ : S.Srt} {u v : Val S α ι τ}, XItem.neq u v ∈ Γ → Val.Neqv E u v
  /-- Every value it marks normal is in `R`-normal form. -/
  norm : ∀ {τ : S.Srt} {t : Val S α ι τ}, XItem.norm t ∈ Γ → ∀ i, Normal R (t i)
  /-- There exists a first-order assignment satisfying every equality and disequality in `E`. -/
  eqSat : ∃ lv : ∀ τ : S.Srt, α τ → Val S α ι τ,
    (∀ {τ : S.Srt} {u v : Val S α ι τ}, XItem.eq u v ∈ Γ →
      Val.Eqv E (Val.isubst lv u) (Val.isubst lv v)) ∧
    (∀ {τ : S.Srt} {u v : Val S α ι τ}, XItem.neq u v ∈ Γ →
      Val.Neqv E (Val.isubst lv u) (Val.isubst lv v))
  /-- There exists a strong solution `(rc, lv)` of `Γ` with `RcOk rc Γ`. -/
  sat : ∃ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ),
    RcOk rc Γ ∧ XSatBy E R false rc lv Γ
  /-- And it is not resolved. -/
  notRes : ¬ XResolved E R Γ

/-- **A satisfied pre-resolved system that is not resolved is open**: a disequality or normality
condition it carries holds at the solution, hence outright. -/
theorem xOpen_of_satBy {E R : Rules S α} {Γ : XSystem S α ι} (hpre : XPreResolved Γ)
    {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) (hnot : ¬ XResolved E R Γ) : XOpen E R Γ :=
  ⟨hpre, fun hit => by
    obtain ⟨Θ, Θ', hdec⟩ := List.append_of_mem hit
    exact neqv_of_isubst (hsat.ok_of_eq hdec),
   fun hit i => by
    obtain ⟨Θ, Θ', hdec⟩ := List.append_of_mem hit
    have hok : ∀ i, Normal R ((Val.isubst lv _) i) := hsat.ok_of_eq hdec
    exact normal_of_isubst hok i,
   ⟨lv,
    fun hit => by obtain ⟨Θ, Θ', hdec⟩ := List.append_of_mem hit; exact hsat.ok_of_eq hdec,
    fun hit => by obtain ⟨Θ, Θ', hdec⟩ := List.append_of_mem hit; exact hsat.ok_of_eq hdec⟩,
   ⟨rc, lv, hrc, hsat⟩,
   hnot⟩

end Open

section NotResolved

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

omit [Kinds S] [DecidableEq (Sigma α)] in
/-- A system containing an equality constraint splits at its **leftmost** one. -/
theorem exists_first_eq_of_mem : ∀ {Γ : XSystem S α ι}, (∃ it ∈ Γ, XItem.IsEq it) →
    ∃ (Γ₁ Γ₂ : XSystem S α ι) (τ : S.Srt) (u v : Val S α ι τ),
      Γ = Γ₁ ++ XItem.eq u v :: Γ₂ ∧ ∀ jt ∈ Γ₁, ¬ XItem.IsEq jt
  | [], ⟨_, h, _⟩ => absurd h List.not_mem_nil
  | it :: rest, ⟨jt, hjt, hjeq⟩ => by
    cases it with
    | eq u v => exact ⟨[], rest, _, u, v, rfl, fun _ h => absurd h List.not_mem_nil⟩
    | _ =>
      have hrest : ∃ kt ∈ rest, XItem.IsEq kt := by
        rcases List.mem_cons.mp hjt with rfl | hmem
        · exact absurd hjeq (by simp [XItem.IsEq])
        · exact ⟨jt, hmem, hjeq⟩
      obtain ⟨Γ₁, Γ₂, τ, u, v, rfl, hno⟩ := exists_first_eq_of_mem hrest
      refine ⟨_ :: Γ₁, Γ₂, τ, u, v, rfl, fun kt hkt => ?_⟩
      rcases List.mem_cons.mp hkt with rfl | hkt
      · simp [XItem.IsEq]
      · exact hno kt hkt

/-- **A satisfied pre-resolved system that is not resolved has a leftmost equality constraint.** Of
`def:syst_particuliers`'s three further conditions, two are met by the items themselves as soon as
the assignment meets them — conversion and reduction are both stable under substitution — so what a
solution leaves open is exactly `𝒞`'s equations. This is the entry point of `lem:comp_prio`'s second
case, where `Constrain` is the rule that runs. -/
theorem exists_eq_of_not_resolved {Γ : XSystem S α ι} (hpre : XPreResolved Γ)
    (hsat : XSatBy E R false rc lv Γ) (hres : ¬ XResolved E R Γ) :
    ∃ (Γ₁ Γ₂ : XSystem S α ι) (τ : S.Srt) (u v : Val S α ι τ),
      Γ = Γ₁ ++ XItem.eq u v :: Γ₂ ∧ ∀ jt ∈ Γ₁, ¬ XItem.IsEq jt := by
  have hc : ∃ it ∈ Γ, XItem.IsEq it := by
    by_contra hc
    refine hres ⟨hpre, fun it hit h => hc ⟨it, hit, h⟩, ?_, ?_⟩
    · intro τ u v hmem
      obtain ⟨Θ, Θ', hsplit⟩ := List.append_of_mem hmem
      exact neqv_of_isubst (hsat.ok_of_eq hsplit)
    · intro τ t hmem
      obtain ⟨Θ, Θ', hsplit⟩ := List.append_of_mem hmem
      exact normal_of_isubst (hsat.ok_of_eq hsplit)
  exact exists_first_eq_of_mem hc

end NotResolved

end Procedure
