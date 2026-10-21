import Procedure.Vnps

/-!
# §4.3.5's last two statements: the rules and the equations a standard derivation generates

`prop:total_strat_regles` and `prop:total_strat_equations` say what the environment rules and the
equations of a system reached by a standard derivation look like: each of them is *totally
stratified* — it needs a parameter published later than the constraint of any of its variables —
unless it is the one the last `Context` or `Relate` step has just created and the system is not
pre-resolved yet. §4.4's measure and §4.5's termination both rest on this.

The thesis' proof has two halves. One is bookkeeping: the condition survives every rule, because the
recipes only ever get substituted by images legal at each variable's own arity. The other is the
`Context-1` case, where the rule the step *adds* is not totally stratified until the pre-resolution
phase that follows has finished — and that is where `cor:appl_context` is used.

These are `prop:total_strat_regles` and `prop:total_strat_equations`.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## Totally stratified recipes

The definition the two `prop:total_strat_*` are about: a recipe is *totally stratified* when it
needs a parameter published later than the constraint of any of its variables. On such recipes the
stratification pre-order is total — `M ⪯ N` is then just `maxpar(M) ≤ maxpar(N)` — which is what
§4.4's measure rests on. And the condition survives the substitutions the rules apply: that is the
first line of the thesis' proof of `prop:total_strat_regles`, and the arithmetic behind it is the
same two-system reading of a step's record as `lem:vnps`'s. -/

section TotStrat

variable [DecidableEq (Sigma α)]

/-- **Totally stratified** (`def:reachable`): every variable the recipe mentions has the arity of
its constraint below the parameters the recipe needs. The thesis writes this `maxar(M) < maxpar(M)`,
which says the same thing whenever `M` has a variable at all — but a *closed* recipe has to qualify
too, since `Context-1` may derive one. -/
def XTotStrat (Γ : XSystem S α ι) {τ : S.Srt} (M : Term S α τ) : Prop :=
  M.varFinset = ∅ ∨ maxar Γ M < maxpar Γ M

/-- **The condition, variable by variable**, which is how every proof reads it. -/
theorem xTotStrat_iff {Γ : XSystem S α ι} {τ : S.Srt} {M : Term S α τ} :
    XTotStrat Γ M ↔ ∀ p ∈ M.varFinset, dedLevel Γ p < maxpar Γ M := by
  constructor
  · rintro (hemp | hlt) p hp
    · rw [hemp] at hp
      exact absurd hp (Finset.notMem_empty p)
    · exact lt_of_le_of_lt (dedLevel_le_maxar hp) hlt
  · intro h
    by_cases hemp : M.varFinset = ∅
    · exact Or.inl hemp
    · refine Or.inr ?_
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hpos : 0 < maxpar Γ M := lt_of_le_of_lt (Nat.zero_le _) (h p hp)
      rw [maxar]
      exact (Finset.sup_lt_iff hpos).mpr h

theorem dedLevel_lt_of_totStrat {Γ : XSystem S α ι} {τ : S.Srt} {M : Term S α τ}
    (h : XTotStrat Γ M) {p : Sigma α} (hp : p ∈ M.varFinset) : dedLevel Γ p < maxpar Γ M :=
  xTotStrat_iff.mp h p hp

theorem xTotStrat_of_forall {Γ : XSystem S α ι} {τ : S.Srt} {M : Term S α τ}
    (h : ∀ p ∈ M.varFinset, dedLevel Γ p < maxpar Γ M) : XTotStrat Γ M := xTotStrat_iff.mpr h

theorem xTotStrat_of_closed {Γ : XSystem S α ι} {τ : S.Srt} {M : Term S α τ}
    (h : M.varFinset = ∅) : XTotStrat Γ M := Or.inl h

/-- The condition read on an item: the environment rules are the `pub` and `know` items, the recipe
of a `pub` item being the parameter it publishes. -/
def XItem.TotStratOk (Γ : XSystem S α ι) : XItem S α ι → Prop
  | .know M _ => XTotStrat Γ M
  | _ => True

/-- **Every environment rule of the system is totally stratified**: condition (i) of
`prop:total_strat_regles`, read on the whole system. -/
def XTotStratSys (Γ : XSystem S α ι) : Prop := ∀ it ∈ Γ, XItem.TotStratOk Γ it

/-- The recipe an item offers, when it is the one kind of item a `Context-1` step adds. -/
def XItem.knowRecipe : XItem S α ι → Option ((τ : S.Srt) × Term S α τ)
  | .know (τ := τ) M _ => some ⟨τ, M⟩
  | _ => none

/-- **Every environment rule but one is totally stratified**: `prop:total_strat_regles`'s conclusion
while the rule the last `Context-1` step created is still in flight. It is named by its recipe,
which is all the condition reads of it. -/
def XTotStratBut (Γ : XSystem S α ι) (e : Option ((τ : S.Srt) × Term S α τ)) : Prop :=
  ∀ it ∈ Γ, XItem.knowRecipe it ≠ e → XItem.TotStratOk Γ it

/-- **Fewer items to stratify**: whatever is excused, a system all of whose rules are totally
stratified satisfies the excused form. -/
theorem XTotStratSys.but {Γ : XSystem S α ι} {e : Option ((τ : S.Srt) × Term S α τ)}
    (htot : XTotStratSys Γ) : XTotStratBut Γ e := fun it hit _ => htot it hit

/-- **A totally stratified equation** (`prop:total_strat_equations`(i)): every variable the equation
does not bind has the arity of its constraint below the parameters the two recipes need. Read as the
thesis reads it — a `∀` over the variables, so an equation between closed recipes qualifies. -/
def XTotStratEqn (Γ : XSystem S α ι) (Zs : List (Sigma α)) {τ : S.Srt} (M N : Term S α τ) : Prop :=
  ∀ p ∈ M.varFinset ∪ N.varFinset, p ∉ Zs → dedLevel Γ p < max (maxpar Γ M) (maxpar Γ N)

/-- The condition read on an item: only the equations have anything to satisfy. -/
def XItem.TotStratEqnOk (Γ : XSystem S α ι) : XItem S α ι → Prop
  | .eqn Zs M N => XTotStratEqn Γ Zs M N
  | _ => True

/-- The data an equation carries, by which `prop:total_strat_equations`'s exception is named. -/
def XItem.eqnData : XItem S α ι → Option ((τ : S.Srt) × List (Sigma α) × Term S α τ × Term S α τ)
  | .eqn (τ := τ) Zs M N => some ⟨τ, Zs, M, N⟩
  | _ => none

/-- That data with the recipes substituted, which is how the exception travels. -/
def eqnDataSubst (ρ : Subst S α α) (q : (τ : S.Srt) × List (Sigma α) × Term S α τ × Term S α τ) :
    (τ : S.Srt) × List (Sigma α) × Term S α τ × Term S α τ :=
  ⟨q.1, q.2.1, (q.2.2.1).subst ρ, (q.2.2.2).subst ρ⟩

/-- **Every equation but one is totally stratified**: `prop:total_strat_equations`'s conclusion
while the equation the last `Context` or `Relate` step created is still in flight. -/
def XTotStratEqnsBut (Γ : XSystem S α ι)
    (e : Option ((τ : S.Srt) × List (Sigma α) × Term S α τ × Term S α τ)) : Prop :=
  ∀ it ∈ Γ, XItem.eqnData it ≠ e → XItem.TotStratEqnOk Γ it

/-- Every equation of the system, with none excused. -/
def XTotStratEqns (Γ : XSystem S α ι) : Prop := ∀ it ∈ Γ, XItem.TotStratEqnOk Γ it

theorem xTotStratEqnsBut_of_eqns (h : XTotStratEqns Γ)
    {e : Option ((τ : S.Srt) × List (Sigma α) × Term S α τ × Term S α τ)} :
    XTotStratEqnsBut Γ e := fun it hit _ => h it hit

/-- **On a totally stratified recipe the pre-order is the comparison of the parameter levels**, so
`⪯` is total there. -/
theorem xPrec_iff_of_totStrat {Γ : XSystem S α ι} {τ τ' : S.Srt} {M : Term S α τ}
    {N : Term S α τ'} (hM : XTotStrat Γ M) :
    XPrec Γ M N ↔ maxpar Γ M ≤ maxpar Γ N := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun p hp => Or.inr ?_⟩⟩
  have h1 := dedLevel_lt_of_totStrat hM hp
  omega

/-! ### The bridge to positional legality, for an *open* recipe

`subset_xPars_iff_maxpar_le` reads `maxpar(M) ≤ ar(X)` positionally for a **closed** recipe: its
variables are parameters, and a parameter of level at most `nPars Γ₁` is published in `Γ₁`. An open
recipe also names constraint variables, and for those the bound that places them in `Γ₁` is the one
total stratification supplies: `dedLevel(Y) < maxpar(M)`. Together they say that a totally
stratified recipe of `maxpar` at most `nPars Γ₁` is legal *at that position* — the step the thesis
takes in one line in `lem:comp_fail`, "par bonne formation de λ, et comme `M` est totalement
stratifié". -/

/-- **A totally stratified recipe that needs only the prefix's parameters lives on the prefix's
variables.** -/
theorem subset_vars_of_totStrat {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M : Term S α τ}
    (hM : ↑M.varFinset ⊆ xPars (Γ₁ ++ Γ₂) ∪ xDed (Γ₁ ++ Γ₂)) (hstrat : XTotStrat (Γ₁ ++ Γ₂) M)
    (hle : maxpar (Γ₁ ++ Γ₂) M ≤ nPars Γ₁) : ↑M.varFinset ⊆ xPars Γ₁ ∪ xDed Γ₁ := by
  intro q hq
  have hq' : q ∈ M.varFinset := Finset.mem_coe.mp hq
  rcases hM hq with hpar | hded
  · by_cases hmem : q ∈ xPars Γ₁
    · exact Or.inl hmem
    · have h1 := nPars_lt_parLevel_of_not_mem Γ₁ Γ₂ q hmem hpar
      have h2 : parLevel (Γ₁ ++ Γ₂) q ≤ maxpar (Γ₁ ++ Γ₂) M := parLevel_le_maxpar hq'
      omega
  · by_cases hmem : q ∈ xDed Γ₁
    · exact Or.inr hmem
    · have h1 := nPars_le_dedLevel_of_not_mem Γ₁ Γ₂ q hmem hded
      have h2 : dedLevel (Γ₁ ++ Γ₂) q < maxpar (Γ₁ ++ Γ₂) M := dedLevel_lt_of_totStrat hstrat hq'
      omega

/-- **And so it is a recipe at that position** — the form the rules ask for. -/
theorem recipeIn_of_totStrat [Kinds S] {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M : Term S α τ}
    (hM : RecipeIn (xPars (Γ₁ ++ Γ₂) ∪ xDed (Γ₁ ++ Γ₂)) M) (hstrat : XTotStrat (Γ₁ ++ Γ₂) M)
    (hle : maxpar (Γ₁ ++ Γ₂) M ≤ nPars Γ₁) : RecipeIn (xPars Γ₁ ∪ xDed Γ₁) M :=
  ⟨hM.1, subset_vars_of_totStrat hM.2 hstrat hle⟩

/-! ### Arities through a context over holes

The recipe a `Context` rule offers is a public context instantiated at its holes, and the holes
carry terms, which have no decidable equality — so there is no `varFinset` to sum over. What the
`Context-1` case below needs of such a recipe is two one-sided readings: no hole's image needs more
parameters than the whole, and a bound on every hole's image bounds the whole. -/

/-- **A hole's image needs no more parameters than the instantiated context.** -/
theorem maxpar_le_subst_of_holeIn {β : S.Srt → Type} {θ : Subst S β α} {q : Sigma β} :
    ∀ {τ : S.Srt} {M : Term S β τ}, HoleIn q M → maxpar Γ (θ q.1 q.2) ≤ maxpar Γ (M.subst θ)
  | _, .var x, h => by
    rw [holeIn_var] at h
    subst h
    exact le_of_eq rfl
  | _, .app f hf Ms, h => by
    obtain ⟨i, hi⟩ := (holeIn_app f hf Ms).mp h
    refine le_trans (maxpar_le_subst_of_holeIn hi) ?_
    rw [Term.subst_app, maxpar_app]
    exact Finset.le_sup (f := fun j => maxpar Γ ((Ms j).subst θ)) (Finset.mem_univ i)

/-- **And a bound on every hole's image bounds the instantiated context** — a context with no hole
being ground, which is where the bound has to be positive. -/
theorem maxar_subst_lt_of_holes {β : S.Srt → Type} {θ : Subst S β α} {B : ℕ} (hB : 0 < B) :
    ∀ {τ : S.Srt} (M : Term S β τ), (∀ q : Sigma β, HoleIn q M → maxar Γ (θ q.1 q.2) < B) →
      maxar Γ (M.subst θ) < B
  | _, .var x, h => h ⟨_, x⟩ rfl
  | _, .app f hf Ms, h => by
    rw [Term.subst_app, maxar_app, Finset.sup_lt_iff hB]
    exact fun i _ => maxar_subst_lt_of_holes hB (Ms i) fun q hq => h q ⟨i, hq⟩

/-- **A bound on every hole's image bounds the instantiated context.** This is the `≤` reading of
`maxar_subst_lt_of_holes`, and it is the one a cut taken *at* a designated constraint's arity needs:
the fresh second-order variables a `Context` step introduces carry exactly that arity, so the bound
is reached rather than strict. No positivity is asked of it — a context with no hole is ground, and
a ground recipe needs no parameter at all. -/
theorem maxpar_subst_le_of_holes {β : S.Srt → Type} {θ : Subst S β α} {B : ℕ} :
    ∀ {τ : S.Srt} (M : Term S β τ), (∀ q : Sigma β, HoleIn q M → maxpar Γ (θ q.1 q.2) ≤ B) →
      maxpar Γ (M.subst θ) ≤ B
  | _, .var x, h => h ⟨_, x⟩ rfl
  | _, .app f hf Ms, h => by
    rw [Term.subst_app, maxpar_app]
    exact Finset.sup_le fun i _ => maxpar_subst_le_of_holes (Ms i) fun q hq => h q ⟨i, hq⟩

/-- The same for the arities of the second-order variables the instantiated context mentions. -/
theorem maxar_subst_le_of_holes {β : S.Srt → Type} {θ : Subst S β α} {B : ℕ} :
    ∀ {τ : S.Srt} (M : Term S β τ), (∀ q : Sigma β, HoleIn q M → maxar Γ (θ q.1 q.2) ≤ B) →
      maxar Γ (M.subst θ) ≤ B
  | _, .var x, h => h ⟨_, x⟩ rfl
  | _, .app f hf Ms, h => by
    rw [Term.subst_app, maxar_app]
    exact Finset.sup_le fun i _ => maxar_subst_le_of_holes (Ms i) fun q hq => h q ⟨i, hq⟩

/-- **The recipe a `Context` step offers needs no parameter published after the designated
constraint**, which is the thesis' `maxpar(M) ≤ ar(X₀)`. The step builds it out of the
decomposition's holes, and there are only two kinds: at a matched rule the hole's image is a recipe
legal where the constraint stands (`maxpar_le_dedLevel_of_recipeOpen`), and at a fresh
second-order variable it is that variable, which no `pub` item introduces. Together with the
companion reading of `maxar` this is what makes `ar(X₀)` the cut the phase a `Context` step opens
runs at. -/
theorem maxpar_ctx_subst_le [Kinds S] {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {X₀ : α τ₀}
    {t : Val S α ι τ₀} {ν₀ : S.Srt} {l : Term S α ν₀} (d : Decomp l)
    {rcp : Subst S (Hole S α) α}
    (hwf : XSysWF (Γ₁ ++ XItem.ded X₀ t :: Γ₂))
    (hleg : ∀ q ∈ d.ls, XRecipeOpen Γ₁ (rcp q.1 q.2))
    (hyz : ∀ q ∈ d.ys ++ d.zs, (rcp q.1 q.2).varFinset = ∅ ∨
      ∃ y : α q.1, rcp q.1 q.2 = Term.var y ∧
        (⟨q.1, y⟩ : Sigma α) ∉ xPars (Γ₁ ++ XItem.ded X₀ t :: Γ₂))
    {υ : S.Srt} (M : Term S (Hole S α) υ)
    (hM : ∀ q : Sigma (Hole S α), HoleIn q M → q ∈ d.pars) :
    maxpar (Γ₁ ++ XItem.ded X₀ t :: Γ₂) (M.subst rcp)
      ≤ dedLevel (Γ₁ ++ XItem.ded X₀ t :: Γ₂) (⟨τ₀, X₀⟩ : Sigma α) := by
  refine maxpar_subst_le_of_holes M fun q hq => ?_
  have hcase : q ∈ d.ls ∨ q ∈ d.ys ++ d.zs := by
    rcases List.mem_append.mp (hM q hq) with hq' | hq'
    · exact (List.mem_append.mp hq').imp id (List.mem_append_left _)
    · exact Or.inr (List.mem_append_right _ hq')
  rcases hcase with hq' | hq'
  · exact maxpar_le_dedLevel_of_recipeOpen hwf (hleg q hq')
  rcases hyz q hq' with hcl | ⟨y, hy, hypar⟩
  · rw [maxpar, hcl, Finset.sup_empty]
    exact Nat.zero_le _
  · rw [hy, maxpar_var]
    have h0 : parLevel (Γ₁ ++ XItem.ded X₀ t :: Γ₂) (⟨q.1, y⟩ : Sigma α) = 0 := by
      by_contra hc
      exact hypar ((parLevel_pos_iff _ _).mp (by omega))
    omega

/-- **And the other reading of that recipe, in the system a `Context` step builds**: the thesis'
`maxar(M) ≤ ar(X₀)`, with `ar(X₀) = nPars Γ₁` the position the block is inserted at. A hole
carrying a matched rule's recipe gives the bound because that recipe is legal there
(`maxar_le_nPars_of_recipeOpen`); a hole carrying one of the step's own fresh second-order
variables gives it *exactly*, the block publishing nothing and standing at that very position —
this is the thesis' "variables fraîches d'arité `ar(X₀)`". A fresh variable the block does **not**
constrain (a binder of the equation the step records) has arity zero. The disjointness the
parameters need is an input, the system's own well-formedness being available only after the step's
record has been applied. -/
theorem maxar_ctx_subst_le [Kinds S] {Γ₁ Θ Γ₂ : XSystem S α ι} {ν₀ : S.Srt} {l : Term S α ν₀}
    (d : Decomp l) {rcp : Subst S (Hole S α) α}
    (hpar : ∀ jt ∈ Θ, XItem.par jt = none)
    (hdisj : ∀ z ∈ xPars Γ₁, z ∉ xDed (Γ₁ ++ Θ ++ Γ₂))
    (hleg : ∀ q ∈ d.ls, XRecipeOpen Γ₁ (rcp q.1 q.2))
    (hyz : ∀ q ∈ d.ys ++ d.zs, (rcp q.1 q.2).varFinset = ∅ ∨
      ∃ y : α q.1, rcp q.1 q.2 = Term.var y ∧
        (⟨q.1, y⟩ : Sigma α) ∉ xDed Γ₁ ∧ (⟨q.1, y⟩ : Sigma α) ∉ xDed Γ₂)
    {υ : S.Srt} (M : Term S (Hole S α) υ)
    (hM : ∀ q : Sigma (Hole S α), HoleIn q M → q ∈ d.pars) :
    maxar (Γ₁ ++ Θ ++ Γ₂) (M.subst rcp) ≤ nPars Γ₁ := by
  refine maxar_subst_le_of_holes M fun q hq => ?_
  have hcase : q ∈ d.ls ∨ q ∈ d.ys ++ d.zs := by
    rcases List.mem_append.mp (hM q hq) with hq' | hq'
    · exact (List.mem_append.mp hq').imp id (List.mem_append_left _)
    · exact Or.inr (List.mem_append_right _ hq')
  rcases hcase with hq' | hq'
  · rw [show (Γ₁ ++ Θ ++ Γ₂ : XSystem S α ι) = Γ₁ ++ (Θ ++ Γ₂) by simp]
    refine maxar_le_nPars_of_recipeOpen (fun z hz hc => hdisj z hz ?_) (hleg q hq')
    rw [show (Γ₁ ++ Θ ++ Γ₂ : XSystem S α ι) = Γ₁ ++ (Θ ++ Γ₂) by simp]
    exact hc
  rcases hyz q hq' with hcl | ⟨y, hy, hYΓ₁, hYΓ₂⟩
  · rw [maxar, hcl, Finset.sup_empty]
    exact Nat.zero_le _
  · rw [hy, maxar_var]
    by_cases hmem : (⟨q.1, y⟩ : Sigma α) ∈ xDed Θ
    · rw [dedLevel_append_block hpar hYΓ₁ hmem]
    · have hnot : (⟨q.1, y⟩ : Sigma α) ∉ xDed (Γ₁ ++ Θ ++ Γ₂) := by
        rw [xDed_append, xDed_append]
        rintro ((h | h) | h)
        · exact hYΓ₁ h
        · exact hmem h
        · exact hYΓ₂ h
      rw [dedLevel_eq_zero_of_not_mem hnot]
      exact Nat.zero_le _

variable [Kinds S]

/-- **Total stratification survives a step's record**: the images are legal at each variable's own
arity, so no variable of the new recipe has a constraint later than a parameter the old one already
needed. -/
theorem xTotStrat_subst {Γ Γ' : XSystem S α ι} {ρ : Subst S α α} (hwf' : XSysWF Γ')
    (hlev : XLevelsOk Γ Γ') (hrec : XRecordOk Γ Γ' ρ) {τ : S.Srt} {M : Term S α τ}
    (hopen : ∀ p ∈ M.varFinset, p ∈ xPars Γ ∨ p ∈ xDed Γ) (hM : XTotStrat Γ M) :
    XTotStrat Γ' (M.subst ρ) := by
  have hmaxpar : maxpar Γ M ≤ maxpar Γ' (M.subst ρ) := by
    have h1 : maxpar Γ M ≤ maxpar Γ (M.subst ρ) := maxpar_le_maxpar_subst hrec.1 M
    have h2 : maxpar Γ (M.subst ρ) = maxpar Γ' (M.subst ρ) :=
      Finset.sup_congr rfl fun q _ => (hlev.1 q).symm
    omega
  refine xTotStrat_of_forall fun p hp => ?_
  obtain ⟨q, hq, hpq⟩ : ∃ q ∈ M.varFinset, p ∈ (ρ q.1 q.2).varFinset := by
    rw [Term.varFinset_subst, Finset.mem_biUnion] at hp
    exact hp
  rcases hopen q hq with hpar | hded
  · -- a parameter is left alone, and no constraint introduces it
    rw [hrec.1 q hpar, Term.varFinset_var, Finset.mem_singleton] at hpq
    have hpq' : p = q := hpq
    subst hpq'
    have hpos : 0 < parLevel Γ' p := by
      rw [hlev.1 p]
      exact (parLevel_pos_iff Γ p).mpr hpar
    have hnd : p ∉ xDed Γ' := fun hc =>
      hwf'.not_mem_xDed ((parLevel_pos_iff Γ' p).mp hpos) hc
    have h3 : parLevel Γ' p ≤ maxpar Γ' (M.subst ρ) := Finset.le_sup (f := parLevel Γ') hp
    rw [dedLevel_eq_zero_of_not_mem hnd]
    omega
  · -- and a constraint's variable receives a recipe legal at its own arity
    have h1 : dedLevel Γ' p ≤ maxar Γ' (ρ q.1 q.2) := dedLevel_le_maxar hpq
    have h2 := (hrec.2 q hded).2
    have h3 := dedLevel_lt_of_totStrat hM hq
    omega

/-- **Total stratification of an equation survives a step's record** too, for the same reason: the
images are legal at each variable's own arity, and the record leaves the equation's own bound
variables alone. -/
theorem xTotStratEqn_subst {Γ Γ' : XSystem S α ι} {ρ : Subst S α α} (hwf' : XSysWF Γ')
    (hlev : XLevelsOk Γ Γ') (hrec : XRecordOk Γ Γ' ρ) {Zs : List (Sigma α)}
    (hav : SoAvoids ρ Zs) {τ : S.Srt} {M N : Term S α τ}
    (hopen : ∀ p ∈ M.varFinset ∪ N.varFinset, p ∈ xPars Γ ∨ p ∈ xDed Γ ∨ p ∈ Zs)
    (h : XTotStratEqn Γ Zs M N) : XTotStratEqn Γ' Zs (M.subst ρ) (N.subst ρ) := by
  have hmax : ∀ K : Term S α τ, maxpar Γ K ≤ maxpar Γ' (K.subst ρ) := by
    intro K
    have h1 : maxpar Γ K ≤ maxpar Γ (K.subst ρ) := maxpar_le_maxpar_subst hrec.1 K
    have h2 : maxpar Γ (K.subst ρ) = maxpar Γ' (K.subst ρ) :=
      Finset.sup_congr rfl fun q _ => (hlev.1 q).symm
    omega
  have hmaxM := hmax M
  have hmaxN := hmax N
  intro p hp hpZ
  obtain ⟨q, hq, hpq⟩ : ∃ q ∈ M.varFinset ∪ N.varFinset, p ∈ (ρ q.1 q.2).varFinset := by
    rcases Finset.mem_union.mp hp with hp' | hp' <;>
      · rw [Term.varFinset_subst, Finset.mem_biUnion] at hp'
        obtain ⟨q, hq, hp'⟩ := hp'
        exact ⟨q, by simp [hq], hp'⟩
  have hqZ' : q ∉ Zs := by
    intro hc
    rw [hav.1 q hc, Term.varFinset_var, Finset.mem_singleton] at hpq
    rw [hpq] at hpZ
    exact hpZ hc
  rcases hopen q hq with hqpar | hqded | hqZ
  · -- a parameter is left alone, and no constraint introduces it
    rw [hrec.1 q hqpar, Term.varFinset_var, Finset.mem_singleton] at hpq
    have hpq' : p = q := hpq
    subst hpq'
    have hppar : p ∈ xPars Γ := hqpar
    have hpos : 0 < parLevel Γ' p := by
      rw [hlev.1 p]
      exact (parLevel_pos_iff Γ p).mpr hppar
    have hnd : p ∉ xDed Γ' := fun hc =>
      hwf'.not_mem_xDed ((parLevel_pos_iff Γ' p).mp hpos) hc
    rw [dedLevel_eq_zero_of_not_mem hnd]
    rcases Finset.mem_union.mp hp with hp' | hp'
    · have h3 : parLevel Γ' p ≤ maxpar Γ' (M.subst ρ) := Finset.le_sup (f := parLevel Γ') hp'
      omega
    · have h3 : parLevel Γ' p ≤ maxpar Γ' (N.subst ρ) := Finset.le_sup (f := parLevel Γ') hp'
      omega
  · -- a constraint's variable receives a recipe legal at its own arity
    have h1 : dedLevel Γ' p ≤ maxar Γ' (ρ q.1 q.2) := dedLevel_le_maxar hpq
    have h2 := (hrec.2 q hqded).2
    have h3 := h q hq hqZ'
    omega
  · -- and the equation's own bound variables it leaves alone
    exact absurd hqZ hqZ'

end TotStrat

/-! ## What a rule does to the environment rules

Every rule but `Context-1` leaves the environment rules as they were, with their recipes
substituted by what the step records: nothing else happens to them, since `Discard` only removes
one and the `Context` rules' blocks carry at most the one `Context-1` adds. That, together with the
levels of the old constraints not moving, is all it takes for total stratification to travel. -/

section Keeps

variable {Γ Γ' : XSystem S α ι} {ρ μ : Subst S α α}

variable [DecidableEq (Sigma α)]

/-- The condition reads only the two levels, so it travels along a rule that moves neither. -/
theorem xTotStratEqn_congr (hpar : ∀ q : Sigma α, parLevel Γ' q = parLevel Γ q)
    (hded : ∀ p : Sigma α, dedLevel Γ' p = dedLevel Γ p) {Zs : List (Sigma α)} {τ : S.Srt}
    {M N : Term S α τ} (h : XTotStratEqn Γ Zs M N) : XTotStratEqn Γ' Zs M N := by
  intro p hp hpZ
  have h1 : maxpar Γ' M = maxpar Γ M := Finset.sup_congr rfl fun q _ => hpar q
  have h2 : maxpar Γ' N = maxpar Γ N := Finset.sup_congr rfl fun q _ => hpar q
  rw [hded p, h1, h2]
  exact h p hp hpZ

/-- **The one equation left out is totally stratified too**, and then every equation of the system
is. -/
theorem xTotStratEqns_of_but {τ₀ : S.Srt} {Zs₀ : List (Sigma α)} {M₀ N₀ : Term S α τ₀}
    (htot : XTotStratEqnsBut Γ (some ⟨τ₀, Zs₀, M₀, N₀⟩)) (h₀ : XTotStratEqn Γ Zs₀ M₀ N₀) :
    XTotStratEqns Γ := by
  classical
  intro it hit
  by_cases hc : XItem.eqnData it
      = some (⟨τ₀, Zs₀, M₀, N₀⟩ : (τ : S.Srt) × List (Sigma α) × Term S α τ × Term S α τ)
  · cases it with
    | eqn Zs M N =>
      have hc' : (⟨_, Zs, M, N⟩ : (τ : S.Srt) × List (Sigma α) × Term S α τ × Term S α τ)
          = ⟨τ₀, Zs₀, M₀, N₀⟩ := Option.some.inj hc
      rw [Sigma.mk.injEq] at hc'
      obtain ⟨rfl, hrest⟩ := hc'
      have hrest' : (Zs, M, N) = (Zs₀, M₀, N₀) := eq_of_heq hrest
      rw [Prod.mk.injEq, Prod.mk.injEq] at hrest'
      obtain ⟨rfl, rfl, rfl⟩ := hrest'
      exact h₀
    | _ => exact absurd hc (by simp [XItem.eqnData])
  · exact htot it hit hc

/-- **`prop:total_strat_equations`'s `Discard` case**, which needs no phase: a variable of the
smaller recipe is one of the rule's, whose total stratification bounds it, or `N ⪯ M` bounds it
outright. -/
theorem xTotStratEqn_of_prec {τ : S.Srt} {M N : Term S α τ} (hprec : XPrec Γ N M)
    (htotM : XTotStrat Γ M) : XTotStratEqn Γ [] N M := by
  intro p hp _
  have h5 : maxpar Γ M ≤ max (maxpar Γ N) (maxpar Γ M) := le_max_right _ _
  rcases Finset.mem_union.mp hp with hp | hp
  · rcases hprec.2 p hp with hin | hlt
    · have h1 := dedLevel_lt_of_totStrat htotM hin
      omega
    · omega
  · have h1 := dedLevel_lt_of_totStrat htotM hp
    omega

/-- Excusing nothing is the condition on every equation. -/
theorem xTotStratEqns_of_none (h : XTotStratEqnsBut Γ none) : XTotStratEqns Γ := by
  intro it hit
  cases it with
  | eqn Zs M N => exact h _ hit (by simp [XItem.eqnData])
  | _ => trivial

variable [Kinds S]

/-- A parameter is totally stratified by itself: it is published, and a parameter is no
constraint's variable. -/
theorem totStratOk_pub (hwf : XSysWF Γ) {τ : S.Srt} {w : α τ}
    (hit : (XItem.pub w : XItem S α ι) ∈ Γ) : XTotStrat Γ (Term.var w : Term S α τ) := by
  have hpar : (⟨τ, w⟩ : Sigma α) ∈ xPars Γ := mem_xPars_of_mem hit
  have hnd : (⟨τ, w⟩ : Sigma α) ∉ xDed Γ := fun hc => hwf.not_mem_xDed hpar hc
  refine xTotStrat_of_forall fun p hp => ?_
  rw [Term.varFinset_var, Finset.mem_singleton] at hp
  subst hp
  rw [maxpar_var, dedLevel_eq_zero_of_not_mem hnd]
  exact (parLevel_pos_iff Γ _).mpr hpar

/-- The identity is a legal record whenever the levels have not moved. -/
theorem xRecordOk_idSubst (hwf : XSysWF Γ) (hlev : XLevelsOk Γ Γ') :
    XRecordOk Γ Γ' Term.idSubst := by
  refine ⟨fun p _ => rfl, fun p hp => ?_⟩
  have hnp : p ∉ xPars Γ := fun hc => hwf.not_mem_xDed hc hp
  have h0 : parLevel Γ p = 0 := by
    by_contra hc
    exact hnp ((parLevel_pos_iff Γ p).mp (by omega))
  rw [Term.idSubst, maxpar_var, maxar_var, hlev.1 p, h0]
  exact ⟨Nat.zero_le _, hlev.le p hp⟩

/-- **Total stratification travels to the next system.** -/
theorem xTotStratSys_of_keeps (hwf : XSysWF Γ) (hwf' : XSysWF Γ') (hlev : XLevelsOk Γ Γ')
    (hrec : XRecordOk Γ Γ' ρ) (hknow : XKnowFrom Γ Γ' ρ) (htot : XTotStratSys Γ) :
    XTotStratSys Γ' := by
  intro it hit
  cases it with
  | pub w => trivial
  | know M t =>
    obtain ⟨M₀, t₀, hmem, rfl⟩ := hknow M t hit
    refine xTotStrat_subst hwf' hlev hrec ?_ (htot _ hmem)
    intro p hp
    exact (hwf.xRecipeOpen_of_xRule hmem).2 (Finset.mem_coe.mpr hp)
  | _ => trivial

/-- **The one rule left out is totally stratified too**, and then the whole system is: the items a
`know` item is not are stratified by themselves. -/
theorem xTotStratSys_of_but (_hwf : XSysWF Γ) {τ₀ : S.Srt} {M₀ : Term S α τ₀}
    (htot : XTotStratBut Γ (some ⟨τ₀, M₀⟩)) (hM₀ : XTotStrat Γ M₀) : XTotStratSys Γ := by
  classical
  intro it hit
  by_cases hc : XItem.knowRecipe it = some (⟨τ₀, M₀⟩ : (τ : S.Srt) × Term S α τ)
  · cases it with
    | know N s =>
      have hc' : (⟨_, N⟩ : (τ : S.Srt) × Term S α τ) = ⟨τ₀, M₀⟩ := Option.some.inj hc
      rw [Sigma.mk.injEq] at hc'
      obtain ⟨rfl, hN⟩ := hc'
      change XTotStrat Γ N
      rw [eq_of_heq hN]
      exact hM₀
    | pub w => trivial
    | _ => exact absurd hc (by simp [XItem.knowRecipe])
  · exact htot it hit hc

/-- **And with nothing excused it is `prop:total_strat_regles` itself.** `XTotStratBut Γ none`
constrains only the `know` items — `knowRecipe it ≠ none` says `it` *is* one — and a published
term's recipe is a parameter, which is totally stratified in any well-formed system. So the excused
form is the one statement the pre-resolution phase has to carry, whether or not a `Context-1` step
opened it. -/
theorem xTotStratSys_of_but_none (_hwf : XSysWF Γ) (htot : XTotStratBut Γ none) :
    XTotStratSys Γ := by
  intro it hit
  cases it with
  | pub w => trivial
  | know M t => exact htot _ hit (by simp [XItem.knowRecipe])
  | _ => trivial

/-- An environment rule other than the one left out is totally stratified. -/
theorem xTotStrat_of_xRule_but (_hwf : XSysWF Γ) {τ₀ : S.Srt} {M₀ : Term S α τ₀}
    (htot : XTotStratBut Γ (some ⟨τ₀, M₀⟩)) {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}
    (hrule : XRule Γ M t) (hne : (⟨τ, M⟩ : (υ : S.Srt) × Term S α υ) ≠ ⟨τ₀, M₀⟩) :
    XTotStrat Γ M := by
  exact htot _ hrule fun hc => hne (Option.some.inj hc)

/-- **Total stratification travels to the next system, exception and all**: the excused recipe is
substituted like every other. -/
theorem xTotStratBut_of_keeps (hwf : XSysWF Γ) (hwf' : XSysWF Γ') (hlev : XLevelsOk Γ Γ')
    (hrec : XRecordOk Γ Γ' ρ) (hknow : XKnowFrom Γ Γ' ρ)
    {e : Option ((τ : S.Srt) × Term S α τ)} (htot : XTotStratBut Γ e) :
    XTotStratBut Γ' (e.map fun q => ⟨q.1, (q.2).subst ρ⟩) := by
  intro it hit hne
  cases it with
  | pub w => trivial
  | know M t =>
    obtain ⟨M₀, t₀, hmem, rfl⟩ := hknow M t hit
    refine xTotStrat_subst hwf' hlev hrec (fun p hp =>
      (hwf.xRecipeOpen_of_xRule hmem).2 (Finset.mem_coe.mpr hp)) (htot _ hmem ?_)
    intro hc
    refine hne ?_
    rw [← hc]
    rfl
  | _ => trivial

/-- **A pre-resolution step keeps the environment rules totally stratified.** -/
theorem xTotStratSys_of_step [Nonempty ι] (hwf : XSysWF Γ) (hwf' : XSysWF Γ')
    (hstrat : XStrat Γ) (hstep : XStep Γ (some Γ')) (htot : XTotStratSys Γ) :
    XTotStratSys Γ' := by
  obtain ⟨ρ, -, hlev, hrec, hknow, -, -⟩ := exists_xPrecOf_xVnps_of_step hwf hwf' hstrat hstep
  exact xTotStratSys_of_keeps hwf hwf' hlev hrec hknow htot

/-- **And so does a whole run of them.** -/
theorem xTotStratSys_of_preStar [Nonempty ι] (hwf : XSysWF Γ) (hstrat : XStrat Γ)
    (hrun : XPreStar Γ Γ') (htot : XTotStratSys Γ) : XTotStratSys Γ' := by
  induction hrun with
  | refl => exact htot
  | @tail Δ Θ hrun hstep ih =>
    exact xTotStratSys_of_step (xSysWF_of_preStar hwf hrun)
      (xSysWF_of_step (xSysWF_of_preStar hwf hrun) hstep)
      (xStrat_of_preStar hwf hstrat hrun) hstep ih

/-- **Total stratification of the equations travels to the next system, exception and all.** -/
theorem xTotStratEqnsBut_of_keeps (hwf : XSysWF Γ) (hwf' : XSysWF Γ') (hlev : XLevelsOk Γ Γ')
    (hrec : XRecordOk Γ Γ' ρ) (heqn : XEqnFrom Γ Γ' ρ)
    (hav : ∀ Zs ∈ xBinders Γ, SoAvoids ρ Zs)
    {e : Option ((τ : S.Srt) × List (Sigma α) × Term S α τ × Term S α τ)}
    (htot : XTotStratEqnsBut Γ e) :
    XTotStratEqnsBut Γ' (e.map (eqnDataSubst ρ)) := by
  intro it hit hne
  cases it with
  | eqn Zs M N =>
    obtain ⟨M₀, N₀, hmem, rfl, rfl⟩ := heqn Zs M N hit
    refine xTotStratEqn_subst hwf' hlev hrec (hav Zs ⟨_, M₀, N₀, hmem⟩) (fun p hp => ?_)
      (htot _ hmem fun hc => hne ?_)
    · rcases Finset.mem_union.mp hp with hp | hp
      · rcases (hwf.recipeIn_of_eqn hmem).1.2 (Finset.mem_coe.mpr hp) with (hr | hr) | hr
        exacts [Or.inl hr, Or.inr (Or.inl hr), Or.inr (Or.inr hr)]
      · rcases (hwf.recipeIn_of_eqn hmem).2.2 (Finset.mem_coe.mpr hp) with (hr | hr) | hr
        exacts [Or.inl hr, Or.inr (Or.inl hr), Or.inr (Or.inr hr)]
    · rw [← hc]
      rfl
  | _ => trivial

/-- **A pre-resolution step keeps all but the one rule totally stratified**, and provides the record
and the unifier that carry its rules and its deductions along. -/
theorem xTotStratBut_of_step [Nonempty ι] (hwf : XSysWF Γ) (hwf' : XSysWF Γ')
    (hstrat : XStrat Γ) (hstep : XStep Γ (some Γ')) {e : Option ((τ : S.Srt) × Term S α τ)}
    (htot : XTotStratBut Γ e) :
    ∃ ρ μ : Subst S α α, XRuleTo Γ Γ' ρ μ ∧ XCarriesDed Γ Γ' ρ μ ∧
      XTotStratBut Γ' (e.map fun q => ⟨q.1, (q.2).subst ρ⟩) := by
  obtain ⟨ρ, μ, hlev, hrec, hknow, ⟨hrule, hded, -⟩, -⟩ :=
    exists_xPrecOf_xVnps_of_step hwf hwf' hstrat hstep
  exact ⟨ρ, μ, hrule, hded, xTotStratBut_of_keeps hwf hwf' hlev hrec hknow htot⟩

/-- **`Coalesce` keeps all but the one rule totally stratified, at its *own* record.** This is
`xTotStratBut_of_step` with the record named rather than existential, which is what a phase that
excuses a rule needs: the frame it reads `Rfun*` over travels by the same record, so the excused
recipe has to be carried by that one and not by an unnamed one. -/
theorem xTotStratBut_coalesce {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ}
    {t : Val S α ι τ}
    (hwf : XSysWF ((Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.ded X₂ t :: Γ₃))
    (hwf' : XSysWF (xSubstSo (oneSubst X₂ (Term.var X₁))
      ((Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)))
    (hlev : XLevelsOk ((Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.ded X₂ t :: Γ₃)
      (xSubstSo (oneSubst X₂ (Term.var X₁))
        ((Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)))
    {e : Option ((υ : S.Srt) × Term S α υ)}
    (htot : XTotStratBut ((Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.ded X₂ t :: Γ₃) e) :
    XTotStratBut (xSubstSo (oneSubst X₂ (Term.var X₁))
        ((Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))
      (e.map fun q => ⟨q.1, (q.2).subst (oneSubst X₂ (Term.var X₁))⟩) :=
  xTotStratBut_of_keeps hwf hwf' hlev (xRecordOk_coalesce hwf hlev) xKnowFrom_coalesce htot

/-- **`Imitate`'s**, the same way. -/
theorem xTotStratBut_imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hwf : XSysWF (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hwf' : XSysWF (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
      ((Γ₁ ++ List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)))
    (hXs : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉
      xVars (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hlev : XLevelsOk (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
      (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        ((Γ₁ ++ List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)))
    {e : Option ((υ : S.Srt) × Term S α υ)}
    (htot : XTotStratBut (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) e) :
    XTotStratBut (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        ((Γ₁ ++ List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂))
      (e.map fun q => ⟨q.1,
        (q.2).subst (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))⟩) :=
  xTotStratBut_of_keeps hwf hwf' hlev (xRecordOk_imitate hwf hXs hlev) xKnowFrom_imitate htot

/-- **And `Project`'s**, where the unifier is applied as well. -/
theorem xTotStratBut_project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {M : Term S α τ}
    {f : S.Op} {hf : S.resSort f = τ}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    {μ : Subst S α α} {xs : List (Sigma α)}
    (hwf : XSysWF (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hwf' : XSysWF (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
      ++ xRecordsFo xs μ))
    (hleg : XRecipeOpen Γ₁ M)
    (hlev : XLevelsOk (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
      (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++ xRecordsFo xs μ))
    {e : Option ((υ : S.Srt) × Term S α υ)}
    (htot : XTotStratBut (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) e) :
    XTotStratBut (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
        ++ xRecordsFo xs μ)
      (e.map fun q => ⟨q.1, (q.2).subst (oneSubst X M)⟩) :=
  xTotStratBut_of_keeps hwf hwf' hlev (xRecordOk_project hwf hwf' hleg hlev)
    xKnowFrom_project htot

/-- **And so does a whole run of them**, the records and the unifiers composing. -/
theorem xTotStratBut_of_preStar [Nonempty ι] (hwf : XSysWF Γ) (hstrat : XStrat Γ)
    (hrun : XPreStar Γ Γ') {e : Option ((τ : S.Srt) × Term S α τ)} (htot : XTotStratBut Γ e) :
    ∃ ρ μ : Subst S α α, XRuleTo Γ Γ' ρ μ ∧ XCarriesDed Γ Γ' ρ μ ∧
      XTotStratBut Γ' (e.map fun q => ⟨q.1, (q.2).subst ρ⟩) := by
  induction hrun with
  | refl =>
    refine ⟨Term.idSubst, Term.idSubst, xRuleTo_rfl Γ, xCarriesDed_rfl Γ, ?_⟩
    have heq : (e.map fun q => (⟨q.1, (q.2).subst Term.idSubst⟩ : (τ : S.Srt) × Term S α τ))
        = e := by
      cases e with
      | none => rfl
      | some q => simp [Term.subst_id]
    rw [heq]
    exact htot
  | @tail Δ Θ hrun hstep ih =>
    obtain ⟨ρ, μ, hrule, hded, htot'⟩ := ih
    obtain ⟨ρ', μ', hrule', hded', htot''⟩ := xTotStratBut_of_step (xSysWF_of_preStar hwf hrun)
      (xSysWF_of_step (xSysWF_of_preStar hwf hrun) hstep) (xStrat_of_preStar hwf hstrat hrun)
      hstep htot'
    refine ⟨compSo ρ ρ', compSo μ μ', hrule.trans hrule', hded.trans hded', ?_⟩
    have heq : (e.map fun q => (⟨q.1, (q.2).subst ρ⟩ : (τ : S.Srt) × Term S α τ)).map
        (fun q => (⟨q.1, (q.2).subst ρ'⟩ : (τ : S.Srt) × Term S α τ))
        = e.map fun q => ⟨q.1, (q.2).subst (compSo ρ ρ')⟩ := by
      cases e with
      | none => rfl
      | some q =>
        simp only [Option.map_some]
        rw [Term.subst_subst]
        rfl
    rw [← heq]
    exact htot''

/-- **What a main rule has to do for the equations**: every equation of the new system but the one
the rule creates is an equation of the old one, its recipes unchanged — and then the levels do the
rest. -/
theorem xTotStratEqnsBut_of_created (hwf : XSysWF Γ) (hwf' : XSysWF Γ') (hlev : XLevelsOk Γ Γ')
    {e : Option ((τ : S.Srt) × List (Sigma α) × Term S α τ × Term S α τ)}
    (hfrom : ∀ (Zs : List (Sigma α)) (τ : S.Srt) (M N : Term S α τ),
      XItem.eqn Zs M N ∈ Γ' → XItem.eqnData (XItem.eqn Zs M N : XItem S α ι) ≠ e →
        XItem.eqn Zs M N ∈ Γ)
    (htot : XTotStratEqns Γ) : XTotStratEqnsBut Γ' e := by
  intro it hit hne
  cases it with
  | eqn Zs M N =>
    have hmem := hfrom Zs _ M N hit hne
    have h := xTotStratEqn_subst hwf' hlev (xRecordOk_idSubst hwf hlev) (soAvoids_id Zs)
      (fun p hp => ?_) (htot _ hmem)
    · simp only [Term.subst_id] at h
      exact h
    · rcases Finset.mem_union.mp hp with hp | hp
      · rcases (hwf.recipeIn_of_eqn hmem).1.2 (Finset.mem_coe.mpr hp) with (hr | hr) | hr
        exacts [Or.inl hr, Or.inr (Or.inl hr), Or.inr (Or.inr hr)]
      · rcases (hwf.recipeIn_of_eqn hmem).2.2 (Finset.mem_coe.mpr hp) with (hr | hr) | hr
        exacts [Or.inl hr, Or.inr (Or.inl hr), Or.inr (Or.inr hr)]
  | _ => trivial

/-- **A pre-resolution step keeps all but the one equation totally stratified**, and provides the
record and the unifier that carry its rules, its deductions and its equations along — the record
leaving the binders of every equation it has alone. -/
theorem xTotStratEqnsBut_of_step [Nonempty ι] (hwf : XSysWF Γ) (hwf' : XSysWF Γ')
    (hstrat : XStrat Γ) (hstep : XStep Γ (some Γ'))
    {e : Option ((τ : S.Srt) × List (Sigma α) × Term S α τ × Term S α τ)}
    (htot : XTotStratEqnsBut Γ e) :
    ∃ ρ μ : Subst S α α, XRuleTo Γ Γ' ρ μ ∧ XCarriesDed Γ Γ' ρ μ ∧ XEqnTo Γ Γ' ρ ∧
      (∀ Zs ∈ xBinders Γ, SoAvoids ρ Zs) ∧ XTotStratEqnsBut Γ' (e.map (eqnDataSubst ρ)) := by
  obtain ⟨ρ, μ, hlev, hrec, -, ⟨hrule, hded, heqto⟩, -, heqn, hav, -⟩ :=
    exists_xPrecOf_xVnps_of_step hwf hwf' hstrat hstep
  exact ⟨ρ, μ, hrule, hded, heqto, hav,
    xTotStratEqnsBut_of_keeps hwf hwf' hlev hrec heqn hav htot⟩

/-- **And so does a whole run of them.** -/
theorem xTotStratEqnsBut_of_preStar [Nonempty ι] (hwf : XSysWF Γ) (hstrat : XStrat Γ)
    (hrun : XPreStar Γ Γ') {e : Option ((τ : S.Srt) × List (Sigma α) × Term S α τ × Term S α τ)}
    (htot : XTotStratEqnsBut Γ e) :
    ∃ ρ μ : Subst S α α, XRuleTo Γ Γ' ρ μ ∧ XCarriesDed Γ Γ' ρ μ ∧ XEqnTo Γ Γ' ρ ∧
      (∀ Zs ∈ xBinders Γ, SoAvoids ρ Zs) ∧ XTotStratEqnsBut Γ' (e.map (eqnDataSubst ρ)) := by
  induction hrun with
  | refl =>
    refine ⟨Term.idSubst, Term.idSubst, xRuleTo_rfl Γ, xCarriesDed_rfl Γ, xEqnTo_rfl Γ,
      fun Zs _ => soAvoids_id Zs, ?_⟩
    have heq : e.map (eqnDataSubst Term.idSubst) = e := by
      cases e with
      | none => rfl
      | some q => simp [eqnDataSubst, Term.subst_id]
    rw [heq]
    exact htot
  | @tail Δ Θ hrun hstep ih =>
    obtain ⟨ρ, μ, hrule, hded, heqto, hav, htot'⟩ := ih
    obtain ⟨ρ', μ', hrule', hded', heqto', hav', htot''⟩ := xTotStratEqnsBut_of_step
      (xSysWF_of_preStar hwf hrun) (xSysWF_of_step (xSysWF_of_preStar hwf hrun) hstep)
      (xStrat_of_preStar hwf hstrat hrun) hstep htot'
    refine ⟨compSo ρ ρ', compSo μ μ', hrule.trans hrule', hded.trans hded', heqto.trans heqto',
      fun Zs hZs => (hav Zs hZs).comp (hav' Zs (mem_xBinders_of_xEqnTo heqto hZs)), ?_⟩
    have heq : (e.map (eqnDataSubst ρ)).map (eqnDataSubst ρ')
        = e.map (eqnDataSubst (compSo ρ ρ')) := by
      cases e with
      | none => rfl
      | some q =>
        simp only [Option.map_some, eqnDataSubst]
        rw [Term.subst_subst, Term.subst_subst]
        rfl
    rw [← heq]
    exact htot''

/-- **So one pre-resolution step keeps the equations totally stratified**, which is the form the
pre-resolution phase's invariant asks for: a step is a run of length one. -/
theorem xTotStratEqns_of_step [Nonempty ι] (hwf : XSysWF Γ) (hstrat : XStrat Γ)
    (hstep : XStep Γ (some Γ')) (h : XTotStratEqns Γ) : XTotStratEqns Γ' := by
  obtain ⟨ρ, μ, -, -, -, -, h₁⟩ := xTotStratEqnsBut_of_preStar (e := none) hwf hstrat
    ((XPreStar.refl Γ).tail hstep) (xTotStratEqnsBut_of_eqns h)
  exact xTotStratEqns_of_none (by simpa using h₁)

/-- **And a whole run of them**, which is what the pre-resolution phase of a case that records no
equation needs at its end: `prop:total_strat_equations` held when the phase opened, so it holds when
it closes. -/
theorem xTotStratEqns_of_preStar [Nonempty ι] (hwf : XSysWF Γ) (hstrat : XStrat Γ)
    (hrun : XPreStar Γ Γ') (h : XTotStratEqns Γ) : XTotStratEqns Γ' := by
  obtain ⟨ρ, μ, -, -, -, -, h₁⟩ := xTotStratEqnsBut_of_preStar (e := none) hwf hstrat hrun
    (xTotStratEqnsBut_of_eqns h)
  exact xTotStratEqns_of_none (by simpa using h₁)

end Keeps

/-! ## The rules that substitute no recipe

`Relate`, `Discard`, `Constrain`, `Context-2` and `Narrowing` leave every recipe as it was; all that
has to be checked of them is that no old constraint gains arity and no parameter moves. -/

section MainRules

variable {Γ Γ' : XSystem S α ι} {μ : Subst S α α} {xs : List (Sigma α)}

/-- A narrowed environment rule keeps its recipe. -/
theorem exists_val_of_narrows_know {ρ₀ : ElemRepl S α} {it : XItem S α ι} {τ : S.Srt}
    {M : Term S α τ} {t' : Val S α ι τ} (h : XItem.Narrows ρ₀ it (XItem.know M t')) :
    ∃ t₀ : Val S α ι τ, it = XItem.know M t₀ := by
  cases h with
  | know M h => exact ⟨_, rfl⟩

/-- An item of the system a `Context` step reads travels into the system it produces. -/
theorem mem_substFo_insert {Γ₁ Γ₂ Δ : XSystem S α ι} {xs : List (Sigma α)} {it : XItem S α ι}
    (h : it ∈ Γ₁ ++ Γ₂) :
    XItem.substFo μ it ∈ xSubstFo μ (Γ₁ ++ Δ ++ Γ₂) ++ xRecordsFo xs μ := by
  refine List.mem_append_left _ (List.mem_map.mpr ⟨it, ?_, rfl⟩)
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ (List.mem_append_left _ h)
  · exact List.mem_append_right _ h

variable [DecidableEq (Sigma α)]

variable [Kinds S]

/-- Total stratification travels through a rule that substitutes no recipe. -/
theorem xTotStratSys_of_id (hwf : XSysWF Γ) (hwf' : XSysWF Γ') (hlev : XLevelsOk Γ Γ')
    (hknow : XKnowFrom Γ Γ' Term.idSubst) (htot : XTotStratSys Γ) : XTotStratSys Γ' :=
  xTotStratSys_of_keeps hwf hwf' hlev (xRecordOk_idSubst hwf hlev) hknow htot

/-- **Relate** appends a constraint, an equation and a normalisation condition. -/
theorem xTotStratSys_relate {τ : S.Srt} {X₀ : α τ} {M₀ : Term S α τ} {t₀ : Val S α ι τ}
    (hwf : XSysWF Γ)
    (hwf' : XSysWF (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]))
    (htot : XTotStratSys Γ) :
    XTotStratSys (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) := by
  refine xTotStratSys_of_id hwf hwf' xLevelsOk_relate (fun M t hmem => ?_) htot
  rcases List.mem_append.mp hmem with hj | hj
  · exact ⟨M, t, hj, by rw [Term.subst_id]⟩
  · rcases List.mem_cons.mp hj with heq | hj
    · exact absurd heq (by simp)
    · rcases List.mem_cons.mp hj with heq | hj
      · exact absurd heq (by simp)
      · rcases List.mem_cons.mp hj with heq | hj
        · exact absurd heq (by simp)
        · exact absurd hj (by simp)

/-- **Discard** replaces an environment rule by the equation between the two recipes. -/
theorem xTotStratSys_discard {τ : S.Srt} {M N : Term S α τ} {t : Val S α ι τ}
    {Γ₁ Γ₂ : XSystem S α ι} (hwf : XSysWF (Γ₁ ++ XItem.know M t :: Γ₂))
    (hwf' : XSysWF (Γ₁ ++ XItem.eqn [] N M :: Γ₂))
    (htot : XTotStratSys (Γ₁ ++ XItem.know M t :: Γ₂)) :
    XTotStratSys (Γ₁ ++ XItem.eqn [] N M :: Γ₂) := by
  refine xTotStratSys_of_id hwf hwf' xLevelsOk_discard (fun M' t' hmem => ?_) htot
  rcases List.mem_append.mp hmem with hj | hj
  · exact ⟨M', t', List.mem_append_left _ hj, by rw [Term.subst_id]⟩
  · rcases List.mem_cons.mp hj with heq | hj
    · exact absurd heq (by simp)
    · exact ⟨M', t', List.mem_append_right _ (List.mem_cons_of_mem _ hj), by rw [Term.subst_id]⟩

/-- **Constrain** drops the equation it solves, adds a normalisation condition, substitutes the
values and records the unifier. -/
theorem xTotStratSys_constrain {τ : S.Srt} {u v : Val S α ι τ} {Γ₁ Γ₂ : XSystem S α ι}
    (hwf : XSysWF (Γ₁ ++ XItem.eq u v :: Γ₂))
    (hwf' : XSysWF (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ))
    (htot : XTotStratSys (Γ₁ ++ XItem.eq u v :: Γ₂)) :
    XTotStratSys (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) := by
  refine xTotStratSys_of_id hwf hwf' xLevelsOk_constrain (fun M t hmem => ?_) htot
  · -- and its environment rules are the old ones
    rcases List.mem_append.mp hmem with hj | hj
    · obtain ⟨t₀, hj', rfl⟩ := mem_know_of_mem_xSubstFo hj
      refine ⟨M, t₀, ?_, by rw [Term.subst_id]⟩
      rcases List.mem_append.mp hj' with hk | hk
      · rcases List.mem_append.mp hk with hk | hk
        · exact List.mem_append_left _ hk
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hk)
      · simp at hk
    · obtain ⟨q, -, heq⟩ := List.mem_map.mp hj
      exact absurd heq (by simp)

/-- The block `Context-2` inserts carries no environment rule. -/
theorem not_mem_know_block₂ {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    {ctx' : Term S (Hole S α) τ₀} {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ} :
    XItem.know M t ∉ d.block₂ (ι := ι) Ys rcp ctx' := by
  intro h
  rw [Decomp.block₂] at h
  rcases List.mem_append.mp h with hj | hj
  · rcases List.mem_append.mp hj with hj | hj
    · obtain ⟨q, -, heq⟩ := List.mem_map.mp hj
      exact absurd heq (by simp)
    · obtain ⟨q, -, heq⟩ := List.mem_map.mp hj
      exact absurd heq (by simp)
  · simp at hj

/-- **Context-2** inserts a block with no environment rule in it. -/
theorem xTotStratSys_context₂ {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    {ctx' : Term S (Hole S α) τ₀} {Γ₁ Γ₂ : XSystem S α ι}
    (hYnew : ∀ q ∈ d.ys ++ d.zs,
      (⟨q.1, Ys q⟩ : Sigma α) ∉ xIntro (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs})
    (hwf : XSysWF (Γ₁ ++ Γ₂))
    (hwf' : XSysWF (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ))
    (htot : XTotStratSys (Γ₁ ++ Γ₂)) :
    XTotStratSys (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) := by
  have hfr : ∀ jt ∈ d.block₂ (ι := ι) Ys rcp ctx', ∀ p : Sigma α,
      XItem.dedVar jt = some p → p ∉ xDed (Γ₁ ++ Γ₂) := by
    intro jt hjt p hp hc
    obtain ⟨q, hq, rfl⟩ := dedVar_of_mem_block₂ d jt hjt p hp
    exact hYnew q (List.mem_append_left _ hq)
      (Or.inl (xBound_subset_xIntro _ (xDed_subset_xBound _ hc)))
  refine xTotStratSys_of_id hwf hwf' (xLevelsOk_block (par_eq_none_of_mem_block₂ d) hfr)
    (fun M t hmem => ?_) htot
  rcases List.mem_append.mp hmem with hj | hj
  · obtain ⟨t₀, hj', rfl⟩ := mem_know_of_mem_xSubstFo hj
    refine ⟨M, t₀, ?_, by rw [Term.subst_id]⟩
    rcases List.mem_append.mp hj' with hk | hk
    · rcases List.mem_append.mp hk with hk | hk
      · exact List.mem_append_left _ hk
      · exact absurd hk (not_mem_know_block₂ d)
    · exact List.mem_append_right _ hk
  · obtain ⟨q, -, heq⟩ := List.mem_map.mp hj
    exact absurd heq (by simp)

/-- The one environment rule a `Context-1` block carries is the rule the step derives. -/
theorem eq_recipe_of_know_mem_block₁ {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l)
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α} {τ : S.Srt}
    {M : Term S α τ} {t : Val S α ι τ} (h : XItem.know M t ∈ d.block₁ (ι := ι) Ys rcp rcp' r) :
    (⟨τ, M⟩ : (υ : S.Srt) × Term S α υ) = ⟨τ₀, d.ctx.subst rcp'⟩ := by
  rw [Decomp.block₁] at h
  rcases List.mem_append.mp h with hj | hj
  · rcases List.mem_append.mp hj with hj | hj
    · obtain ⟨q, -, heq⟩ := List.mem_map.mp hj
      exact absurd heq (by simp)
    · obtain ⟨q, -, heq⟩ := List.mem_map.mp hj
      exact absurd heq (by simp)
  · rcases List.mem_cons.mp hj with heq | hj
    · rw [XItem.know.injEq] at heq
      obtain ⟨rfl, hM, -⟩ := heq
      rw [eq_of_heq hM]
    · simp at hj

/-- **What the phase a `Context-1` step opens knows about the recipe it published**:
`cor:appl_relate`'s second conclusion read at that recipe (`xPrec_xVnps_context`), with the clause
`lem:ordering`'s occurs-check needs — a bare-variable recipe is a parameter — free, the
decomposition's context being no bare hole (`Decomp.Proper`), so what the step offers is an
application and not a variable at all. -/
theorem xAwayOk_context₁ [Nonempty ι] {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l)
    (hproper : d.Proper)
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {Γ₁ Γ₂ : XSystem S α ι}
    (hpre : XPreResolved (Γ₁ ++ Γ₂)) (hstrat : XStrat (Γ₁ ++ Γ₂))
    (hblockfresh : ∀ jt ∈ d.block₁ (ι := ι) Ys rcp rcp' r, ∀ p : Sigma α,
      XItem.dedVar jt = some p → p ∉ xDed (Γ₁ ++ Γ₂))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = Term.var (Ys q))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hμvars : ∀ p ∈ xs, ∀ r' ∈ (μ p.1 p.2).varFinset,
      ∃ q ∈ d.ls, r' ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xValVars (Γ₁ ++ Γ₂)) :
    XAwayOk (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
      (some (⟨τ₀, d.ctx.subst rcp'⟩ : (ν : S.Srt) × Term S α ν)) := by
  intro q hq
  obtain rfl : (⟨τ₀, d.ctx.subst rcp'⟩ : (ν : S.Srt) × Term S α ν) = q :=
    Option.some.inj (Option.mem_def.mp hq)
  refine ⟨xPrec_xVnps_context d hpre hstrat
    (fun _ _ _ hu => mem_constraints_of_mem_block₁ d hu) (par_eq_none_of_mem_block₁ d)
    hblockfresh hrules hsame hfresh hsupp hxs hμvars hqfresh, fun y hy => ?_⟩
  exfalso
  cases hctx : d.ctx with
  | var m => exact hproper m hctx
  | app f hf ts =>
    rw [hctx, Term.subst_app] at hy
    exact absurd hy (by simp)

/-- **Context-1** inserts the one environment rule that need not be totally stratified yet: every
other rule of the new system is one of the old, its recipe unchanged. -/
theorem xTotStratBut_context₁ {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l)
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α}
    {Γ₁ Γ₂ : XSystem S α ι}
    (hYnew : ∀ q ∈ d.ys ++ d.zs,
      (⟨q.1, Ys q⟩ : Sigma α) ∉ xIntro (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs})
    (hwf : XSysWF (Γ₁ ++ Γ₂))
    (hwf' : XSysWF (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ))
    (htot : XTotStratSys (Γ₁ ++ Γ₂)) :
    XTotStratBut (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
      (some ⟨τ₀, d.ctx.subst rcp'⟩) := by
  have hfr : ∀ jt ∈ d.block₁ (ι := ι) Ys rcp rcp' r, ∀ p : Sigma α,
      XItem.dedVar jt = some p → p ∉ xDed (Γ₁ ++ Γ₂) := by
    intro jt hjt p hp hc
    obtain ⟨q, hq, rfl⟩ := dedVar_of_mem_block₁ d jt hjt p hp
    exact hYnew q (List.mem_append_left _ hq)
      (Or.inl (xBound_subset_xIntro _ (xDed_subset_xBound _ hc)))
  have hlev : XLevelsOk (Γ₁ ++ Γ₂)
      (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) :=
    xLevelsOk_block (par_eq_none_of_mem_block₁ d) hfr
  intro it hit hne
  cases it with
  | pub w => trivial
  | know M t =>
    have hprov : ∃ t₀ : Val S α ι _, XItem.know M t₀ ∈ Γ₁ ++ Γ₂ := by
      rcases List.mem_append.mp hit with hj | hj
      · obtain ⟨t₀, hj', rfl⟩ := mem_know_of_mem_xSubstFo hj
        rcases List.mem_append.mp hj' with hk | hk
        · rcases List.mem_append.mp hk with hk | hk
          · exact ⟨t₀, List.mem_append_left _ hk⟩
          · refine absurd ?_ hne
            change some (⟨_, M⟩ : (υ : S.Srt) × Term S α υ) = _
            rw [eq_recipe_of_know_mem_block₁ d hk]
        · exact ⟨t₀, List.mem_append_right _ hk⟩
      · obtain ⟨q, -, heq⟩ := List.mem_map.mp hj
        exact absurd heq (by simp)
    obtain ⟨t₀, hmem⟩ := hprov
    have h2 := xTotStrat_subst hwf' hlev (xRecordOk_idSubst hwf hlev)
      (fun p hp => (hwf.xRecipeOpen_of_xRule hmem).2 (Finset.mem_coe.mpr hp))
      (htot _ hmem)
    rw [Term.subst_id] at h2
    exact h2
  | _ => trivial

/-- **Narrowing** replaces a term inside the values, and leaves every recipe alone. -/
theorem xTotStratSys_narrowing {ρ₀ : ElemRepl S α} {Γ Γ'' : XSystem S α ι}
    (hnar : List.Forall₂ (XItem.Narrows ρ₀) Γ Γ'') (hwf : XSysWF Γ)
    (hwf' : XSysWF (xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo xs μ))
    (htot : XTotStratSys Γ) :
    XTotStratSys (xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo xs μ) := by
  refine xTotStratSys_of_id hwf hwf' (xLevelsOk_narrowing hnar) (fun M t hmem => ?_) htot
  rcases List.mem_append.mp hmem with hj | hj
  · obtain ⟨t₀, hj', rfl⟩ := mem_know_of_mem_xSubstFo hj
    rcases List.mem_append.mp hj' with hk | hk
    · obtain ⟨it, hit, hnarrow⟩ := exists_mem_of_forall₂_right hnar hk
      obtain ⟨t₁, rfl⟩ := exists_val_of_narrows_know hnarrow
      exact ⟨M, t₁, hit, by rw [Term.subst_id]⟩
    · obtain ⟨i, heq⟩ := List.mem_ofFn.mp hk
      exact absurd heq (by simp)
  · obtain ⟨q, -, heq⟩ := List.mem_map.mp hj
    exact absurd heq (by simp)

/-! ### The same for the equations

Five of the six main rules leave every recipe alone, so the equations they carry over are the old
ones; `Relate`, `Discard` and the two `Context` rules each add one, which is the exception
`prop:total_strat_equations`(ii) names. -/

/-- **Relate** adds the equation between the constraint it opens and the recipe it matched. -/
theorem xTotStratEqnsBut_relate {τ : S.Srt} {X₀ : α τ} {M₀ : Term S α τ} {t₀ : Val S α ι τ}
    (hwf : XSysWF Γ)
    (hwf' : XSysWF (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]))
    (htot : XTotStratEqns Γ) :
    XTotStratEqnsBut (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀])
      (some ⟨τ, [], Term.var X₀, M₀⟩) := by
  refine xTotStratEqnsBut_of_created hwf hwf' xLevelsOk_relate (fun Zs _ M N hmem hne => ?_) htot
  rcases List.mem_append.mp hmem with hj | hj
  · exact hj
  · rcases List.mem_cons.mp hj with heq | hj
    · exact absurd heq (by simp)
    · rcases List.mem_cons.mp hj with heq | hj
      · refine absurd ?_ hne
        rw [XItem.eqn.injEq] at heq
        obtain ⟨rfl, rfl, hM, hN⟩ := heq
        rw [eq_of_heq hM, eq_of_heq hN]
        rfl
      · rcases List.mem_cons.mp hj with heq | hj
        · exact absurd heq (by simp)
        · exact absurd hj (by simp)

/-- **Discard** replaces the rule it drops by the equation between the two recipes. -/
theorem xTotStratEqnsBut_discard {τ : S.Srt} {M N : Term S α τ} {t : Val S α ι τ}
    {Γ₁ Γ₂ : XSystem S α ι} (hwf : XSysWF (Γ₁ ++ XItem.know M t :: Γ₂))
    (hwf' : XSysWF (Γ₁ ++ XItem.eqn [] N M :: Γ₂))
    (htot : XTotStratEqns (Γ₁ ++ XItem.know M t :: Γ₂)) :
    XTotStratEqnsBut (Γ₁ ++ XItem.eqn [] N M :: Γ₂) (some ⟨τ, [], N, M⟩) := by
  refine xTotStratEqnsBut_of_created hwf hwf' xLevelsOk_discard
    (fun Zs _ M' N' hmem hne => ?_) htot
  rcases List.mem_append.mp hmem with hj | hj
  · exact List.mem_append_left _ hj
  · rcases List.mem_cons.mp hj with heq | hj
    · refine absurd ?_ hne
      rw [XItem.eqn.injEq] at heq
      obtain ⟨rfl, rfl, hM, hN⟩ := heq
      rw [eq_of_heq hM, eq_of_heq hN]
      rfl
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hj)

/-- **`prop:total_strat_equations` for `Discard`**: every equation of the system it produces is
totally stratified, the one it creates included. -/
theorem xTotStratEqns_discard {τ : S.Srt} {M N : Term S α τ} {t : Val S α ι τ}
    {Γ₁ Γ₂ : XSystem S α ι} (hwf : XSysWF (Γ₁ ++ XItem.know M t :: Γ₂))
    (hwf' : XSysWF (Γ₁ ++ XItem.eqn [] N M :: Γ₂))
    (hprec : XPrec (Γ₁ ++ XItem.know M t :: Γ₂) N M)
    (htot : XTotStratSys (Γ₁ ++ XItem.know M t :: Γ₂))
    (htote : XTotStratEqns (Γ₁ ++ XItem.know M t :: Γ₂)) :
    XTotStratEqns (Γ₁ ++ XItem.eqn [] N M :: Γ₂) := by
  refine xTotStratEqns_of_but (xTotStratEqnsBut_discard hwf hwf' htote) ?_
  have hknow : XItem.know M t ∈ Γ₁ ++ XItem.know M t :: Γ₂ :=
    List.mem_append_right _ (List.mem_cons_self ..)
  have hf := forall₂_replace (Γ₁ := Γ₁) (Γ₂ := Γ₂) (it := XItem.know M t)
    (it' := XItem.eqn [] N M) rfl rfl
  exact xTotStratEqn_congr
    (fun q => parLevel_forall₂ (List.Forall₂.imp (fun _ _ hit => hit.1) hf) q)
    (fun p => dedLevel_forall₂ hf p) (xTotStratEqn_of_prec hprec (htot _ hknow))


/-- **Total stratification, of the rules and of the equations, along a run of `Discard` steps.** -/
theorem xTotStratSys_of_discardStar {Γ Γ' : XSystem S α ι} (hwf : XSysWF Γ)
    (hrun : XDiscardStar Γ Γ') (htot : XTotStratSys Γ) : XTotStratSys Γ' := by
  induction hrun with
  | refl => exact htot
  | @tail Δ Θ hrun hstep ih =>
    have hwfΔ : XSysWF Δ := xSysWF_of_discardStar hwf hrun
    cases hstep with
    | mk hded hN hprec => exact xTotStratSys_discard hwfΔ (hwfΔ.discard hN) ih

theorem xTotStratEqns_of_discardStar {Γ Γ' : XSystem S α ι} (hwf : XSysWF Γ)
    (hrun : XDiscardStar Γ Γ') (htot : XTotStratSys Γ) (htote : XTotStratEqns Γ) :
    XTotStratEqns Γ' := by
  induction hrun with
  | refl => exact htote
  | @tail Δ Θ hrun hstep ih =>
    have hwfΔ : XSysWF Δ := xSysWF_of_discardStar hwf hrun
    have htotΔ : XTotStratSys Δ := xTotStratSys_of_discardStar hwf hrun htot
    cases hstep with
    | mk hded hN hprec =>
      exact xTotStratEqns_discard hwfΔ (hwfΔ.discard hN) hprec htotΔ ih

/-- **Constrain** adds none: the equation it solves is a first-order one. -/
theorem xTotStratEqns_constrain {τ : S.Srt} {u v : Val S α ι τ} {Γ₁ Γ₂ : XSystem S α ι}
    (hwf : XSysWF (Γ₁ ++ XItem.eq u v :: Γ₂))
    (hwf' : XSysWF (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ))
    (htot : XTotStratEqns (Γ₁ ++ XItem.eq u v :: Γ₂)) :
    XTotStratEqns (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) := by
  refine xTotStratEqns_of_none (xTotStratEqnsBut_of_created hwf hwf' xLevelsOk_constrain
    (fun Zs _ M N hmem _ => ?_) htot)
  rcases List.mem_append.mp hmem with hj | hj
  · have hj' := mem_eqn_of_mem_xSubstFo hj
    rcases List.mem_append.mp hj' with hk | hk
    · rcases List.mem_append.mp hk with hk | hk
      · exact List.mem_append_left _ hk
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hk)
    · simp at hk
  · obtain ⟨q, -, heq⟩ := List.mem_map.mp hj
    exact absurd heq (by simp)

/-- **Narrowing** adds none either, and leaves the recipes of the old ones alone. -/
theorem xTotStratEqns_narrowing {ρ₀ : ElemRepl S α} {Γ Γ'' : XSystem S α ι}
    (hnar : List.Forall₂ (XItem.Narrows ρ₀) Γ Γ'') (hwf : XSysWF Γ)
    (hwf' : XSysWF (xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo xs μ))
    (htot : XTotStratEqns Γ) :
    XTotStratEqns (xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo xs μ) := by
  exact xTotStratEqns_of_none (xTotStratEqnsBut_of_created hwf hwf' (xLevelsOk_narrowing hnar)
    (fun _ _ _ _ hmem _ => eqn_mem_of_narrowing hnar hmem) htot)

/-- **Context-2** adds the equation between the two readings of its decomposition. -/
theorem xTotStratEqnsBut_context₂ {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    {ctx' : Term S (Hole S α) τ₀} {Γ₁ Γ₂ : XSystem S α ι}
    (hYnew : ∀ q ∈ d.ys ++ d.zs,
      (⟨q.1, Ys q⟩ : Sigma α) ∉ xIntro (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs})
    (hwf : XSysWF (Γ₁ ++ Γ₂))
    (hwf' : XSysWF (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ))
    (htot : XTotStratEqns (Γ₁ ++ Γ₂)) :
    XTotStratEqnsBut (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ)
      (some ⟨τ₀, d.binders Ys, d.ctx.subst rcp, ctx'.subst rcp⟩) := by
  refine xTotStratEqnsBut_of_created hwf hwf'
    (xLevelsOk_block (par_eq_none_of_mem_block₂ d) (fun jt hjt p hp hc => ?_))
    (fun Zs _ M N hmem hne => ?_) htot
  · obtain ⟨q, hq, rfl⟩ := dedVar_of_mem_block₂ d jt hjt p hp
    exact hYnew q (List.mem_append_left _ hq)
      (Or.inl (xBound_subset_xIntro _ (xDed_subset_xBound _ hc)))
  · rcases List.mem_append.mp hmem with hj | hj
    · have hj' := mem_eqn_of_mem_xSubstFo hj
      rcases List.mem_append.mp hj' with hk | hk
      · rcases List.mem_append.mp hk with hk | hk
        · exact List.mem_append_left _ hk
        · refine absurd ?_ hne
          rw [Decomp.block₂] at hk
          rcases List.mem_append.mp hk with hm | hm
          · rcases List.mem_append.mp hm with hm | hm
            · obtain ⟨q, -, heq⟩ := List.mem_map.mp hm
              exact absurd heq (by simp)
            · obtain ⟨q, -, heq⟩ := List.mem_map.mp hm
              exact absurd heq (by simp)
          · obtain heq : (XItem.eqn Zs M N : XItem S α ι)
                = XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (ctx'.subst rcp) := by simpa using hm
            rw [XItem.eqn.injEq] at heq
            obtain ⟨rfl, rfl, hM, hN⟩ := heq
            rw [eq_of_heq hM, eq_of_heq hN]
            rfl
      · exact List.mem_append_right _ hk
    · obtain ⟨q, -, heq⟩ := List.mem_map.mp hj
      exact absurd heq (by simp)

/-- **Context-1** adds the same equation, beside the rule it derives. -/
theorem xTotStratEqnsBut_context₁ {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l)
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α}
    {Γ₁ Γ₂ : XSystem S α ι}
    (hYnew : ∀ q ∈ d.ys ++ d.zs,
      (⟨q.1, Ys q⟩ : Sigma α) ∉ xIntro (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs})
    (hwf : XSysWF (Γ₁ ++ Γ₂))
    (hwf' : XSysWF (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ))
    (htot : XTotStratEqns (Γ₁ ++ Γ₂)) :
    XTotStratEqnsBut (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
      (some ⟨τ₀, d.binders Ys, d.ctx.subst rcp, d.ctx.subst rcp'⟩) := by
  refine xTotStratEqnsBut_of_created hwf hwf'
    (xLevelsOk_block (par_eq_none_of_mem_block₁ d) (fun jt hjt p hp hc => ?_))
    (fun Zs _ M N hmem hne => ?_) htot
  · obtain ⟨q, hq, rfl⟩ := dedVar_of_mem_block₁ d jt hjt p hp
    exact hYnew q (List.mem_append_left _ hq)
      (Or.inl (xBound_subset_xIntro _ (xDed_subset_xBound _ hc)))
  · rcases List.mem_append.mp hmem with hj | hj
    · have hj' := mem_eqn_of_mem_xSubstFo hj
      rcases List.mem_append.mp hj' with hk | hk
      · rcases List.mem_append.mp hk with hk | hk
        · exact List.mem_append_left _ hk
        · refine absurd ?_ hne
          rw [Decomp.block₁] at hk
          rcases List.mem_append.mp hk with hm | hm
          · rcases List.mem_append.mp hm with hm | hm
            · obtain ⟨q, -, heq⟩ := List.mem_map.mp hm
              exact absurd heq (by simp)
            · obtain ⟨q, -, heq⟩ := List.mem_map.mp hm
              exact absurd heq (by simp)
          · rcases List.mem_cons.mp hm with heq | hm
            · exact absurd heq (by simp)
            · obtain heq : (XItem.eqn Zs M N : XItem S α ι)
                  = XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp') := by
                simpa using hm
              rw [XItem.eqn.injEq] at heq
              obtain ⟨rfl, rfl, hM, hN⟩ := heq
              rw [eq_of_heq hM, eq_of_heq hN]
              rfl
      · exact List.mem_append_right _ hk
    · obtain ⟨q, -, heq⟩ := List.mem_map.mp hj
      exact absurd heq (by simp)

end MainRules

/-! ## What a deduction's recipe is made of

The `Context-1` case of `prop:total_strat_regles` rests on a step the thesis takes as evident: a
deduction `M ▷_{Φ,π} t` writes `M` as a public context over the recipes of the rules it uses and the
variables of the constraints it uses, and `t` as the same context over their values. Read on the
variables — which is all the proof uses — it is a short induction on the deduction. -/

section Ded

variable [DecidableEq (Sigma α)] {Γ : XSystem S α ι}

/-- The recipe of an environment rule is totally stratified, whichever kind of item carries it. -/
theorem xTotStrat_of_xRule (htot : XTotStratSys Γ) {τ : S.Srt} {M : Term S α τ}
    {t : Val S α ι τ} (hrule : XRule Γ M t) : XTotStrat Γ M := by
  exact htot _ hrule

variable [Kinds S]

/-- **Every variable of a deduction's recipe** is a variable of the recipe of a rule it uses — whose
variables are among the recipe's own — or the variable of a constraint it uses, whose value the
deduced value contains. -/
theorem exists_fact_of_xDed {F : Set (XFact S α ι)} :
    ∀ {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}, XDed F M t → ∀ p ∈ M.varFinset,
      ∃ G ∈ F, p ∈ (G.2.1).varFinset ∧ (G.2.1).varFinset ⊆ M.varFinset ∧
        Val.vars G.2.2 ⊆ Val.vars t := by
  intro τ M t h
  induction h with
  | @fact υ N u hmem => exact fun p hp => ⟨⟨υ, N, u⟩, hmem, hp, subset_rfl, subset_rfl⟩
  | @app υ f hf hpub Ms ts hded ih =>
    intro p hp
    rw [Term.varFinset_app, Finset.mem_biUnion] at hp
    obtain ⟨i, -, hp⟩ := hp
    obtain ⟨G, hG, hpG, hsub, hval⟩ := ih i p hp
    refine ⟨G, hG, hpG, fun q hq => ?_, fun q hq => ?_⟩
    · rw [Term.varFinset_app, Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ i, hsub hq⟩
    · rw [Val.vars_app]
      exact Set.mem_iUnion.mpr ⟨i, hval hq⟩

/-- **The heart of `prop:total_strat_regles`'s `Context-1` case.** In a pre-resolved stratified
system, a recipe that deduces — from facts whose environment rules are totally stratified — a value
the value of one rule `M₀ ▷ t₀` already carries has every variable's arity below the parameters of
the recipe and of `M₀` together: a variable of the recipe belongs to a fact it uses, whose total
stratification bounds it, or to a constraint — and then, the system being pre-resolved, that
constraint is the one `prop:inv_strat` puts below `M₀`.

The facts are a *subset* of the system's, because the `Context-1` case reads the recipe of the rule
the step has just added, which is the one rule not yet known to be totally stratified: the deduction
it bounds is the one that rule takes no part in (`XDed.restrict`). -/
theorem dedLevel_lt_of_xDed [Nonempty ι] (_hwf : XSysWF Γ) (hpre : XPreResolved Γ)
    (hstrat : XStrat Γ) {F : Set (XFact S α ι)} (hF : F ⊆ xFactsSyn Γ)
    (htot : ∀ (υ : S.Srt) (N : Term S α υ) (s : Val S α ι υ), (⟨υ, N, s⟩ : XFact S α ι) ∈ F →
      XItem.know N s ∈ Γ → XTotStrat Γ N)
    {τ₀ : S.Srt} {M₀ : Term S α τ₀} {t₀ : Val S α ι τ₀} (hrule₀ : XRule Γ M₀ t₀)
    (htot₀ : XTotStrat Γ M₀) {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ} (hded : XDed F M t)
    (hval : Val.vars t ⊆ Val.vars t₀) {p : Sigma α} (hp : p ∈ M.varFinset) :
    dedLevel Γ p < max (maxpar Γ M) (maxpar Γ M₀) := by
  classical
  obtain ⟨⟨υ, N, s⟩, hG, hpG, hsub, hvalG⟩ := exists_fact_of_xDed hded p hp
  have hbound : XTotStrat Γ N → dedLevel Γ p < max (maxpar Γ M) (maxpar Γ M₀) := by
    intro hN
    have h1 := dedLevel_lt_of_totStrat hN hpG
    have h2 : maxpar Γ N ≤ maxpar Γ M := Finset.sup_mono hsub
    have h3 : maxpar Γ M ≤ max (maxpar Γ M) (maxpar Γ M₀) := le_max_left _ _
    omega
  rcases mem_xFactsSyn_iff.mp (hF hG) with hk | ⟨X, rfl, hX⟩
  · -- a variable of an environment rule the deduction uses
    exact hbound (htot υ N s hG hk)
  · -- the variable of a constraint it uses, which the rule's value already carries
    rw [Term.varFinset_var, Finset.mem_singleton] at hpG
    dsimp only at hpG
    subst hpG
    obtain ⟨x, hx⟩ := hpre.varRhs _ hX
    subst hx
    have hxs : (⟨υ, x⟩ : Sigma α) ∈ Val.vars t₀ := by
      refine hval (hvalG ?_)
      exact Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, by
        rw [Term.varFinset_var]
        exact Finset.mem_coe.mpr (Finset.mem_singleton_self _)⟩
    obtain ⟨Z, hZcov, hZdisj⟩ := (xRuleOk_of_xRule hstrat hrule₀).2 _ hxs
    obtain ⟨jt, hjt, hjd, hjcov⟩ := hZcov
    obtain ⟨sZ, rfl⟩ := exists_val_of_dedVar hjd
    have hjcov' : (⟨υ, x⟩ : Sigma α) ∈ Val.vars sZ := hjcov
    have hpZ : (⟨υ, X⟩ : Sigma α) = Z := eq_of_covers_of_preResolved hpre hX hjt hjcov'
    have h5 : maxpar Γ M₀ ≤ max (maxpar Γ M) (maxpar Γ M₀) := le_max_right _ _
    rcases hZdisj with hin | hlt
    · have h7 := dedLevel_lt_of_totStrat htot₀ (hpZ ▸ hin :
        (⟨υ, X⟩ : Sigma α) ∈ M₀.varFinset)
      omega
    · rw [← hpZ] at hlt
      omega

/-- **A rule a constraint's derivation uses is legal at the constraint's own position.** The
constraint's recipe is legal there — that is what satisfaction says — so the parameters it needs are
bounded by what the prefix publishes; a rule the derivation uses has its recipe *inside* that one,
so the same bound holds of it, and total stratification turns the bound into **positional**
legality: the thesis' "par bonne formation de `λ`, et comme `M` est totalement stratifié". The same
bound and `prop:inv_strat`'s invariant put the constraints that cover the rule's value before the
position too. This is `lem:comp_fail`'s one line, read at a rule the derivation merely *uses* rather
than ends with, which is what the `Context` rules need of every rule their context stands over. -/
theorem xRecipeOpen_of_used {E R : Rules S α} {rc : Subst S α α}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {X₀ : α τ₀}
    {t₀ : Val S α ι τ₀} (hwf : XSysWF (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂))
    (hstrat : XStrat (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂))
    (hrc : RcOk rc (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂))
    (hsat : XSatBy E R false rc lv (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂))
    {υ : S.Srt} {M : Term S α υ} {t : Val S α ι υ}
    (hrule : XRule (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂) M t)
    (htotM : XTotStrat (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂) M)
    (hsub : (⟨υ, M.subst rc⟩ : (ν : S.Srt) × Term S α ν) ∈ (rc τ₀ X₀).subterms) :
    XRecipeOpen Γ₁ M ∧ Val.vars t ⊆ xCovered Γ₁ := by
  have hXrec : XRecipe Γ₁ (rc τ₀ X₀) := (hsat.ok_of_eq rfl).1
  have hmaxpar : maxpar (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂) M ≤ nPars Γ₁ := by
    have h1 : maxpar (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂) (rc τ₀ X₀) ≤ nPars Γ₁ :=
      (subset_xPars_iff_maxpar_le (fun p hp => by
        rw [xPars_append]
        exact Or.inl (hXrec.2 hp))).mp hXrec.2
    have h2 : maxpar (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂) (M.subst rc)
        ≤ maxpar (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂) (rc τ₀ X₀) := maxpar_le_of_mem_subterms hsub
    have h3 := maxpar_le_maxpar_subst (Γ := Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂) hrc M
    omega
  have hleg : XRecipeOpen Γ₁ M :=
    ⟨(hwf.xRecipeOpen_of_xRule hrule).1,
      subset_vars_of_totStrat (hwf.xRecipeOpen_of_xRule hrule).2 htotM hmaxpar⟩
  exact ⟨hleg, subset_xCovered_of_xRuleOk hwf (xRuleOk_of_xRule hstrat hrule) hleg.2 hmaxpar⟩

/-- **And so is every rule the constraint's derivation, read as a public context, stands over.** The
context being over the rules' own recipes, each of those sits inside the constraint's recipe, which
is the one hypothesis `xRecipeOpen_of_used` needs. This is what `exists_hole_data` and the two
`Context` rules ask of the matched rules. -/
theorem xRecipeOpen_of_pub_ctx {E R : Rules S α} {rc : Subst S α α}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {X₀ : α τ₀}
    {t₀ : Val S α ι τ₀} (hwf : XSysWF (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂))
    (hstrat : XStrat (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂))
    (htot : XTotStratSys (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂))
    (hrc : RcOk rc (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂))
    (hsat : XSatBy E R false rc lv (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂))
    {C : Term S α τ₀} {rcp : Subst S α α} {vv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (hCrec : (C.subst rcp).subst rc = rc τ₀ X₀)
    (hrules : ∀ p ∈ C.varFinset,
      XRule (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂) (rcp p.1 p.2) (vv p.1 p.2))
    {p : Sigma α} (hp : p ∈ C.varFinset) :
    XRecipeOpen Γ₁ (rcp p.1 p.2) ∧ Val.vars (vv p.1 p.2) ⊆ xCovered Γ₁ := by
  refine xRecipeOpen_of_used hwf hstrat hrc hsat (hrules p hp)
    (xTotStrat_of_xRule htot (hrules p hp)) ?_
  have h2 : (⟨p.1, rcp p.1 p.2⟩ : (ν : S.Srt) × Term S α ν) ∈ (C.subst rcp).subterms :=
    mem_subterms_of_mem_varFinset hp
  rw [← hCrec]
  exact Term.mem_subterms_subst rc h2

end Ded

/-! ## The rule a `Context-1` step derives

Once the pre-resolution phase that follows has finished, the rule the step added is totally
stratified too — which is the whole of `prop:total_strat_regles`. Its recipe is the decomposition's
context instantiated, so it is enough to bound each hole's image: at the `lᵢ` the image is the
recipe of a rule the step reused, totally stratified by the induction; at the `z_j` it is a closed
public term; and at the `yᵢ` it is whatever the phase built for the fresh constraint `Yᵢ ▷? yᵢ`,
which `dedLevel_lt_of_xDed` bounds — the rule the step derives taking no part in that deduction,
being too large to sit inside its recipe (`Decomp.not_mem_subterms_inst`, `XDed.restrict`).

The `lᵢ` also carry the one thing the thesis leaves out: a recipe with no parameter at all is *not*
totally stratified, so the step has to reuse at least one rule — `n ≥ 1` in the thesis' notation,
which its `maxpar(N₁,…,Nₘ,M₁σ,…,Mₙσ)` presupposes. -/

section Context

variable [Kinds S] [DecidableEq (Sigma α)] [Nonempty ι] {Γ Γ' : XSystem S α ι}
  {ρ ν μ : Subst S α α}

/-- **The bound on one hole's image**, read variable by variable. At the `lᵢ` the image is the
recipe of a rule the step reused, totally stratified by the induction; at the `yᵢ` it is whatever
the phase built for the fresh constraint `Yᵢ ▷? yᵢ`, and a recipe deducing a value the reused rule's
value already carries has every variable's arity below the two recipes' parameters — the rule the
step derives taking no part in that deduction, being too large to sit inside its recipe. Both the
rule and the equation a `Context` step records rest on this. -/
theorem dedLevel_lt_of_hole {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l) (hproper : d.Proper)
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' σ : Subst S (Hole S α) α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (hrules : ∀ q ∈ d.ls, XRule Γ (rcp q.1 q.2) (Val.isubst (diag μ) (tv q.1 q.2)))
    (hys : ∀ q ∈ d.ys, XItem.ded (Ys q) (Val.isubst (diag μ) (fun _ => q.2)) ∈ Γ)
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = Term.var (Ys q))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2) = Val.isubst (diag μ) (fun _ => q.2))
    (hσ : ∀ q : Sigma (Hole S α), σ q.1 q.2 = (rcp' q.1 q.2).subst ρ)
    (hrule : XRuleTo Γ Γ' ρ ν) (hcar : XCarriesDed Γ Γ' ρ ν) (hwf' : XSysWF Γ')
    (hpre' : XPreResolved Γ') (hstrat' : XStrat Γ')
    (htot' : XTotStratBut Γ' (some ⟨τ₀, d.ctx.subst σ⟩))
    {q : Sigma (Hole S α)} (hq : q ∈ d.ls ++ d.ys) {p : Sigma α}
    (hp : p ∈ (σ q.1 q.2).varFinset) : dedLevel Γ' p < maxpar Γ' (d.ctx.subst σ) := by
  classical
  -- the rule the step derives is too large to be a hole's image
  have hnotinst : ∀ q : Sigma (Hole S α), HoleIn q d.ctx →
      (⟨q.1, σ q.1 q.2⟩ : (υ : S.Srt) × Term S α υ) ≠ ⟨τ₀, d.ctx.subst σ⟩ := by
    intro q hq hc
    refine d.not_mem_subterms_inst (σ := σ) hproper hq ?_
    rw [← hc]
    exact Term.self_mem_subterms _
  -- the rules the step reuses travel, and are totally stratified
  have hruleq : ∀ q ∈ d.ls, XRule Γ' (σ q.1 q.2)
      (Val.isubst (diag ν) (Val.isubst (diag μ) (tv q.1 q.2))) := by
    intro q hq
    have h1 := hrule _ _ (hrules q hq)
    rw [hσ q, hsame q (List.mem_append_left _ hq)]
    exact h1
  have hlsHole : ∀ q ∈ d.ls, HoleIn q d.ctx := fun q hq =>
    d.holeIn_of_mem_pars (List.mem_append_left _ (List.mem_append_left _ hq))
  have htotq : ∀ q ∈ d.ls, XTotStrat Γ' (σ q.1 q.2) := fun q hq =>
    xTotStrat_of_xRule_but hwf' htot' (hruleq q hq) (hnotinst q (hlsHole q hq))
  have hqhole : HoleIn q d.ctx := d.holeIn_of_mem_pars (List.mem_append_left _ hq)
  have hle : maxpar Γ' (σ q.1 q.2) ≤ maxpar Γ' (d.ctx.subst σ) :=
    maxpar_le_subst_of_holeIn hqhole
  rcases List.mem_append.mp hq with hq' | hq'
  · -- a rule the step reuses
    have h1 := dedLevel_lt_of_totStrat (htotq q hq') hp
    omega
  · -- one of the step's own fresh constraints
    obtain ⟨q', hq'ls, y, hy, hyq'⟩ := d.ysVar q hq'
    have hσq : σ q.1 q.2 = ρ q.1 (Ys q) := by
      rw [hσ q, hsame q (List.mem_append_right _ hq'),
        hfresh q (List.mem_append_left _ hq'), Term.subst_var]
    have hded' : XDed (xFactsSyn Γ') (σ q.1 q.2)
        (Val.isubst (diag ν) (Val.isubst (diag μ) (fun _ => q.2))) := by
      have h1 := hcar (xDed_of_ded (hys q hq'))
      rw [Term.subst_var] at h1
      rw [hσq]
      exact h1
    -- the deduction uses no fact whose recipe the recipe does not contain
    have hdedF : XDed {G ∈ xFactsSyn Γ' |
          (⟨G.1, G.2.1⟩ : (υ : S.Srt) × Term S α υ) ∈ (σ q.1 q.2).subterms}
        (σ q.1 q.2) (Val.isubst (diag ν) (Val.isubst (diag μ) (fun _ => q.2))) :=
      XDed.restrict (fun G hG hsub => Set.mem_sep hG hsub) (Term.self_mem_subterms _) hded'
    have htotF : ∀ (υ : S.Srt) (N : Term S α υ) (u : Val S α ι υ),
        (⟨υ, N, u⟩ : XFact S α ι) ∈ {G ∈ xFactsSyn Γ' |
          (⟨G.1, G.2.1⟩ : (υ : S.Srt) × Term S α υ) ∈ (σ q.1 q.2).subterms} →
          XItem.know N u ∈ Γ' → XTotStrat Γ' N := by
      intro υ N u hGF hknow
      refine htot' _ hknow fun hc => ?_
      refine d.not_mem_subterms_inst (σ := σ) hproper hqhole ?_
      rw [← Option.some.inj hc]
      exact hGF.2
    -- and the value it deduces is one the reused rule's value already carries
    have hval₀ : Val.vars (Val.isubst (diag μ) (fun _ => q.2 : Val S α ι q.1))
        ⊆ Val.vars (Val.isubst (diag μ) (tv q'.1 q'.2)) := by
      rw [hunif q' hq'ls, Val.vars_isubst_diag μ (fun _ => q.2 : Val S α ι q.1),
        Val.vars_isubst_diag μ (fun _ => q'.2 : Val S α ι q'.1)]
      refine imgVars_mono fun z hz => ?_
      obtain ⟨i, hz⟩ := Set.mem_iUnion.mp hz
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      have hz' : z ∈ (q.2).varFinset := Finset.mem_coe.mp hz
      rw [hy, Term.varFinset_var, Finset.mem_singleton] at hz'
      rw [hz']
      exact Finset.mem_coe.mpr hyq'
    have hval : Val.vars (Val.isubst (diag ν)
          (Val.isubst (diag μ) (fun _ => q.2 : Val S α ι q.1)))
        ⊆ Val.vars (Val.isubst (diag ν) (Val.isubst (diag μ) (tv q'.1 q'.2))) := by
      rw [Val.vars_isubst_diag ν (Val.isubst (diag μ) (fun _ => q.2 : Val S α ι q.1)),
        Val.vars_isubst_diag ν (Val.isubst (diag μ) (tv q'.1 q'.2))]
      exact imgVars_mono hval₀
    have hmaxq' : maxpar Γ' (σ q'.1 q'.2) ≤ maxpar Γ' (d.ctx.subst σ) :=
      maxpar_le_subst_of_holeIn (hlsHole q' hq'ls)
    have h1 := dedLevel_lt_of_xDed hwf' hpre' hstrat' (fun G hG => hG.1) htotF
      (hruleq q' hq'ls) (htotq q' hq'ls) hdedF hval hp
    omega

/-- **The rule a `Context-1` step derives is totally stratified once the phase has finished**: hole
by hole, the `z_j` contributing nothing because the step puts a closed public term there — so a step
that reuses no rule offers a closed recipe, which is the case the thesis' condition leaves out. -/
theorem xTotStrat_inst_of_carries {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    (hproper : d.Proper) {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp rcp' : Subst S (Hole S α) α} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (hrules : ∀ q ∈ d.ls, XRule Γ (rcp q.1 q.2) (Val.isubst (diag μ) (tv q.1 q.2)))
    (hys : ∀ q ∈ d.ys, XItem.ded (Ys q) (Val.isubst (diag μ) (fun _ => q.2)) ∈ Γ)
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = Term.var (Ys q))
    (hzpub : ∀ q ∈ d.zs, (rcp' q.1 q.2).varFinset = ∅)
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2) = Val.isubst (diag μ) (fun _ => q.2))
    (hrule : XRuleTo Γ Γ' ρ ν) (hcar : XCarriesDed Γ Γ' ρ ν) (hwf' : XSysWF Γ')
    (hpre' : XPreResolved Γ') (hstrat' : XStrat Γ')
    (htot' : XTotStratBut Γ' (some ⟨τ₀, (d.ctx.subst rcp').subst ρ⟩)) :
    XTotStrat Γ' ((d.ctx.subst rcp').subst ρ) := by
  classical
  have hinst : (d.ctx.subst rcp').subst ρ = d.ctx.subst fun υ m => (rcp' υ m).subst ρ :=
    Term.subst_subst _ _ _
  rw [hinst] at htot' ⊢
  refine xTotStrat_of_forall fun p hp => ?_
  obtain ⟨q, hqhole, hpq⟩ := exists_holeIn_of_mem_varFinset d.ctx hp
  rcases List.mem_append.mp (d.mem_pars_of_holeIn hqhole) with hq' | hq'
  · exact dedLevel_lt_of_hole d hproper hrules hys hsame hfresh hunif (fun _ => rfl) hrule hcar
      hwf' hpre' hstrat' htot' hq' hpq
  · -- a fresh variable the recipe does not keep: the step puts a closed term there
    exfalso
    rw [Term.varFinset_subst, hzpub q hq'] at hpq
    simp at hpq

/-- **`prop:total_strat_regles`'s `Context-1` case.** The step adds a rule that need not be totally
stratified; once the pre-resolution phase that follows has reached a pre-resolved system, every
environment rule there is totally stratified again — the added one included. -/
theorem xTotStratSys_context₁ {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l) (hproper : d.Proper)
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {Γ₁ Γ₂ Θ : XSystem S α ι}
    {xs : List (Sigma α)}
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = Term.var (Ys q))
    (hzpub : ∀ q ∈ d.zs, (rcp' q.1 q.2).varFinset = ∅)
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2) = Val.isubst (diag μ) (fun _ => q.2))
    (hYnew : ∀ q ∈ d.ys ++ d.zs,
      (⟨q.1, Ys q⟩ : Sigma α) ∉ xIntro (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs})
    (hwf : XSysWF (Γ₁ ++ Γ₂)) (htot : XTotStratSys (Γ₁ ++ Γ₂))
    (hwf₂ : XSysWF (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ))
    (hstrat₂ : XStrat (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ))
    (hrun : XPreStar (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) Θ)
    (hpre : XPreResolved Θ) : XTotStratSys Θ := by
  obtain ⟨ρ, ν, hrule, hcar, htot'⟩ :=
    xTotStratBut_of_preStar hwf₂ hstrat₂ hrun (xTotStratBut_context₁ d hYnew hwf hwf₂ htot)
  simp only [Option.map_some] at htot'
  refine xTotStratSys_of_but (xSysWF_of_preStar hwf₂ hrun) htot' ?_
  refine xTotStrat_inst_of_carries d hproper (fun q hq => ?_) (fun q hq => ?_) hsame hfresh
    hzpub hunif hrule hcar (xSysWF_of_preStar hwf₂ hrun) hpre
    (xStrat_of_preStar hwf₂ hstrat₂ hrun) htot'
  · -- the rules the step reuses are rules of the system it produces
    exact mem_substFo_insert (hrules q hq)
  · -- and its fresh constraints are constraints there
    refine List.mem_append_left _ (List.mem_map.mpr
      ⟨XItem.ded (Ys q) (fun _ => q.2), ?_, rfl⟩)
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    rw [Decomp.block₁]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩))

/-! ### The equations the `Relate` and `Context` rules record -/

/-- **`prop:total_strat_equations`'s `Relate` case**: the equation between the constraint the step
opens and the recipe it matched is totally stratified once the phase has finished. The constraint's
own recipe deduces the matched rule's value, so the heart of the `Context-1` case bounds its
variables by the two recipes' parameters; a variable of the matched recipe is bounded by that rule's
own total stratification. -/
theorem xTotStratEqn_relate_of_carries {τ : S.Srt} {X₀ : α τ} {M₀ : Term S α τ}
    {t₀ : Val S α ι τ} (hX₀ : XItem.ded X₀ t₀ ∈ Γ) (hrule₀ : XRule Γ M₀ t₀)
    (hrule : XRuleTo Γ Γ' ρ ν) (hcar : XCarriesDed Γ Γ' ρ ν) (hwf' : XSysWF Γ')
    (hpre' : XPreResolved Γ') (hstrat' : XStrat Γ') (htot' : XTotStratSys Γ') :
    XTotStratEqn Γ' [] ((Term.var X₀ : Term S α τ).subst ρ) (M₀.subst ρ) := by
  have hrule₀' : XRule Γ' (M₀.subst ρ) (Val.isubst (diag ν) t₀) := hrule _ _ hrule₀
  have htot₀ : XTotStrat Γ' (M₀.subst ρ) := xTotStrat_of_xRule htot' hrule₀'
  have hded' : XDed (xFactsSyn Γ') ((Term.var X₀ : Term S α τ).subst ρ)
      (Val.isubst (diag ν) t₀) := hcar (xDed_of_ded hX₀)
  intro p hp _
  have h5 : maxpar Γ' (M₀.subst ρ)
      ≤ max (maxpar Γ' ((Term.var X₀ : Term S α τ).subst ρ)) (maxpar Γ' (M₀.subst ρ)) :=
    le_max_right _ _
  rcases Finset.mem_union.mp hp with hp | hp
  · exact dedLevel_lt_of_xDed hwf' hpre' hstrat' (subset_refl _)
      (fun _ N u _ hknow => xTotStrat_of_xRule htot' hknow) hrule₀' htot₀ hded'
      subset_rfl hp
  · have h1 := dedLevel_lt_of_totStrat htot₀ hp
    omega

/-- **`prop:total_strat_equations`'s `Context` case**: the equation between the two readings of the
decomposition is totally stratified once the phase has finished. Its free variables come from the
`lᵢ` and the `yᵢ` holes, where the two readings agree and the rule's own hole bound applies; at the
`z_j` the left reading keeps the variable the equation binds — the records of a pre-resolution phase
leave an equation's binders alone — and the right one holds a closed public term. -/
theorem xTotStratEqn_inst_of_carries {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    (hproper : d.Proper) {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp rcp' : Subst S (Hole S α) α} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (hrules : ∀ q ∈ d.ls, XRule Γ (rcp q.1 q.2) (Val.isubst (diag μ) (tv q.1 q.2)))
    (hys : ∀ q ∈ d.ys, XItem.ded (Ys q) (Val.isubst (diag μ) (fun _ => q.2)) ∈ Γ)
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = Term.var (Ys q))
    (hzpub : ∀ q ∈ d.zs, (rcp' q.1 q.2).varFinset = ∅)
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2) = Val.isubst (diag μ) (fun _ => q.2))
    (hav : SoAvoids ρ (d.binders Ys)) (hrule : XRuleTo Γ Γ' ρ ν) (hcar : XCarriesDed Γ Γ' ρ ν)
    (hwf' : XSysWF Γ') (hpre' : XPreResolved Γ') (hstrat' : XStrat Γ')
    (htot' : XTotStratBut Γ' (some ⟨τ₀, (d.ctx.subst rcp').subst ρ⟩)) :
    XTotStratEqn Γ' (d.binders Ys) ((d.ctx.subst rcp).subst ρ) ((d.ctx.subst rcp').subst ρ) := by
  classical
  have hinstR : (d.ctx.subst rcp').subst ρ = d.ctx.subst fun υ m => (rcp' υ m).subst ρ :=
    Term.subst_subst _ _ _
  have hinstL : (d.ctx.subst rcp).subst ρ = d.ctx.subst fun υ m => (rcp υ m).subst ρ :=
    Term.subst_subst _ _ _
  rw [hinstR] at htot'
  have hbound : ∀ {q : Sigma (Hole S α)}, q ∈ d.ls ++ d.ys → ∀ {p : Sigma α},
      p ∈ ((rcp' q.1 q.2).subst ρ).varFinset →
        dedLevel Γ' p < maxpar Γ' (d.ctx.subst fun υ m => (rcp' υ m).subst ρ) :=
    fun {q} hq {p} hp => dedLevel_lt_of_hole d hproper hrules hys hsame hfresh hunif (fun _ => rfl)
      hrule hcar hwf' hpre' hstrat' htot' hq hp
  have hbind : ∀ q ∈ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∈ d.binders Ys := fun q hq =>
    List.mem_map.mpr ⟨q, hq, rfl⟩
  rw [hinstR, hinstL]
  intro p hp hpZ
  have hmax : maxpar Γ' (d.ctx.subst fun υ m => (rcp' υ m).subst ρ)
      ≤ max (maxpar Γ' (d.ctx.subst fun υ m => (rcp υ m).subst ρ))
        (maxpar Γ' (d.ctx.subst fun υ m => (rcp' υ m).subst ρ)) := le_max_right _ _
  rcases Finset.mem_union.mp hp with hp | hp
  · -- a variable of the reading that keeps the bound variables
    obtain ⟨q, hqhole, hpq⟩ := exists_holeIn_of_mem_varFinset d.ctx hp
    rcases List.mem_append.mp (d.mem_pars_of_holeIn hqhole) with hq' | hq'
    · have heq : (rcp' q.1 q.2).subst ρ = (rcp q.1 q.2).subst ρ := by rw [hsame q hq']
      have h1 : dedLevel Γ' p < maxpar Γ' (d.ctx.subst fun υ m => (rcp' υ m).subst ρ) := by
        refine hbound hq' ?_
        rw [heq]
        exact hpq
      omega
    · exfalso
      rw [hfresh q (List.mem_append_right _ hq'), Term.subst_var,
        hav.1 ⟨q.1, Ys q⟩ (hbind q hq'), Term.varFinset_var, Finset.mem_singleton] at hpq
      exact hpZ (hpq ▸ hbind q hq')
  · -- and a variable of the reading the step offers
    obtain ⟨q, hqhole, hpq⟩ := exists_holeIn_of_mem_varFinset d.ctx hp
    rcases List.mem_append.mp (d.mem_pars_of_holeIn hqhole) with hq' | hq'
    · have h1 := hbound hq' hpq
      omega
    · exfalso
      rw [Term.varFinset_subst, hzpub q hq'] at hpq
      simp at hpq

/-- **The same for `Context-2`**, whose two readings instantiate two contexts with the *same*
recipes: every free variable comes from an `lᵢ` or a `yᵢ` hole of one of them, and the holes of the
second are holes of the decomposition. -/
theorem xTotStratEqn_inst₂_of_carries {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    (hproper : d.Proper) {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    {ctx' : Term S (Hole S α) τ₀} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (hrules : ∀ q ∈ d.ls, XRule Γ (rcp q.1 q.2) (Val.isubst (diag μ) (tv q.1 q.2)))
    (hys : ∀ q ∈ d.ys, XItem.ded (Ys q) (Val.isubst (diag μ) (fun _ => q.2)) ∈ Γ)
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = Term.var (Ys q))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2) = Val.isubst (diag μ) (fun _ => q.2))
    (hvars' : ∀ q : Sigma (Hole S α), HoleIn q ctx' → q ∈ d.pars)
    (hav : SoAvoids ρ (d.binders Ys)) (hrule : XRuleTo Γ Γ' ρ ν) (hcar : XCarriesDed Γ Γ' ρ ν)
    (hwf' : XSysWF Γ') (hpre' : XPreResolved Γ') (hstrat' : XStrat Γ')
    (htot' : XTotStratBut Γ' (some ⟨τ₀, (d.ctx.subst rcp).subst ρ⟩)) :
    XTotStratEqn Γ' (d.binders Ys) ((d.ctx.subst rcp).subst ρ) ((ctx'.subst rcp).subst ρ) := by
  classical
  have hinstL : (d.ctx.subst rcp).subst ρ = d.ctx.subst fun υ m => (rcp υ m).subst ρ :=
    Term.subst_subst _ _ _
  have hinstR : (ctx'.subst rcp).subst ρ = ctx'.subst fun υ m => (rcp υ m).subst ρ :=
    Term.subst_subst _ _ _
  rw [hinstL] at htot'
  have hbound : ∀ {q : Sigma (Hole S α)}, q ∈ d.ls ++ d.ys → ∀ {p : Sigma α},
      p ∈ ((rcp q.1 q.2).subst ρ).varFinset →
        dedLevel Γ' p < maxpar Γ' (d.ctx.subst fun υ m => (rcp υ m).subst ρ) :=
    fun {q} hq {p} hp => dedLevel_lt_of_hole d hproper hrules hys (fun _ _ => rfl) hfresh hunif
      (fun _ => rfl) hrule hcar hwf' hpre' hstrat' htot' hq hp
  have hbind : ∀ q ∈ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∈ d.binders Ys := fun q hq =>
    List.mem_map.mpr ⟨q, hq, rfl⟩
  rw [hinstL, hinstR]
  intro p hp hpZ
  have hmax : maxpar Γ' (d.ctx.subst fun υ m => (rcp υ m).subst ρ)
      ≤ max (maxpar Γ' (d.ctx.subst fun υ m => (rcp υ m).subst ρ))
        (maxpar Γ' (ctx'.subst fun υ m => (rcp υ m).subst ρ)) := le_max_left _ _
  have hcase : ∀ q : Sigma (Hole S α), q ∈ d.pars → p ∈ ((rcp q.1 q.2).subst ρ).varFinset →
      dedLevel Γ' p < maxpar Γ' (d.ctx.subst fun υ m => (rcp υ m).subst ρ) := by
    intro q hq hpq
    rcases List.mem_append.mp hq with hq' | hq'
    · exact hbound hq' hpq
    · exfalso
      rw [hfresh q (List.mem_append_right _ hq'), Term.subst_var,
        hav.1 ⟨q.1, Ys q⟩ (hbind q hq'), Term.varFinset_var, Finset.mem_singleton] at hpq
      exact hpZ (hpq ▸ hbind q hq')
  rcases Finset.mem_union.mp hp with hp | hp
  · obtain ⟨q, hqhole, hpq⟩ := exists_holeIn_of_mem_varFinset d.ctx hp
    have h1 := hcase q (d.mem_pars_of_holeIn hqhole) hpq
    omega
  · obtain ⟨q, hqhole, hpq⟩ := exists_holeIn_of_mem_varFinset ctx' hp
    have h1 := hcase q (hvars' q hqhole) hpq
    omega

/-! ### `prop:total_strat_equations`, rule by rule

With the phase in hand, the three rules that record an equation are closed: `Relate`'s constraint
deduces the value of the rule it matched, and the `Context` rules' equation is the pair of readings
of their decomposition. -/

/-- **`prop:total_strat_equations`'s `Relate` case**, on the whole system: after the pre-resolution
phase that follows the step, every equation is totally stratified again. -/
theorem xTotStratEqns_relate {τ : S.Srt} {X₀ : α τ} {M₀ : Term S α τ} {t₀ : Val S α ι τ}
    {Γ Θ : XSystem S α ι} (hrule₀ : XRule Γ M₀ t₀) (hwf : XSysWF Γ) (htot : XTotStratSys Γ)
    (htote : XTotStratEqns Γ)
    (hwf₂ : XSysWF (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]))
    (hstrat₂ : XStrat (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]))
    (hrun : XPreStar (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) Θ)
    (hpre : XPreResolved Θ) : XTotStratEqns Θ := by
  obtain ⟨ρ, ν, hrule, hcar, -, -, htot'⟩ :=
    xTotStratEqnsBut_of_preStar hwf₂ hstrat₂ hrun (xTotStratEqnsBut_relate hwf hwf₂ htote)
  simp only [Option.map_some, eqnDataSubst] at htot'
  refine xTotStratEqns_of_but htot' ?_
  have hX₀ : XItem.ded X₀ t₀
      ∈ Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀] :=
    List.mem_append_right _ (List.mem_cons_self ..)
  have hrule₀' : XRule (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀])
      M₀ t₀ := by
    exact List.mem_append_left _ hrule₀
  exact xTotStratEqn_relate_of_carries hX₀ hrule₀' hrule hcar (xSysWF_of_preStar hwf₂ hrun) hpre
    (xStrat_of_preStar hwf₂ hstrat₂ hrun)
    (xTotStratSys_of_preStar hwf₂ hstrat₂ hrun (xTotStratSys_relate hwf hwf₂ htot))

/-- **`prop:total_strat_equations`'s `Context-1` case**, on the whole system. -/
theorem xTotStratEqns_context₁ {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l)
    (hproper : d.Proper) {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp rcp' : Subst S (Hole S α) α} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {Γ₁ Γ₂ Θ : XSystem S α ι} {xs : List (Sigma α)}
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = Term.var (Ys q))
    (hzpub : ∀ q ∈ d.zs, (rcp' q.1 q.2).varFinset = ∅)
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2) = Val.isubst (diag μ) (fun _ => q.2))
    (hYnew : ∀ q ∈ d.ys ++ d.zs,
      (⟨q.1, Ys q⟩ : Sigma α) ∉ xIntro (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs})
    (hwf : XSysWF (Γ₁ ++ Γ₂)) (htot : XTotStratSys (Γ₁ ++ Γ₂))
    (htote : XTotStratEqns (Γ₁ ++ Γ₂))
    (hwf₂ : XSysWF (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ))
    (hstrat₂ : XStrat (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ))
    (hrun : XPreStar (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) Θ)
    (hpre : XPreResolved Θ) : XTotStratEqns Θ := by
  -- the rule the step derives is totally stratified in `Θ`, which is `prop:total_strat_regles`
  have htotΘ : XTotStratSys Θ := xTotStratSys_context₁ d hproper hrules hsame hfresh hzpub
    hunif hYnew hwf htot hwf₂ hstrat₂ hrun hpre
  obtain ⟨ρ, ν, hrule, hcar, -, hav, htot'⟩ := xTotStratEqnsBut_of_preStar hwf₂ hstrat₂ hrun
    (xTotStratEqnsBut_context₁ d hYnew hwf hwf₂ htote)
  simp only [Option.map_some, eqnDataSubst] at htot'
  refine xTotStratEqns_of_but htot' ?_
  have hmemeqn : XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')
      ∈ xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ := by
    refine List.mem_append_left _ (List.mem_map.mpr
      ⟨XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp'), ?_, rfl⟩)
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    rw [Decomp.block₁]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  refine xTotStratEqn_inst_of_carries d hproper (fun q hq => ?_) (fun q hq => ?_) hsame hfresh
    hzpub hunif (hav _ ⟨τ₀, _, _, hmemeqn⟩) hrule hcar (xSysWF_of_preStar hwf₂ hrun) hpre
    (xStrat_of_preStar hwf₂ hstrat₂ hrun) (fun it hit _ => htotΘ it hit)
  · -- the rules the step reuses are rules of the system it produces
    exact mem_substFo_insert (hrules q hq)
  · -- and its fresh constraints are constraints there
    refine List.mem_append_left _ (List.mem_map.mpr
      ⟨XItem.ded (Ys q) (fun _ => q.2), ?_, rfl⟩)
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    rw [Decomp.block₁]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩))

/-- **`prop:total_strat_equations`'s `Context-2` case**, on the whole system. -/
theorem xTotStratEqns_context₂ {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    (hproper : d.Proper) {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    {ctx' : Term S (Hole S α) τ₀} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {Γ₁ Γ₂ Θ : XSystem S α ι} {xs : List (Sigma α)}
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = Term.var (Ys q))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2) = Val.isubst (diag μ) (fun _ => q.2))
    (hvars' : ∀ q : Sigma (Hole S α), HoleIn q ctx' → q ∈ d.pars)
    (hYnew : ∀ q ∈ d.ys ++ d.zs,
      (⟨q.1, Ys q⟩ : Sigma α) ∉ xIntro (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs})
    (hwf : XSysWF (Γ₁ ++ Γ₂)) (htot : XTotStratSys (Γ₁ ++ Γ₂))
    (htote : XTotStratEqns (Γ₁ ++ Γ₂))
    (hwf₂ : XSysWF (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ))
    (hstrat₂ : XStrat (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ))
    (hrun : XPreStar (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) Θ)
    (hpre : XPreResolved Θ) : XTotStratEqns Θ := by
  have htotΘ : XTotStratSys Θ := xTotStratSys_of_preStar hwf₂ hstrat₂ hrun
    (xTotStratSys_context₂ d hYnew hwf hwf₂ htot)
  obtain ⟨ρ, ν, hrule, hcar, -, hav, htot'⟩ := xTotStratEqnsBut_of_preStar hwf₂ hstrat₂ hrun
    (xTotStratEqnsBut_context₂ d hYnew hwf hwf₂ htote)
  simp only [Option.map_some, eqnDataSubst] at htot'
  refine xTotStratEqns_of_but htot' ?_
  have hmemeqn : XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (ctx'.subst rcp)
      ∈ xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ := by
    refine List.mem_append_left _ (List.mem_map.mpr
      ⟨XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (ctx'.subst rcp), ?_, rfl⟩)
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    rw [Decomp.block₂]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  refine xTotStratEqn_inst₂_of_carries d hproper (fun q hq => ?_) (fun q hq => ?_) hfresh
    hunif hvars' (hav _ ⟨τ₀, _, _, hmemeqn⟩) hrule hcar (xSysWF_of_preStar hwf₂ hrun) hpre
    (xStrat_of_preStar hwf₂ hstrat₂ hrun) (fun it hit _ => htotΘ it hit)
  · exact mem_substFo_insert (hrules q hq)
  · refine List.mem_append_left _ (List.mem_map.mpr
      ⟨XItem.ded (Ys q) (fun _ => q.2), ?_, rfl⟩)
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    rw [Decomp.block₂]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩))

/-- **`cor:appl_context`'s bound at the designated constraint's own arity.** This is the cut the
phase a `Context` step opens runs at, and the thesis takes it at `k' = ar(X₀)` (`cor:appl_context`):
everything a further pre-resolution step could touch is a variable of the recipe the step offered,
and so has arity at most `maxar` of it, or has arity strictly below what that recipe needs in
parameters — and both readings are bounded by `ar(X₀)`.

Read at the block abstractly, the two `Context` rules inserting different ones: all it asks is that
the block publish no parameter, that its only constraints be the decomposition's own, and that it
bind nothing the system already mentions. The recipe the step offers is `d.ctx.subst rcp'`, where
`rcp'` carries a matched rule's recipe at each hole of `d.ls` and, at the others, either a fresh
second-order variable or a closed term — which is the one place `Context-1` differs, its `z_j` holes
taking closed public terms. -/
theorem dedLevel_xVnps_le_context {Γ₁ Γ₂ Θ : XSystem S α ι} {τ₀ : S.Srt} {X₀ : α τ₀}
    {t₀ : Val S α ι τ₀} {ν₀ : S.Srt} {l : Term S α ν₀} (d : Decomp l)
    {rcp rcp' : Subst S (Hole S α) α} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {xs : List (Sigma α)}
    (hpre : XPreResolved (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂))
    (hstrat : XStrat (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂))
    (hwf : XSysWF (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂))
    (hpar : ∀ jt ∈ Θ, XItem.par jt = none)
    (hblockded : ∀ (ν : S.Srt) (Y : α ν) (u : Val S α ι ν), XItem.ded Y u ∈ Θ →
      XItem.ded Y u ∈ d.constraints (ι := ι) Ys)
    (hblockvars : ∀ jt ∈ Θ, ∀ z : Sigma α, XItem.dedVar jt = some z →
      z ∉ xVars (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = Term.var (Ys q))
    (hleg : ∀ q ∈ d.ls, XRecipeOpen Γ₁ (rcp q.1 q.2))
    (hyz : ∀ q ∈ d.ys ++ d.zs, (rcp' q.1 q.2).varFinset = ∅ ∨
      ∃ y : α q.1, rcp' q.1 q.2 = Term.var y ∧
        (⟨q.1, y⟩ : Sigma α) ∉ xVars (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hμvars : ∀ p ∈ xs, ∀ r ∈ (μ p.1 p.2).varFinset,
      ∃ q ∈ d.ls, r ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset,
      p ∉ xValVars (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂)) :
    ∀ p ∈ xVnps (xSubstFo μ (Γ₁ ++ Θ ++ XItem.ded X₀ t₀ :: Γ₂) ++ xRecordsFo xs μ),
      dedLevel (xSubstFo μ (Γ₁ ++ Θ ++ XItem.ded X₀ t₀ :: Γ₂) ++ xRecordsFo xs μ) p
        ≤ dedLevel (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂) (⟨τ₀, X₀⟩ : Sigma α) := by
  intro p hp
  have hX₀d : (⟨τ₀, X₀⟩ : Sigma α) ∈ xDed (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂) :=
    List.mem_map.mpr ⟨_, List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
  have hblockfresh : ∀ jt ∈ Θ, ∀ z : Sigma α,
      XItem.dedVar jt = some z → z ∉ xDed (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂) :=
    fun jt hjt z hz hc => hblockvars jt hjt z hz
      (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ hc)))
  -- the recipes the holes of `d.ls` carry are legal at the insertion point under `rcp'` too
  have hleg' : ∀ q ∈ d.ls, XRecipeOpen Γ₁ (rcp' q.1 q.2) := by
    intro q hq
    rw [hsame q (List.mem_append_left _ hq)]
    exact hleg q hq
  have hdisj : ∀ z ∈ xPars Γ₁, z ∉ xDed (Γ₁ ++ Θ ++ XItem.ded X₀ t₀ :: Γ₂) := by
    intro z hz hc
    have hzΓ : z ∈ xPars (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂) := by
      rw [xPars_append]
      exact Or.inl hz
    rw [xDed_append, xDed_append] at hc
    rcases hc with (h | h) | h
    · exact hwf.not_mem_xDed hzΓ (by rw [xDed_append]; exact Or.inl h)
    · obtain ⟨jt, hjt, hd⟩ := List.mem_map.mp h
      exact hblockvars jt hjt z hd (mem_xVars_of_mem_xIntro
        (xBound_subset_xIntro _ (xPars_subset_xBound _ hzΓ)))
    · exact hwf.not_mem_xDed hzΓ (by rw [xDed_append]; exact Or.inr h)
  have hX₀Γ₁ : (⟨τ₀, X₀⟩ : Sigma α) ∉ xDed Γ₁ :=
    (not_mem_xDed_of_dedVar (it := XItem.ded X₀ t₀) hwf rfl).1
  have hlevX₀ : dedLevel (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂) (⟨τ₀, X₀⟩ : Sigma α) = nPars Γ₁ :=
    dedLevel_append_ded hX₀Γ₁
  -- the two bounds on the recipe the step offers
  have hmaxar : maxar (xSubstFo μ (Γ₁ ++ Θ ++ XItem.ded X₀ t₀ :: Γ₂) ++ xRecordsFo xs μ)
        (d.ctx.subst rcp')
      ≤ dedLevel (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂) (⟨τ₀, X₀⟩ : Sigma α) := by
    rw [maxar_substFo_records, hlevX₀]
    refine maxar_ctx_subst_le d hpar hdisj hleg' (fun q hq => (hyz q hq).imp id ?_) d.ctx
      fun q hq => d.mem_pars_of_holeIn hq
    rintro ⟨y, hy, hyv⟩
    refine ⟨y, hy, fun hc => hyv ?_, fun hc => hyv ?_⟩
    · exact mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _
        (by rw [xDed_append]; exact Or.inl hc)))
    · exact mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _
        (by rw [xDed_append]; exact Or.inr hc)))
  have hmaxpar : maxpar (xSubstFo μ (Γ₁ ++ Θ ++ XItem.ded X₀ t₀ :: Γ₂) ++ xRecordsFo xs μ)
        (d.ctx.subst rcp')
      ≤ dedLevel (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂) (⟨τ₀, X₀⟩ : Sigma α) := by
    rw [maxpar_insert_substFo hpar]
    refine maxpar_ctx_subst_le d hwf hleg' (fun q hq => (hyz q hq).imp id ?_) d.ctx
      fun q hq => d.mem_pars_of_holeIn hq
    rintro ⟨y, hy, hyv⟩
    exact ⟨y, hy, fun hc => hyv (mem_xVars_of_mem_xIntro
      (xBound_subset_xIntro _ (xPars_subset_xBound _ hc)))⟩
  rcases xPrec_xVnps_context d hpre hstrat hblockded hpar hblockfresh
      hrules hsame hfresh hsupp hxs hμvars hqfresh p hp with hvar | hlt
  · exact le_trans (dedLevel_le_maxar hvar) hmaxar
  · omega

/-- **At `Context-2`'s block**, where the step offers the decomposition's context read at the very
recipes it matched. -/
theorem dedLevel_xVnps_le_context₂ {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {X₀ : α τ₀}
    {t₀ : Val S α ι τ₀} {ν₀ : S.Srt} {l : Term S α ν₀} (d : Decomp l)
    {ctx' : Term S (Hole S α) ν₀} {rcp : Subst S (Hole S α) α}
    {Ys : (q : Sigma (Hole S α)) → α q.1}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {xs : List (Sigma α)}
    (hpre : XPreResolved (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂))
    (hstrat : XStrat (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂))
    (hwf : XSysWF (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = Term.var (Ys q))
    (hleg : ∀ q ∈ d.ls, XRecipeOpen Γ₁ (rcp q.1 q.2))
    (hYΓ : ∀ q ∈ d.ys ++ d.zs,
      (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hμvars : ∀ p ∈ xs, ∀ r ∈ (μ p.1 p.2).varFinset,
      ∃ q ∈ d.ls, r ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset,
      p ∉ xValVars (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂)) :
    ∀ p ∈ xVnps (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ XItem.ded X₀ t₀ :: Γ₂)
        ++ xRecordsFo xs μ),
      dedLevel (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ XItem.ded X₀ t₀ :: Γ₂)
          ++ xRecordsFo xs μ) p
        ≤ dedLevel (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂) (⟨τ₀, X₀⟩ : Sigma α) :=
  by
  refine dedLevel_xVnps_le_context d hpre hstrat hwf (par_eq_none_of_mem_block₂ d)
    (fun _ _ _ hu => ?_) (fun jt hjt z hz => ?_) hrules (fun _ _ => rfl) hfresh hleg
    (fun q hq => Or.inr ⟨Ys q, hfresh q hq, hYΓ q hq⟩) hsupp hxs hμvars hqfresh
  · rw [Decomp.block₂] at hu
    rcases List.mem_append.mp hu with hj | hj
    · rcases List.mem_append.mp hj with hj | hj
      · exact hj
      · rw [Decomp.norms] at hj
        obtain ⟨q, -, hq⟩ := List.mem_map.mp hj
        exact absurd hq (by simp)
    · exact absurd hj (by simp)
  · rw [Decomp.block₂] at hjt
    rcases List.mem_append.mp hjt with hj | hj
    · rcases List.mem_append.mp hj with hj | hj
      · rw [Decomp.constraints] at hj
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hj
        obtain rfl : (⟨q.1, Ys q⟩ : Sigma α) = z := by simpa [XItem.dedVar] using hz
        exact hYΓ q (List.mem_append_left _ hq)
      · rw [Decomp.norms] at hj
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp hj
        exact absurd hz (by simp [XItem.dedVar])
    · obtain rfl : jt = XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (ctx'.subst rcp) := by
        simpa using hj
      exact absurd hz (by simp [XItem.dedVar])

/-- **And at `Context-1`'s**, where the holes it drops take closed public terms instead — which
contribute nothing to either bound, and are the case the thesis' condition leaves out. -/
theorem dedLevel_xVnps_le_context₁ {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {X₀ : α τ₀}
    {t₀ : Val S α ι τ₀} {ν₀ : S.Srt} {l r : Term S α ν₀} (d : Decomp l)
    {rcp rcp' : Subst S (Hole S α) α} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {xs : List (Sigma α)}
    (hpre : XPreResolved (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂))
    (hstrat : XStrat (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂))
    (hwf : XSysWF (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = Term.var (Ys q))
    (hzpub : ∀ q ∈ d.zs, (rcp' q.1 q.2).varFinset = ∅)
    (hleg : ∀ q ∈ d.ls, XRecipeOpen Γ₁ (rcp q.1 q.2))
    (hYΓ : ∀ q ∈ d.ys ++ d.zs,
      (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hμvars : ∀ p ∈ xs, ∀ r' ∈ (μ p.1 p.2).varFinset,
      ∃ q ∈ d.ls, r' ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset,
      p ∉ xValVars (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂)) :
    ∀ p ∈ xVnps (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ XItem.ded X₀ t₀ :: Γ₂)
        ++ xRecordsFo xs μ),
      dedLevel (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ XItem.ded X₀ t₀ :: Γ₂)
          ++ xRecordsFo xs μ) p
        ≤ dedLevel (Γ₁ ++ XItem.ded X₀ t₀ :: Γ₂) (⟨τ₀, X₀⟩ : Sigma α) := by
  refine dedLevel_xVnps_le_context d hpre hstrat hwf (par_eq_none_of_mem_block₁ d)
    (fun _ _ _ hu => mem_constraints_of_mem_block₁ d hu)
    (fun jt hjt z hz => ?_) hrules hsame hfresh hleg (fun q hq => ?_) hsupp hxs hμvars hqfresh
  · obtain ⟨q, hq, rfl⟩ := dedVar_of_mem_block₁ d jt hjt z hz
    exact hYΓ q (List.mem_append_left _ hq)
  · rcases List.mem_append.mp hq with hq' | hq'
    · refine Or.inr ⟨Ys q, ?_, hYΓ q hq⟩
      rw [hsame q (List.mem_append_right _ hq'), hfresh q hq]
    · exact Or.inl (hzpub q hq')

end Context


/-! ## `prop:total_strat_regles` and `prop:total_strat_equations`, along a standard derivation

The two propositions are stated of a system a standard derivation reaches, and a standard derivation
is a sequence of *phases*: a main rule on a pre-resolved system, then pre-resolution to the end. The
rule cases above are exactly one phase each, so the statement follows by induction on the phases —
an initial system having no environment rule but its own parameters, and no equation at all.
-/

section Std

variable [DecidableEq (Sigma α)] {R : Rules S α}

/-- And it has no equation. -/
theorem xTotStratEqns_ofCSystem {Γ₀ : CSystem S α ι} : XTotStratEqns (ofCSystem Γ₀) := by
  intro it hit
  obtain ⟨jt, -, hmem⟩ := List.mem_flatMap.mp hit
  cases jt <;>
    (simp only [ofItem, List.mem_cons, List.not_mem_nil, or_false] at hmem) <;>
    (rcases hmem with rfl | rfl) <;> trivial

variable [Kinds S]

/-- An initial system's environment rules are its parameters. -/
theorem xTotStratSys_ofCSystem {Γ₀ : CSystem S α ι} (hwf : XSysWF (ofCSystem Γ₀)) :
    XTotStratSys (ofCSystem Γ₀) := by
  intro it hit
  obtain ⟨jt, hjt, hmem⟩ := List.mem_flatMap.mp hit
  cases jt with
  | pub w t =>
    simp only [ofItem, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · trivial
    · exact totStratOk_pub hwf (List.mem_flatMap.mpr ⟨_, hjt, by simp [ofItem]⟩)
  | _ =>
    simp only [ofItem, List.mem_singleton] at hmem
    subst hmem
    trivial

variable [Nonempty ι]

/-- **`prop:total_strat_regles` and `prop:total_strat_equations`.** Along a standard derivation from
an initial system, every environment rule and every equation of a pre-resolved system reached is
totally stratified: the rule or the equation a `Context` or `Relate` step creates is the one
exception, and the pre-resolution phase that follows the step is what removes it. -/
theorem xTotStrat_of_stdStar {Γ₀ : CSystem S α ι} (hwf₀ : SysWF Γ₀) {Λ : XSystem S α ι}
    (hstd : XStdStar R (ofCSystem Γ₀) Λ) (hpre : XPreResolved Λ) :
    XTotStratSys Λ ∧ XTotStratEqns Λ := by
  -- the `Discard` run that closes a phase keeps both, so each case may be read at its end
  have hpush : ∀ {Λ₁ Λ₂ : XSystem S α ι}, XSysWF Λ₁ → XDiscardStar Λ₁ Λ₂ →
      XTotStratSys Λ₁ ∧ XTotStratEqns Λ₁ → XTotStratSys Λ₂ ∧ XTotStratEqns Λ₂ := by
    intro Λ₁ Λ₂ hwf₁ hdisc h
    exact ⟨xTotStratSys_of_discardStar hwf₁ hdisc h.1,
      xTotStratEqns_of_discardStar hwf₁ hdisc h.1 h.2⟩
  induction hstd with
  | start hdisc =>
    exact hpush (xSysWF_ofCSystem hwf₀) hdisc
      ⟨xTotStratSys_ofCSystem (xSysWF_ofCSystem hwf₀), xTotStratEqns_ofCSystem⟩
  | @phase Δ Θ Λ₁ Λ' h hpreΔ hstep hrun hres hdisc ih =>
    obtain ⟨htot, htote⟩ := ih hpreΔ
    refine hpush (xSysWF_of_derivation hwf₀
      ((h.toTransStar.tail (.main hstep)).trans hrun.toTransStar)) hdisc ?_
    have hwf : XSysWF Δ := xSysWF_of_derivation hwf₀ h.toTransStar
    have hstrat : XStrat Δ := xStrat_of_derivation hwf₀ h.toTransStar
    have hwfΘ : XSysWF Θ := xSysWF_of_derivation hwf₀ (h.toTransStar.tail (.main hstep))
    have hstratΘ : XStrat Θ := xStrat_of_derivation hwf₀ (h.toTransStar.tail (.main hstep))
    -- the equations of a system the run reaches, given those of the system it starts from
    have hrunEqns : XTotStratEqns Θ → XTotStratEqns Λ₁ := by
      intro h₀
      obtain ⟨ρ, ν, -, -, -, -, h₁⟩ :=
        xTotStratEqnsBut_of_preStar (e := none) hwfΘ hstratΘ hrun (xTotStratEqnsBut_of_eqns h₀)
      exact xTotStratEqns_of_none (by simpa using h₁)
    cases hstep with
    | @narrowing Δ Γ'' ρ₀ l μ xs hR hl hrvars hunif hnar =>
      exact ⟨xTotStratSys_of_preStar hwfΘ hstratΘ hrun
          (xTotStratSys_narrowing hnar hwf hwfΘ htot),
        hrunEqns (xTotStratEqns_narrowing hnar hwf hwfΘ htote)⟩
    | @constrain Γ₁ Γ₂ τ u v μ xs hunif =>
      exact ⟨xTotStratSys_of_preStar hwfΘ hstratΘ hrun (xTotStratSys_constrain hwf hwfΘ htot),
        hrunEqns (xTotStratEqns_constrain hwf hwfΘ htote)⟩
    | @relate Δ τ X₀ M₀ t₀ hrule hX₀ =>
      exact ⟨xTotStratSys_of_preStar hwfΘ hstratΘ hrun (xTotStratSys_relate hwf hwfΘ htot),
        xTotStratEqns_relate hrule hwf htot htote hwfΘ hstratΘ hrun hres⟩
    | @discard Γ₁ Γ₂ τ M N t hded hN hprec =>
      exact ⟨xTotStratSys_of_preStar hwfΘ hstratΘ hrun (xTotStratSys_discard hwf hwfΘ htot),
        hrunEqns (xTotStratEqns_discard hwf hwfΘ hprec htot htote)⟩
    | @context₁ Γ₁ Γ₂ τ₀ l r hR d hproper hr rcp rcp' zc tv Ys hrules hfresh hsame hzpub hzc
        hzfix μ xs hunif hμ hsupp hxs hleg hcovls hYnew =>
      have hYnew' := fun q hq hc => hYnew q hq (Or.inl (((Set.mem_union ..).mp hc).imp
        mem_xVars_of_mem_xIntro id))
      exact ⟨xTotStratSys_context₁ d hproper hrules hsame hfresh
          (fun q hq => varFinset_eq_empty_of_eq_cstTerm (hzpub q hq).2)
          hunif hYnew' hwf htot hwfΘ hstratΘ hrun hres,
        xTotStratEqns_context₁ d hproper hrules hsame hfresh
          (fun q hq => varFinset_eq_empty_of_eq_cstTerm (hzpub q hq).2) hunif
          hYnew' hwf htot htote hwfΘ hstratΘ hrun hres⟩
    | @context₂ Γ₁ Γ₂ τ₀ l r hR d hproper ctx' hpub' hinst' hvars' rcp tv Ys hrules hfresh μ xs
        hunif hμ hsupp hxs hleg hcovls hYnew =>
      have hYnew' := fun q hq hc => hYnew q hq (Or.inl (((Set.mem_union ..).mp hc).imp
        mem_xVars_of_mem_xIntro id))
      exact ⟨xTotStratSys_of_preStar hwfΘ hstratΘ hrun
          (xTotStratSys_context₂ d hYnew' hwf hwfΘ htot),
        xTotStratEqns_context₂ d hproper hrules hfresh hunif hvars' hYnew' hwf htot htote hwfΘ
          hstratΘ hrun hres⟩

end Std

section MoveTransfer

variable [DecidableEq (Sigma α)] {Γ Δ : XSystem S α ι}

/-- **A recipe is totally stratified in one exactly when it is in the other**, the condition reading
the levels alone. -/
theorem xTotStrat_congr_of_levels (hpar : ∀ q : Sigma α, parLevel Δ q = parLevel Γ q)
    (hded : ∀ q : Sigma α, dedLevel Δ q = dedLevel Γ q) {τ : S.Srt} (M : Term S α τ) :
    XTotStrat Δ M ↔ XTotStrat Γ M := by
  have h1 : maxpar Δ M = maxpar Γ M := Finset.sup_congr rfl fun q _ => hpar q
  have h2 : maxar Δ M = maxar Γ M := Finset.sup_congr rfl fun q _ => hded q
  rw [XTotStrat, XTotStrat, h1, h2]

/-- **So `prop:total_strat_regles`'s excused form transports**, the items being the same ones. -/
theorem xTotStratBut_congr_of_levels (h : Γ.Perm Δ)
    (hpar : ∀ q : Sigma α, parLevel Δ q = parLevel Γ q)
    (hded : ∀ q : Sigma α, dedLevel Δ q = dedLevel Γ q)
    {e : Option ((τ : S.Srt) × Term S α τ)} (hΓ : XTotStratBut Γ e) : XTotStratBut Δ e := by
  intro it hit hne
  have hok := hΓ it (h.mem_iff.mpr hit) hne
  cases it with
  | know M t => exact (xTotStrat_congr_of_levels hpar hded M).mpr hok
  | _ => exact hok

/-- **And so does `cor:appl_relate`'s reading of the excused recipe.** -/
theorem xAwayOk_congr_of_levels (h : Γ.Perm Δ)
    (hpar : ∀ q : Sigma α, parLevel Δ q = parLevel Γ q)
    (hded : ∀ q : Sigma α, dedLevel Δ q = dedLevel Γ q)
    {e : Option ((ν : S.Srt) × Term S α ν)} (hΓ : XAwayOk Γ e) : XAwayOk Δ e := by
  intro q hq
  obtain ⟨hvnps, hpars⟩ := hΓ q hq
  refine ⟨fun Y hY => ?_, fun y hy => ?_⟩
  · have h1 : maxpar Δ q.2 = maxpar Γ q.2 := Finset.sup_congr rfl fun r _ => hpar r
    rw [h1, hded Y]
    exact hvnps Y (by rwa [xVnps_perm h])
  · rw [xPars_perm h] at *
    exact hpars y hy

end MoveTransfer

end Procedure
