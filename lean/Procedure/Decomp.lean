import Procedure.Extended
import Preliminaires.CommonContext
import Specification.Bounds

/-!
# Definition 4.5: the decompositions of a rewrite rule

The two `Context` rules of Table 4.2 rest on a way of cutting the left-hand side of a rewrite rule
in two: the part the attacker can build itself, and the parts it has to be given. A
**decomposition** of `l` is a public context `D`, with parameters `w₁,…,w_{n+p+q}`, such that
`l = D[l₁,…,lₙ,y₁,…,y_p,z₁,…,z_q]`, where the `lᵢ` are pairwise distinct non-variable terms, the
`yᵢ` are distinct variables occurring in them, and the `z_j` are distinct variables not occurring in
them. It is *proper* when `D` is not a bare parameter — when it does something.

The encoding keeps the thesis' parameters as the **variables of `D`** and its arguments as a
substitution, which is what the rest of the development already does for recipes (`RecipeIn`):
`D[…]` is `D.subst`, `param(D)` is `var(D)`, and the three groups of parameters are three lists of
variables. The terms `lᵢ`, `yᵢ` and `z_j` are then not data but *readings* of the substitution at a
parameter, which is the thesis' own remark that they "sont décrits de manière univoque par `l` et
`D`". Two decompositions equal up to a renaming of the parameters are two structures here; the
thesis identifies them, and nothing below needs the quotient.

What the `Context` rules will do with a decomposition is instantiate the same context twice: once
with the values `lᵢ` — that is `args`, and gives `l` back — and once with *recipes*, `Mᵢ` for the
`lᵢ` and fresh second-order variables for the `yᵢ` and `z_j`. `recipeIn_inst` is the statement that
the second instantiation is a legal recipe, which is where the publicity of `D` is used.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type}

/-! ## Extending the assignment at the fresh variables

The equation a `Context` rule records is `∀Z₁,…,Z_q. M ≐ M'`, and its correctness has to hold
whatever the solution puts at the `Z_j` — the recipes on one side, public closed terms on the other.
The thesis extends the assignment there ("si `λ'' = λ'‖dom(λ') ∪ {Z₁,…,Z_q}`"), and this is that
extension: the assignment changed at the variables the `z_j` are, and nowhere else.
-/

section UpdList

variable {ι : Type} [DecidableEq (Sigma α)]

/-- The assignment `lv`, changed at the variables a list of parameters stands for. -/
noncomputable def updList (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (ps : List (Sigma α))
    (zv : (p : Sigma α) → α p.1) (vs : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    ∀ τ : S.Srt, α τ → Val S α ι τ :=
  ps.foldr (fun p acc => updSubst acc (zv p) (vs p.1 p.2)) lv

/-- Off those variables it is the old assignment. -/
theorem updList_of_not_mem {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {ps : List (Sigma α)}
    {zv : (p : Sigma α) → α p.1} {vs : ∀ τ : S.Srt, α τ → Val S α ι τ} {τ : S.Srt} {y : α τ}
    (hy : ∀ p ∈ ps, (⟨τ, y⟩ : Sigma α) ≠ ⟨p.1, zv p⟩) : updList lv ps zv vs τ y = lv τ y := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have h1 : updList lv (p :: ps) zv vs = updSubst (updList lv ps zv vs) (zv p) (vs p.1 p.2) :=
      rfl
    rw [h1, updSubst_of_ne _ _ _ _ (hy p (List.mem_cons_self ..))]
    exact ih fun q hq => hy q (List.mem_cons_of_mem _ hq)

/-- At one of them it is the new value, the parameters standing for distinct variables. -/
theorem updList_of_mem {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {ps : List (Sigma α)}
    {zv : (p : Sigma α) → α p.1} {vs : ∀ τ : S.Srt, α τ → Val S α ι τ} {p : Sigma α}
    (hinj : ∀ q ∈ ps, ∀ r ∈ ps, (⟨q.1, zv q⟩ : Sigma α) = ⟨r.1, zv r⟩ → q = r) (hp : p ∈ ps) :
    updList lv ps zv vs p.1 (zv p) = vs p.1 p.2 := by
  induction ps with
  | nil => exact absurd hp (by simp)
  | cons q ps ih =>
    have h1 : updList lv (q :: ps) zv vs = updSubst (updList lv ps zv vs) (zv q) (vs q.1 q.2) :=
      rfl
    by_cases hc : (⟨p.1, zv p⟩ : Sigma α) = ⟨q.1, zv q⟩
    · obtain rfl : p = q := hinj p hp q (List.mem_cons_self ..) hc
      rw [h1, updSubst_self]
    · rw [h1, updSubst_of_ne _ _ _ _ hc]
      refine ih (fun a ha b hb => hinj a (List.mem_cons_of_mem _ ha) b
        (List.mem_cons_of_mem _ hb)) ?_
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact absurd rfl hc
      · exact hp'

end UpdList

section Decompositions

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **Definition 4.5**: a decomposition of the left-hand side `l` of a rewrite rule. The context is
`ctx`, its parameters are the three lists `ls`, `ys`, `zs` of variables, and `args` holds what they
stand for. -/
structure Decomp {τ₀ : S.Srt} (l : Term S α τ₀) where
  /-- The public context `D`. -/
  ctx : Term S α τ₀
  /-- It is public: the attacker can build it. -/
  pubCtx : PubTerm ctx
  /-- The parameters that stand for the non-variable terms `l₁,…,lₙ`. -/
  ls : List (Sigma α)
  /-- Those that stand for the variables `y₁,…,y_p` of the `lᵢ`. -/
  ys : List (Sigma α)
  /-- Those that stand for the remaining variables `z₁,…,z_q`. -/
  zs : List (Sigma α)
  /-- What the parameters stand for. -/
  args : Subst S α α
  /-- `l = D[l₁,…,lₙ,y₁,…,y_p,z₁,…,z_q]`. -/
  inst : ctx.subst args = l
  /-- The context uses no variable but its parameters. -/
  ctxVars : ∀ p ∈ ctx.varFinset, p ∈ ls ++ ys ++ zs
  /-- And it uses every one of them: `param(D)` *is* `var(D)`. -/
  varsCtx : ∀ p ∈ ls ++ ys ++ zs, p ∈ ctx.varFinset
  /-- The parameters are distinct. -/
  nodup : (ls ++ ys ++ zs).Nodup
  /-- The `lᵢ` are not variables. -/
  lsApp : ∀ p ∈ ls, ∀ x : α p.1, args p.1 p.2 ≠ .var x
  /-- And pairwise distinct. -/
  lsInj : ∀ p ∈ ls, ∀ q ∈ ls,
    (⟨p.1, args p.1 p.2⟩ : (υ : S.Srt) × Term S α υ) = ⟨q.1, args q.1 q.2⟩ → p = q
  /-- Each `yᵢ` is a variable of one of the `lᵢ`. -/
  ysVar : ∀ p ∈ ys, ∃ x : α p.1, args p.1 p.2 = .var x ∧
    ∃ q ∈ ls, (⟨p.1, x⟩ : Sigma α) ∈ (args q.1 q.2).varFinset
  /-- The variable each of the last parameters stands for, named rather than quantified: the
  thesis' `λ''` extends the assignment at exactly these, so the rules need them as data. -/
  zvar : (p : Sigma α) → α p.1
  /-- Each `z_j` is that variable. -/
  zsVar : ∀ p ∈ zs, args p.1 p.2 = .var (zvar p)
  /-- And it occurs in none of the `lᵢ`. -/
  zsFresh : ∀ p ∈ zs, ∀ q ∈ ls, (⟨p.1, zvar p⟩ : Sigma α) ∉ (args q.1 q.2).varFinset
  /-- The `yᵢ` and `z_j` are distinct variables. -/
  varInj : ∀ p ∈ ys ++ zs, ∀ q ∈ ys ++ zs,
    (⟨p.1, args p.1 p.2⟩ : (υ : S.Srt) × Term S α υ) = ⟨q.1, args q.1 q.2⟩ → p = q

namespace Decomp

variable {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)

/-- The parameters of the decomposition, in the thesis' order. -/
def pars : List (Sigma α) := d.ls ++ d.ys ++ d.zs

/-- **Proper** (Definition 4.5): the context is not a bare parameter. -/
def Proper : Prop := ∀ x : α τ₀, d.ctx ≠ .var x

/-- The variables of the `lᵢ`: the thesis' `var(l₁,…,lₙ)`. -/
def lsVars : Set (Sigma α) := ⋃ p ∈ d.ls, ↑(d.args p.1 p.2).varFinset

theorem mem_pars_of_mem_ctxVars {p : Sigma α} (hp : p ∈ d.ctx.varFinset) : p ∈ d.pars :=
  d.ctxVars p hp

theorem mem_ctxVars_of_mem_pars {p : Sigma α} (hp : p ∈ d.pars) : p ∈ d.ctx.varFinset :=
  d.varsCtx p hp

/-! ## Instantiating the context

A decomposition is used by substituting for its parameters — `args` gives `l` back, and a
substitution of recipes gives the recipe the rule offers. Only two facts are needed of it: the
instantiation respects a substitution that agrees with `args` on the parameters, and a substitution
of recipes yields a recipe.
-/

/-- The instantiation only reads the substitution at the parameters. -/
theorem inst_congr {σ : Subst S α α} (h : ∀ p ∈ d.pars, σ p.1 p.2 = d.args p.1 p.2) :
    d.ctx.subst σ = l :=
  (Term.subst_congr fun p hp => h p (d.ctxVars p hp)).trans d.inst

/-- **A substitution of recipes instantiates the context into a recipe.** -/
theorem recipeIn_inst {V : Set (Sigma α)} {σ : Subst S α α}
    (h : ∀ p ∈ d.pars, RecipeIn V (σ p.1 p.2)) : RecipeIn V (d.ctx.subst σ) :=
  recipeIn_subst d.pubCtx fun p hp => h p (d.ctxVars p hp)

/-- A proper decomposition's context has a head symbol, which is public. -/
theorem exists_head (hproper : d.Proper) :
    ∃ (f : S.Op) (hf : S.resSort f = τ₀)
      (ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)),
      d.ctx = .app f hf ts ∧ Kinds.Pub f := by
  cases hd : d.ctx with
  | var x => exact absurd hd (hproper x)
  | app f hf ts =>
    refine ⟨f, hf, ts, rfl, d.pubCtx f ?_⟩
    rw [hd]
    exact Occurs.head hf ts

/-! ## The occurs-check `Context-1` needs

A proper decomposition instantiated at its parameters is *strictly larger* than what any one
parameter became. So the recipe a `Context` rule builds cannot sit inside the recipe assigned to one
of its own fresh variables — which is how `Context-1`'s soundness knows that the rule it adds to `Φ`
takes no part in the deduction of its own new constraints.

-/

/-- **The recipe a proper decomposition builds is not a subterm of what one of its parameters
became.** -/
theorem not_mem_subterms_inst (hproper : d.Proper) {σ : Subst S α α} {p : Sigma α}
    (hp : p ∈ d.ctx.varFinset) :
    (⟨τ₀, d.ctx.subst σ⟩ : (υ : S.Srt) × Term S α υ) ∉ (σ p.1 p.2).subterms := by
  intro hc
  have hle : (d.ctx.subst σ).size ≤ (σ p.1 p.2).size := Term.size_le_of_mem_subterms hc
  obtain ⟨f, hf, ts, hctx, -⟩ := d.exists_head hproper
  rw [hctx] at hp hle
  have hlt : (σ p.1 p.2).size < ((Term.app f hf ts).subst σ).size :=
    Term.size_subst_lt_of_mem (by simpa using hp)
  omega

/-! ## What a `Context` rule inserts

Both `Context` rules insert the same three kinds of item at the position they choose — the thesis'
free arity `k`: a constraint `Yᵢ ⊩ yᵢ` for each variable of the `lᵢ`, a normalisation condition for
each `lᵢ`, and one equation between the two recipes they build. `Context-1` adds, on top, the rule
`M' ⊩ r` it derives.
-/

section Block

variable {ι : Type} (Ys : (p : Sigma α) → α p.1)

/-- The constraints `Y₁ ⊩ y₁, …, Y_p ⊩ y_p`. -/
def constraints : XSystem S α ι := d.ys.map fun p => XItem.ded (Ys p) (fun _ => d.args p.1 p.2)

/-- The normalisation conditions `l₁, …, lₙ`. -/
def norms : XSystem S α ι := d.ls.map fun p => XItem.norm (fun _ => d.args p.1 p.2)

/-- The variables `Z₁,…,Z_q` the equation binds. -/
def binders : List (Sigma α) := d.zs.map fun p => ⟨p.1, Ys p⟩

/-- The block `Context-2` inserts: the constraints, the normalisation conditions, and the equation
between the recipe for `l` and the recipe for `r`. -/
def block₂ (rcp : Subst S α α) (ctx' : Term S α τ₀) : XSystem S α ι :=
  d.constraints (ι := ι) Ys ++ d.norms ++
    [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (ctx'.subst rcp)]

/-- The block `Context-1` inserts: the same, plus the rule it derives. -/
def block₁ (rcp rcp' : Subst S α α) (r : Term S α τ₀) : XSystem S α ι :=
  d.constraints (ι := ι) Ys ++ d.norms ++
    [XItem.know (d.ctx.subst rcp') (fun _ => r),
      XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')]

@[simp] theorem xPars_constraints : xPars (d.constraints (ι := ι) Ys) = ∅ :=
  xPars_eq_empty fun it hit => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hit
    rfl

@[simp] theorem xPars_norms : xPars (d.norms (ι := ι)) = ∅ :=
  xPars_eq_empty fun it hit => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hit
    rfl

@[simp] theorem xFacts_constraints (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    xFacts rc lv (d.constraints Ys) = ∅ :=
  xFacts_eq_empty rc lv fun it hit => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hit
    rfl

@[simp] theorem xFacts_norms (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    xFacts rc lv (d.norms (ι := ι)) = ∅ :=
  xFacts_eq_empty rc lv fun it hit => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hit
    rfl

@[simp] theorem xPars_block₂ (rcp : Subst S α α) (ctx' : Term S α τ₀) :
    xPars (d.block₂ (ι := ι) Ys rcp ctx') = ∅ := by
  rw [block₂, xPars_append, xPars_append, xPars_constraints, xPars_norms,
    xPars_eq_empty (Γ := [XItem.eqn (ι := ι) (d.binders Ys) (d.ctx.subst rcp) (ctx'.subst rcp)])
      (by simp [XItem.par])]
  simp

@[simp] theorem xFacts_block₂ (rcp : Subst S α α) (ctx' : Term S α τ₀) (rc : Subst S α α)
    (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) : xFacts rc lv (d.block₂ Ys rcp ctx') = ∅ := by
  rw [block₂, xFacts_append, xFacts_append, xFacts_constraints, xFacts_norms,
    xFacts_eq_empty rc lv (Γ := [XItem.eqn (ι := ι) (d.binders Ys) (d.ctx.subst rcp)
      (ctx'.subst rcp)]) (by simp [XItem.fact])]
  simp

@[simp] theorem xPars_block₁ (rcp rcp' : Subst S α α) (r : Term S α τ₀) :
    xPars (d.block₁ (ι := ι) Ys rcp rcp' r) = ∅ := by
  rw [block₁, xPars_append, xPars_append, xPars_constraints, xPars_norms,
    xPars_eq_empty (Γ := [XItem.know (ι := ι) (d.ctx.subst rcp') (fun _ => r),
      XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')]) (by simp [XItem.par])]
  simp

/-- The one fact the block of `Context-1` offers: the rule the step derives. -/
theorem xFacts_block₁ (rcp rcp' : Subst S α α) (r : Term S α τ₀) (rc : Subst S α α)
    (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    xFacts rc lv (d.block₁ Ys rcp rcp' r) ⊆
      {(⟨τ₀, (d.ctx.subst rcp').subst rc, Val.isubst lv (fun _ => r)⟩ : XFact S α ι)} := by
  intro F hF
  rw [block₁, xFacts_append, xFacts_append, xFacts_constraints, xFacts_norms] at hF
  simp only [Set.empty_union] at hF
  obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hF
  rcases List.mem_cons.mp hit with rfl | hit
  · exact Set.mem_singleton_iff.mpr (Option.some_inj.mp hfact.symm)
  · rcases List.mem_cons.mp hit with rfl | hit
    · exact absurd hfact (by simp [XItem.fact])
    · exact absurd hit (by simp)

end Block

/-! ## The rule `Context-1` derives is redundant

This is the computation at the heart of Proposition 4.12's `Context-1` case. The recipe `M'` the
rule offers is the context instantiated with: the recipes of the known terms it matched, the fresh
constraints' recipes, and public closed terms for the `z_j`. Each of those computes — out of the
frame alone — the value the decomposition put at that parameter, so `M'` computes the context over
those values, which is `l{z ↦ c}λ`; and the rule of `R` makes that `E`-equal to `r{z ↦ c}λ = rλ`.

The substitution `zc` is the first-order side of the thesis' `{Z_j ↦ c}`: it puts at the variable
`z_j` the very term the recipe puts at the parameter, which is legitimate because a public *closed*
term is at once a recipe and a value of the algebra — and computes itself.
-/

/-- What `Context-1` asks of a right-hand side, in the form the computation uses: `r` has no
variable outside the `lᵢ`. -/
theorem varFinset_subset_lsVars {r : Term S α τ₀}
    (hr : (∃ p ∈ d.ls, (⟨τ₀, r⟩ : (υ : S.Srt) × Term S α υ) ∈ (d.args p.1 p.2).subterms) ∨
      r.varFinset = ∅) : ↑r.varFinset ⊆ d.lsVars := by
  rcases hr with ⟨p, hp, hsub⟩ | hcl
  · intro q hq
    refine Set.mem_biUnion hp (Finset.mem_coe.mpr ?_)
    exact Specification.Term.varFinset_subset_of_mem_subterms hsub (Finset.mem_coe.mp hq)
  · rw [hcl, Finset.coe_empty]
    exact Set.empty_subset _

/-- The `yᵢ` and the `z_j` are distinct variables, so the extension at the `z_j` leaves the `yᵢ`
alone. -/
theorem ne_zvar_of_mem {p : Sigma α} (hp : p ∈ d.ys) {y : α p.1} (hy : d.args p.1 p.2 = .var y)
    {q : Sigma α} (hq : q ∈ d.zs) : (⟨p.1, y⟩ : Sigma α) ≠ ⟨q.1, d.zvar q⟩ := by
  intro hc
  have hpq : p = q := by
    refine d.varInj p (List.mem_append.mpr (Or.inl hp)) q (List.mem_append.mpr (Or.inr hq)) ?_
    rw [hy, d.zsVar q hq]
    exact congrArg (fun (a : Sigma α) => (⟨a.1, (Term.var a.2 : Term S α a.1)⟩ :
      (υ : S.Srt) × Term S α υ)) hc
  have hnd : ∀ a ∈ d.ys, ∀ b ∈ d.zs, a ≠ b := by
    have h1 := d.nodup
    rw [List.append_assoc, List.nodup_append] at h1
    exact (List.nodup_append.mp h1.2.1).2.2
  exact hnd p hp q hq hpq

/-- Off the variables the `z_j` are, the extension is the old assignment — and those variables occur
in none of the `lᵢ` and in none of the `yᵢ`. -/
theorem updList_eq_of_mem_ls {ι : Type} {lv vs : ∀ τ : S.Srt, α τ → Val S α ι τ} {p : Sigma α}
    (hp : p ∈ d.ls ++ d.ys) :
    dsubst (updList lv d.zs d.zvar vs) (d.args p.1 p.2) = dsubst lv (d.args p.1 p.2) := by
  refine dsubst_congr fun υ y hq => ?_
  refine updList_of_not_mem fun q' hq' hc => ?_
  rcases List.mem_append.mp hp with hp' | hp'
  · exact d.zsFresh q' hq' p hp' (by rw [← hc]; exact hq)
  · obtain ⟨y, hy, -⟩ := d.ysVar p hp'
    rw [hy, Term.varFinset_var, Finset.mem_singleton] at hq
    exact d.ne_zvar_of_mem hp' hy hq' (by rw [← hq]; exact hc)

/-- The parameters of the last group stand for distinct variables. -/
theorem zvarInj : ∀ q ∈ d.zs, ∀ q' ∈ d.zs,
    (⟨q.1, d.zvar q⟩ : Sigma α) = ⟨q'.1, d.zvar q'⟩ → q = q' := by
  intro q hq q' hq' hc
  refine d.varInj q (List.mem_append.mpr (Or.inr hq)) q' (List.mem_append.mpr (Or.inr hq')) ?_
  rw [d.zsVar q hq, d.zsVar q' hq']
  exact congrArg (fun (a : Sigma α) => (⟨a.1, (Term.var a.2 : Term S α a.1)⟩ :
    (υ : S.Srt) × Term S α υ)) hc

/-- **A public context over values that agree with the assignment on the `lᵢ` and the `yᵢ` computes
the decomposition's own instance, under the assignment extended at the `z_j`.** This is the thesis'
`λ''`, and the computation both `Context` rules' equations rest on: `D[M₁,…,Mₙ,Y,Z]` evaluates to
`D[l₁,…,lₙ,y,z]λ'' = lλ''`, and `D'[…]` likewise to `rλ''`. -/
theorem eqv_dsubst_inst {ι : Type} {E : Rules S α} {ctx₂ t : Term S α τ₀}
    (hinst : ctx₂.subst d.args = t) (hvars : ∀ p ∈ ctx₂.varFinset, p ∈ d.pars)
    {lv vs : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (hagree : ∀ p ∈ d.ls ++ d.ys, Val.Eqv E (vs p.1 p.2) (dsubst lv (d.args p.1 p.2))) :
    Val.Eqv E (dsubst vs ctx₂) (dsubst (updList lv d.zs d.zvar vs) t) := by
  classical
  have hpar : ∀ p ∈ ctx₂.varFinset,
      Val.Eqv E (vs p.1 p.2) (dsubst (updList lv d.zs d.zvar vs) (d.args p.1 p.2)) := by
    intro p hp
    rcases List.mem_append.mp (hvars p hp) with hp' | hp'
    · rw [d.updList_eq_of_mem_ls hp']
      exact hagree p hp'
    · rw [d.zsVar p hp', dsubst_var, updList_of_mem d.zvarInj hp']
      exact Val.Eqv.refl _
  have h2 : dsubst (updList lv d.zs d.zvar vs) t
      = dsubst (compFo d.args (updList lv d.zs d.zvar vs)) ctx₂ := by
    rw [dsubst_compFo, hinst]
  rw [h2]
  exact Val.eqv_dsubst fun p hp => hpar p hp

/-- **And if the rule's right-hand side has no variable outside the `lᵢ`, the extension does not
change what it computes.** So the context over such values computes `rλ` itself — which is why the
equation `Context-1` records holds for *every* instantiation of its bound variables. -/
theorem eqv_dsubst_ctx {E R : Rules S α} {r : Term S α τ₀} {ι : Type}
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hR : (⟨τ₀, l, r⟩ : Rule S α) ∈ R)
    {lv vs : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (hagree : ∀ p ∈ d.ls ++ d.ys, Val.Eqv E (vs p.1 p.2) (dsubst lv (d.args p.1 p.2)))
    (hrvars : ↑r.varFinset ⊆ d.lsVars) :
    Val.Eqv E (dsubst vs d.ctx) (dsubst lv r) := by
  classical
  have h1 : Val.Eqv E (dsubst vs d.ctx) (dsubst (updList lv d.zs d.zvar vs) l) :=
    d.eqv_dsubst_inst d.inst (fun p hp => d.ctxVars p hp) hagree
  have h3 : Val.Eqv E (dsubst (updList lv d.zs d.zvar vs) l)
      (dsubst (updList lv d.zs d.zvar vs) r) :=
    fun i => conv_of_step_sound hRE (Step.rule (fun τ y => updList lv d.zs d.zvar vs τ y i) hR)
  have h4 : dsubst (updList lv d.zs d.zvar vs) r = dsubst lv r := by
    refine dsubst_congr fun υ y hq => ?_
    refine updList_of_not_mem fun q' hq' hc => ?_
    obtain ⟨p, hp, hqp⟩ := Set.mem_iUnion₂.mp (hrvars (by simpa using hq))
    exact d.zsFresh q' hq' p hp (by rw [← hc]; simpa using hqp)
  rw [← h4]
  exact h1.trans h3

/-- **The rule `Context-1` derives is redundant modulo `E`.** -/
theorem redundant {E R : Rules S α} {r : Term S α τ₀} {ι : Type}
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hR : (⟨τ₀, l, r⟩ : Rule S α) ∈ R)
    {F : Set (XFact S α ι)} {rcp' zc : Subst S α α}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (hded : ∀ p ∈ d.ls ++ d.ys, ∃ u, XDed F (rcp' p.1 p.2) u ∧
      Val.Eqv E u (dsubst lv (d.args p.1 p.2)))
    (hzpub : ∀ p ∈ d.zs, PubTerm (rcp' p.1 p.2) ∧ (rcp' p.1 p.2).varFinset = ∅)
    (hzc : ∀ p ∈ d.zs, (d.args p.1 p.2).subst zc = rcp' p.1 p.2)
    (hzfix : ∀ p ∈ d.ls ++ d.ys, (d.args p.1 p.2).subst zc = d.args p.1 p.2)
    (hrvars : ↑r.varFinset ⊆ d.lsVars) :
    ∃ u, XDed F (d.ctx.subst rcp') u ∧ Val.Eqv E u (dsubst lv r) := by
  classical
  -- the value each parameter's recipe computes: what the decomposition put there, `zc` applied
  set vs : ∀ τ : S.Srt, α τ → Val S α ι τ := compFo (Subst.comp d.args zc) lv with hvs
  have hpar : ∀ p ∈ d.ctx.varFinset, ∃ u, XDed F (rcp' p.1 p.2) u ∧ Val.Eqv E u (vs p.1 p.2) := by
    intro p hp
    have hvp : vs p.1 p.2 = dsubst lv ((d.args p.1 p.2).subst zc) := rfl
    rcases List.mem_append.mp (d.ctxVars p hp) with hp' | hp'
    · obtain ⟨u, hu, heqv⟩ := hded p hp'
      rw [hvp, hzfix p hp']
      exact ⟨u, hu, heqv⟩
    · obtain ⟨hpub, hcl⟩ := hzpub p hp'
      obtain ⟨u, hu, heqv⟩ := xDed_closed (E := E) (F := F) (vs := lv) hpub hcl
      have hdcl : dsubst lv (rcp' p.1 p.2) = fun _ => rcp' p.1 p.2 :=
        funext fun _ => subst_eq_self_of_varFinset_empty hcl _
      rw [hvp, hzc p hp', hdcl]
      exact ⟨u, hu, heqv⟩
  -- so the recipe computes the context over those values
  obtain ⟨u, hu, heqv⟩ := xDed_inst (E := E) (rcp := rcp') (vs := vs) d.pubCtx hpar
  refine ⟨u, hu, heqv.trans ?_⟩
  -- and the context over those values is `l{z ↦ c}λ`, which the rule makes `E`-equal to `rλ`
  have hctx : dsubst vs d.ctx = dsubst lv (l.subst zc) := by
    rw [hvs, dsubst_compFo, Term.subst_comp, d.inst]
  rw [hctx]
  have hrfix : r.subst zc = r := by
    refine Term.subst_eq_self_of_eq_var fun q hq => ?_
    obtain ⟨p, hp, hqp⟩ := Set.mem_iUnion₂.mp (hrvars (by simpa using hq))
    exact Term.eq_var_of_subst_eq_self (hzfix p (List.mem_append.mpr (Or.inl hp))) q
      (by simpa using hqp)
  have hstep : Conv E (l.subst zc) (r.subst zc) :=
    conv_of_step_sound hRE (Step.rule zc hR)
  rw [← hrfix]
  exact fun i => conv_subst hstep _

/-! ## The trivial decomposition

Every rewrite rule has one decomposition that is not proper: the context is a single parameter
standing for `l` itself. It is the one the rules exclude, and it exists exactly when `l` is not a
variable — which the conventions of §4.1 give.
-/

/-- The decomposition `l = w₁[l]`, which is never proper. -/
noncomputable def single {x : α τ₀} (hl : ∀ y : α τ₀, l ≠ .var y) : Decomp l where
  ctx := .var x
  pubCtx := pubTerm_var _
  ls := [⟨τ₀, x⟩]
  ys := []
  zs := []
  args := oneSubst x l
  inst := by rw [Term.subst_var, oneSubst_self]
  ctxVars := by simp
  varsCtx := by simp
  nodup := by simp
  lsApp := by
    intro p hp y
    rw [List.mem_singleton] at hp
    subst hp
    rw [oneSubst_self]
    exact hl y
  lsInj := by
    intro p hp q hq _
    rw [List.mem_singleton] at hp hq
    rw [hp, hq]
  ysVar := by simp
  zvar := fun p => p.2
  zsVar := by simp
  zsFresh := by simp
  varInj := by simp

theorem not_proper_single {x : α τ₀} (hl : ∀ y : α τ₀, l ≠ .var y) :
    ¬ (Decomp.single (x := x) hl).Proper := fun h => h x rfl

end Decomp


end Decompositions

/-! ## Lemma 4.6: a match of a rule against a public context comes from a decomposition

Lemma 4.6 is the converse of Definition 4.5, and the reason decompositions are the right notion:
whenever a public context over known terms is an instance of a rule's left-hand side, the two have
a **greatest common context** (`Preliminaires.exists_common_ctx`), and reading it on the rule's side
*is* a decomposition. The thesis states this with a shared context `D₀`, parameters `α₁,…` of `D`
and `α'₁,…` of `C`, and public contexts `D₁,…,D_{m₁}`; in the hole representation there is one
object, `D`, and the thesis' two equations (i) and (ii) are its two readings.

What the holes say is exactly the thesis' three "en particulier" clauses:

* at a hole whose rule side is *not* a variable, the context side is a parameter — so that `lᵢσ` is
  one of the known terms `t_j` (`q.2.1.subst ν = q.2.2.subst σ` with `q.2.1 = w`);
* at a hole whose rule side *is* a variable — a `yᵢ` or a `z_j` — the context side is a public
  context over the known terms, which is the thesis' `yᵢσ = D_k[t₁,…,t_n]`;
* and the decomposition is proper as soon as the known terms are `R`-normal (`ne_var_of_normal`).

Turning this into the `Decomp` structure above means naming the holes by variables of `α` and
listing them, which needs a fresh-variable supply and a decidable equality on terms. That step is
§4.4's business, and it is also what a decomposition *defined* on holes would make unnecessary.
-/

section Lemma46


/-- **A decomposition is proper as soon as the known terms are `R`-normal**: a single hole
would make the rule's left-hand side one of those terms, and it is a redex. -/
theorem ne_var_of_normal {R : Rules S α} {τ₀ : S.Srt} {l r : Term S α τ₀} {ν σ : Subst S α α}
    (hR : (⟨τ₀, l, r⟩ : Rule S α) ∈ R) (hnorm : ∀ (υ : S.Srt) (w : α υ), Normal R (ν υ w))
    (hl : ∀ y : α τ₀, l ≠ .var y) {D : Ctx S α τ₀} (hsnd : D.snd = l)
    (hholes : AllHoles (fun q => ((∃ w, q.2.1 = .var w) ∨ (∃ y, q.2.2 = .var y)) ∧
      q.2.1.subst ν = q.2.2.subst σ) D) :
    ∀ q : Term S α τ₀ × Term S α τ₀, D ≠ Term.var q := by
  intro q hq
  subst hq
  obtain ⟨hvar, heq'⟩ := hholes
  rcases hvar with ⟨w, hw⟩ | ⟨y, hy⟩
  · refine hnorm τ₀ w (r.subst σ) ?_
    rw [hw, Term.subst_var] at heq'
    rw [heq', Ctx.snd_var] at *
    rw [hsnd]
    exact Step.rule σ hR
  · exact hl y (by rw [← hsnd, Ctx.snd_var, hy])

variable [Kinds S]

/-- **Lemma 4.6.** A public context over known terms that is an instance of `l` shares with `l` a
context whose holes hold, on the context side, a public term, and on the rule side either a variable
or a term the known terms match. -/
theorem exists_decomp {τ₀ : S.Srt} {C l : Term S α τ₀} {ν σ : Subst S α α} (hC : PubTerm C)
    (heq : C.subst ν = l.subst σ) :
    ∃ D : Ctx S α τ₀, D.fst = C ∧ D.snd = l ∧
      AllHoles (fun q => PubTerm q.2.1 ∧
        (((∃ w, q.2.1 = .var w) ∨ (∃ y, q.2.2 = .var y)) ∧
          q.2.1.subst ν = q.2.2.subst σ)) D := by
  obtain ⟨D, hfst, hsnd, hholes⟩ := exists_common_ctx (σ := ν) (θ := σ) C l heq
  refine ⟨D, hfst, hsnd, AllHoles.and ?_ hholes⟩
  exact allHoles_occurs_fst D fun f hf => hC f (hfst ▸ hf)

end Lemma46

end Procedure
