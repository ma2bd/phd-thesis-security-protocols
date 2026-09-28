import Procedure.Extended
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
  /-- Each `z_j` is a variable of none of them. -/
  zsVar : ∀ p ∈ zs, ∃ x : α p.1, args p.1 p.2 = .var x ∧
    ∀ q ∈ ls, (⟨p.1, x⟩ : Sigma α) ∉ (args q.1 q.2).varFinset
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
  zsVar := by simp
  varInj := by simp

theorem not_proper_single {x : α τ₀} (hl : ∀ y : α τ₀, l ≠ .var y) :
    ¬ (Decomp.single (x := x) hl).Proper := fun h => h x rfl

end Decomp

end Decompositions

end Procedure
