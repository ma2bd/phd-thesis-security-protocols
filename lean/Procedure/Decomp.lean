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

**The parameters are not named here: each hole of the context *is* the term it stands for**
(`Hole S α τ = Term S α τ`, the contexts of `Preliminaires.CommonContext`). Reading every hole as
its term gives `l` back, which is the equation above; and the thesis' remark that "les termes
`l₁,…,lₙ` et les variables `y₁,…,y_p,z₁,…,z_q` sont décrits de manière univoque par `l` et `D`"
becomes a matter of definition rather than a condition to carry: two holes holding the same term are
the same hole, so the `lᵢ` are automatically distinct, the `yᵢ` and `z_j` automatically distinct
variables, and a `z_j`'s variable is recoverable from the hole itself. What is left to say is the
*split* into the three groups, which is data because the lists are what the rules insert into a
system.

This is also what makes Lemma 4.6 small: the greatest common context of a public context and `l`
(`Preliminaires.exists_common_ctx`) *is* a decomposition of `l`, read on one side.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type}

/-- A hole of a decomposition: the term it stands for. -/
abbrev Hole (S : Signature) (α : S.Srt → Type) : S.Srt → Type := fun τ => Term S α τ

/-! ## Instantiating a context whose holes are terms

Three facts about substituting at the holes, each the `AllHoles` counterpart of a `varFinset`
statement that the holes cannot have, for want of a decidable equality on terms.
-/

section Instantiate

variable {β : S.Srt → Type}

/-- **A public context over public terms is public.** -/
theorem pubTerm_subst_holes [Kinds S] {σ : Subst S β α} :
    ∀ {τ : S.Srt} {D : Term S β τ}, PubTerm D →
      AllHoles (fun q => PubTerm (σ q.1 q.2)) D → PubTerm (D.subst σ)
  | _, .var _, _, h => h
  | _, .app f hf Ds, hD, h => by
    intro g hg
    rw [Term.subst_app] at hg
    rcases hg.app_inv with rfl | ⟨i, hi⟩
    · exact hD _ (Occurs.head hf Ds)
    · exact pubTerm_subst_holes (fun g' hg' => hD g' (Occurs.arg Ds i hg')) (h i) g hi

/-- **And its variables are the variables of what stands at its holes.** -/
theorem varFinset_subst_holes [DecidableEq (Sigma α)] {σ : Subst S β α} {V : Set (Sigma α)} :
    ∀ {τ : S.Srt} {D : Term S β τ}, AllHoles (fun q => ↑(σ q.1 q.2).varFinset ⊆ V) D →
      ↑(D.subst σ).varFinset ⊆ V
  | _, .var _, h => h
  | _, .app f hf Ds, h => by
    intro p hp
    rw [Term.subst_app, Term.varFinset_app] at hp
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hp)
    exact varFinset_subst_holes (h i) (Finset.mem_coe.mpr hi)

/-- **So a context over recipes is a recipe.** -/
theorem recipeIn_subst_holes [Kinds S] [DecidableEq (Sigma α)] {σ : Subst S β α}
    {V : Set (Sigma α)} {τ : S.Srt} {D : Term S β τ} (hD : PubTerm D)
    (h : AllHoles (fun q => RecipeIn V (σ q.1 q.2)) D) : RecipeIn V (D.subst σ) :=
  ⟨pubTerm_subst_holes hD (h.mono fun _ hq => hq.1),
    varFinset_subst_holes (h.mono fun _ hq => hq.2)⟩

end Instantiate

/-! ## Reading a context as a value

The equations a `Context` rule records are read in a frame, so the context has to be read with a
*value* at each hole. That is `dsubstH`, and it composes with substitution at the holes exactly as
`dsubst` does with substitution at the variables.
-/

section DsubstH

variable {ι : Type}

/-- The context read with a value at each hole. -/
def dsubstH (vs : (q : Sigma (Hole S α)) → Val S α ι q.1) {τ : S.Srt}
    (D : Term S (Hole S α) τ) : Val S α ι τ := fun i => D.subst fun υ m => vs ⟨υ, m⟩ i

@[simp] theorem dsubstH_var (vs : (q : Sigma (Hole S α)) → Val S α ι q.1) {τ : S.Srt}
    (m : Term S α τ) : dsubstH vs (Term.var m : Term S (Hole S α) τ) = vs ⟨τ, m⟩ := rfl

@[simp] theorem dsubstH_app (vs : (q : Sigma (Hole S α)) → Val S α ι q.1) {τ : S.Srt} (f : S.Op)
    (hf : S.resSort f = τ) (Ds : (i : Fin (S.arity f)) → Term S (Hole S α) (S.argSort f i)) :
    dsubstH vs (Term.app f hf Ds) = fun j => .app f hf fun i => dsubstH vs (Ds i) j := rfl

/-- Reading the holes as terms and then as values is reading them as values. -/
theorem dsubstH_subst (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (σ : Subst S (Hole S α) α)
    {τ : S.Srt} (D : Term S (Hole S α) τ) :
    dsubstH (fun q => dsubst lv (σ q.1 q.2)) D = dsubst lv (D.subst σ) := by
  funext i
  simp only [dsubstH, dsubst, Term.subst_subst]

/-- Reading the holes as recipes, then as values, is reading them as values — with a substitution
on the recipes in between, which is how a solution reads what a rule builds. -/
theorem dsubstH_subst_comp (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (σH : Subst S (Hole S α) α)
    (rc : Subst S α α) {τ : S.Srt} (D : Term S (Hole S α) τ) :
    dsubst lv ((D.subst σH).subst rc)
      = dsubstH (fun q => dsubst lv ((σH q.1 q.2).subst rc)) D := by
  have h := dsubstH_subst lv (Subst.comp σH rc) D
  rw [Term.subst_comp] at h
  exact h.symm

/-- And it depends on the values only up to `=ᴱ`. -/
theorem eqv_dsubstH {E : Rules S α}
    {vs vs' : (q : Sigma (Hole S α)) → Val S α ι q.1} :
    ∀ {τ : S.Srt} {D : Term S (Hole S α) τ}, AllHoles (fun q => Val.Eqv E (vs q) (vs' q)) D →
      Val.Eqv E (dsubstH vs D) (dsubstH vs' D)
  | _, .var _, h => h
  | _, .app f hf Ds, h => fun j => by
    rw [dsubstH_app, dsubstH_app]
    exact conv_congr fun i => eqv_dsubstH (h i) j

/-- Instantiating the values at the holes commutes with reading the context. -/
theorem isubst_dsubstH (lv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (vs : (q : Sigma (Hole S α)) → Val S α ι q.1) {τ : S.Srt} (D : Term S (Hole S α) τ) :
    Val.isubst lv (dsubstH vs D) = dsubstH (fun q => Val.isubst lv (vs q)) D := by
  funext i
  rw [Val.isubst, dsubstH, dsubstH, Term.subst_subst]
  rfl

/-- **A public context over deducible values is deducible**, up to `=ᴱ`: the `xDed_inst` of
`Extended.lean`, read at the holes. -/
theorem xDed_inst_holes [Kinds S] {E : Rules S α} {F : Set (XFact S α ι)}
    {σ : Subst S (Hole S α) α} {vs : (q : Sigma (Hole S α)) → Val S α ι q.1} :
    ∀ {τ : S.Srt} {D : Term S (Hole S α) τ}, PubTerm D →
      AllHoles (fun q => ∃ u, XDed F (σ q.1 q.2) u ∧ Val.Eqv E u (vs q)) D →
      ∃ u, XDed F (D.subst σ) u ∧ Val.Eqv E u (dsubstH vs D)
  | _, .var _, _, h => h
  | _, .app f hf Ds, hD, h => by
    have key : ∀ i, ∃ u, XDed F ((Ds i).subst σ) u ∧ Val.Eqv E u (dsubstH vs (Ds i)) := fun i =>
      xDed_inst_holes (fun g hg => hD g (Occurs.arg Ds i hg)) (h i)
    refine ⟨fun j => .app f hf fun i => (key i).choose j, ?_,
      fun j => conv_congr fun i => (key i).choose_spec.2 j⟩
    rw [Term.subst_app]
    exact .app hf (hD f (Occurs.head hf Ds)) _ _ fun i => (key i).choose_spec.1

/-- **And exactly, when each hole's recipe derives that hole's own value**: `xDed_subst_of_pub`
read at the holes rather than at the variables, which is the form a step's offered recipe takes
when the reduct is a public context over the decomposition's holes. -/
theorem xDed_subst_holes_of_pub [Kinds S] {F : Set (XFact S α ι)} {σ : Subst S (Hole S α) α}
    {vs : (q : Sigma (Hole S α)) → Val S α ι q.1} :
    ∀ {τ : S.Srt} {D : Term S (Hole S α) τ}, PubTerm D →
      AllHoles (fun q => XDed F (σ q.1 q.2) (vs q)) D →
      XDed F (D.subst σ) (dsubstH vs D)
  | _, .var _, _, h => h
  | _, .app f hf Ds, hD, h => by
    have hval : dsubstH vs (Term.app f hf Ds)
        = fun j => Term.app f hf fun i => dsubstH vs (Ds i) j := rfl
    rw [Term.subst_app, hval]
    exact .app hf (hD f (Occurs.head hf Ds)) _ _ fun i =>
      xDed_subst_holes_of_pub (fun g hg => hD g (Occurs.arg Ds i hg)) (h i)

end DsubstH

/-! ## Extending the assignment at the variables some holes hold

The equation a `Context` rule records is `∀Z₁,…,Z_q. M ⋈ M'`, and its correctness has to hold
whatever the solution puts at the `Z_j`. The thesis extends the assignment there ("si
`λ'' = λ'‖dom(λ') ∪ {Z₁,…,Z_q}`"), and this is that extension. A hole holding a variable *names*
that variable, so the extension is a lookup rather than a fold, and no distinctness is needed:
holes holding the same variable are the same hole.
-/

section UpdHoles

variable {ι : Type}

/-- The assignment, changed at the variables the listed holes hold. -/
noncomputable def updHoles (lv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (qs : List (Sigma (Hole S α))) (vs : (q : Sigma (Hole S α)) → Val S α ι q.1) :
    ∀ τ : S.Srt, α τ → Val S α ι τ := fun τ y =>
  haveI : Decidable ((⟨τ, Term.var y⟩ : Sigma (Hole S α)) ∈ qs) := Classical.propDecidable _
  if (⟨τ, Term.var y⟩ : Sigma (Hole S α)) ∈ qs then vs ⟨τ, Term.var y⟩ else lv τ y

theorem updHoles_of_mem {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {qs : List (Sigma (Hole S α))}
    {vs : (q : Sigma (Hole S α)) → Val S α ι q.1} {τ : S.Srt} {y : α τ}
    (h : (⟨τ, Term.var y⟩ : Sigma (Hole S α)) ∈ qs) :
    updHoles lv qs vs τ y = vs ⟨τ, Term.var y⟩ := by
  classical
  simp [updHoles, h]

theorem updHoles_of_not_mem {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {qs : List (Sigma (Hole S α))}
    {vs : (q : Sigma (Hole S α)) → Val S α ι q.1} {τ : S.Srt} {y : α τ}
    (h : (⟨τ, Term.var y⟩ : Sigma (Hole S α)) ∉ qs) : updHoles lv qs vs τ y = lv τ y := by
  classical
  simp [updHoles, h]

end UpdHoles

/-! ## Fresh variables, one per hole

The two `Context` rules choose a fresh variable for each hole the rewrite rule's own variables
stand at — the thesis' `Y₁,…,Y_p`, `Z₁,…,Z_q`, "des variables fraîches d'arité `ar(X₀)`". The
holes are listed without repetition, so what the rules ask for is one variable per hole, all
distinct and all outside a finite set. -/

section FreshHoles

variable {ι : Type}

/-- **One fresh variable per hole**, pairwise distinct and outside a finite set. -/
theorem exists_fresh_holes [∀ τ : S.Srt, Infinite (α τ)] :
    ∀ (qs : List (Sigma (Hole S α))), qs.Nodup → ∀ {V : Set (Sigma α)}, V.Finite →
      ∃ Ys : (q : Sigma (Hole S α)) → α q.1, (∀ q ∈ qs, (⟨q.1, Ys q⟩ : Sigma α) ∉ V) ∧
        ∀ q ∈ qs, ∀ q' ∈ qs, (⟨q.1, Ys q⟩ : Sigma α) = ⟨q'.1, Ys q'⟩ → q = q'
  | [], _, _, _ => ⟨fun q => Classical.arbitrary (α q.1), by simp, by simp⟩
  | q :: rest, hnd, V, hV => by
    classical
    obtain ⟨hq, hndrest⟩ := List.nodup_cons.mp hnd
    obtain ⟨Ys', hfresh', hinj'⟩ := exists_fresh_holes rest hndrest hV
    -- a variable of the head hole's sort, fresh for `V` and for what the tail chose
    have hfin : ((fun q' : Sigma (Hole S α) => (⟨q'.1, Ys' q'⟩ : Sigma α)) ''
        {x : Sigma (Hole S α) | x ∈ rest}).Finite :=
      Set.Finite.image _ rest.finite_toSet
    obtain ⟨y, hy⟩ := exists_fresh_sigma (hV.union hfin) q.1
    refine ⟨fun q₀ => if h : q₀ = q then cast (congrArg α (congrArg Sigma.fst h).symm) y
      else Ys' q₀, fun q₀ hq₀ => ?_, fun q₀ hq₀ q₁ hq₁ heq => ?_⟩
    · by_cases h : q₀ = q
      · subst h
        simpa using fun hc => hy (Set.mem_union_left _ hc)
      · simp only [h, dite_false]
        exact hfresh' q₀ ((List.mem_cons.mp hq₀).resolve_left h)
    · -- the head's variable is none of the tail's, so the two holes are the same
      by_cases h₀ : q₀ = q
      · by_cases h₁ : q₁ = q
        · rw [h₀, h₁]
        · subst h₀
          simp only [dite_true, h₁, dite_false, cast_eq] at heq
          exact absurd (hy (Set.mem_union_right _ ⟨q₁, (List.mem_cons.mp hq₁).resolve_left h₁,
            heq.symm⟩)) not_false
      · by_cases h₁ : q₁ = q
        · subst h₁
          simp only [dite_true, h₀, dite_false, cast_eq] at heq
          exact absurd (hy (Set.mem_union_right _ ⟨q₀, (List.mem_cons.mp hq₀).resolve_left h₀,
            heq⟩)) not_false
        · simp only [h₀, h₁, dite_false] at heq
          exact hinj' q₀ ((List.mem_cons.mp hq₀).resolve_left h₀) q₁
            ((List.mem_cons.mp hq₁).resolve_left h₁) heq

end FreshHoles

section Holes

variable [DecidableEq (Sigma α)]

/-- **A variable of a context's instance is a variable of one of its holes**: a context holds no
variables of its own, so instantiating it introduces none. -/
theorem exists_holeIn_of_mem_varFinset :
    ∀ {τ : S.Srt} (c : Term S (Hole S α) τ) {p : Sigma α},
    p ∈ (c.subst fun _ m => m).varFinset →
    ∃ q : Sigma (Hole S α), HoleIn q c ∧ p ∈ (q.2).varFinset
  | _, .var m, p, hp => ⟨⟨_, m⟩, (holeIn_var m).mpr rfl, hp⟩
  | _, .app f hf cs, p, hp => by
    rw [Term.subst_app, Term.varFinset_app] at hp
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨q, hq, hpq⟩ := exists_holeIn_of_mem_varFinset (cs i) hi
    exact ⟨q, (holeIn_app f hf cs).mpr ⟨i, hq⟩, hpq⟩

end Holes

section Decompositions

variable [Kinds S] [DecidableEq (Sigma α)]

/-- A hole holds a variable of a term: the thesis' `yᵢ ∈ var(l₁,…,lₙ)`. -/
def HoleVarIn (q : Sigma (Hole S α)) {υ : S.Srt} (t : Term S α υ) : Prop :=
  ∃ y : α q.1, q.2 = .var y ∧ (⟨q.1, y⟩ : Sigma α) ∈ t.varFinset

/-- **Definition 4.5**: a decomposition of the left-hand side `l` of a rewrite rule. The context's
holes hold the terms they stand for, and the three lists are the thesis' three groups of
parameters. -/
structure Decomp {τ₀ : S.Srt} (l : Term S α τ₀) where
  /-- The public context `D`, over holes that hold the terms they stand for. -/
  ctx : Term S (Hole S α) τ₀
  /-- It is public: the attacker can build it. -/
  pubCtx : PubTerm ctx
  /-- Reading every hole as its term gives `l = D[l₁,…,lₙ,y₁,…,y_p,z₁,…,z_q]`. -/
  inst : ctx.subst (fun _ m => m) = l
  /-- The holes standing for the non-variable terms `l₁,…,lₙ`. -/
  ls : List (Sigma (Hole S α))
  /-- Those standing for the variables `y₁,…,y_p` of the `lᵢ`. -/
  ys : List (Sigma (Hole S α))
  /-- Those standing for the remaining variables `z₁,…,z_q`. -/
  zs : List (Sigma (Hole S α))
  /-- The three lists are the holes of the context. -/
  mem_pars : ∀ q : Sigma (Hole S α), HoleIn q ctx ↔ q ∈ ls ++ ys ++ zs
  /-- Listed once each. -/
  nodup : (ls ++ ys ++ zs).Nodup
  /-- The `lᵢ` are not variables. -/
  lsApp : ∀ q ∈ ls, ∀ y : α q.1, q.2 ≠ .var y
  /-- Each `yᵢ` is a variable of one of the `lᵢ`. -/
  ysVar : ∀ q ∈ ys, ∃ p ∈ ls, HoleVarIn q p.2
  /-- Each `z_j` is a variable of none of them. -/
  zsVar : ∀ q ∈ zs, (∃ y : α q.1, q.2 = .var y) ∧ ∀ p ∈ ls, ¬ HoleVarIn q p.2

namespace Decomp

variable {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)

/-- The holes of the decomposition, in the thesis' order. -/
def pars : List (Sigma (Hole S α)) := d.ls ++ d.ys ++ d.zs

/-- **Proper** (Definition 4.5): the context is not a bare hole. -/
def Proper : Prop := ∀ m : Term S α τ₀, d.ctx ≠ .var m

/-- The variables of the `lᵢ`: the thesis' `var(l₁,…,lₙ)`. -/
def lsVars : Set (Sigma α) := ⋃ q ∈ d.ls, ↑(q.2).varFinset

theorem mem_pars_of_holeIn {q : Sigma (Hole S α)} (hq : HoleIn q d.ctx) : q ∈ d.pars :=
  (d.mem_pars q).mp hq

theorem holeIn_of_mem_pars {q : Sigma (Hole S α)} (hq : q ∈ d.pars) : HoleIn q d.ctx :=
  (d.mem_pars q).mpr hq

/-- **A hole's own variables are variables of the term the context decomposes** — so §4.1's renaming
convention, taken at the rule, is read at every hole of the decomposition. -/
theorem varFinset_subset_of_mem_pars {q : Sigma (Hole S α)} (hq : q ∈ d.pars) :
    ↑(q.2).varFinset ⊆ (↑l.varFinset : Set (Sigma α)) := by
  intro p hp
  have h1 : p ∈ (d.ctx.subst (fun _ m => m)).varFinset :=
    mem_varFinset_subst_of_holeIn (θ := fun _ m => m) (d.holeIn_of_mem_pars hq)
      (Finset.mem_coe.mp hp)
  rw [d.inst] at h1
  exact Finset.mem_coe.mpr h1

/-- **And conversely every variable of the term is a variable of one of the holes** — a context
holds no variables of its own. This is what reads §4.1's freshness convention, which the `Context`
rules state at the holes, back at the rule's own left-hand side. -/
theorem exists_mem_pars_of_mem_varFinset {p : Sigma α} (hp : p ∈ l.varFinset) :
    ∃ q ∈ d.pars, p ∈ (q.2).varFinset := by
  obtain ⟨q, hq, hpq⟩ := exists_holeIn_of_mem_varFinset d.ctx (d.inst ▸ hp)
  exact ⟨q, d.mem_pars_of_holeIn hq, hpq⟩

/-- A hole of the `yᵢ` or the `z_j` holds a variable. -/
theorem exists_var_of_mem {q : Sigma (Hole S α)} (hq : q ∈ d.ys ++ d.zs) :
    ∃ y : α q.1, q.2 = .var y := by
  rcases List.mem_append.mp hq with hq' | hq'
  · obtain ⟨p, -, y, hy, -⟩ := d.ysVar q hq'
    exact ⟨y, hy⟩
  · exact (d.zsVar q hq').1

/-- Every hole of the context is in one of the three groups, which is what a statement about all of
them reads as. -/
theorem allHoles_of_pars {P : Sigma (Hole S α) → Prop} (h : ∀ q ∈ d.pars, P q) :
    AllHoles P d.ctx :=
  allHoles_iff.mpr fun q hq => h q (d.mem_pars_of_holeIn hq)

/-! ## Instantiating the context

A decomposition is used by substituting at its holes — reading each hole as its own term gives `l`
back, and a substitution of recipes gives the recipe a rule offers.
-/

/-- The instantiation only reads the substitution at the holes. -/
theorem inst_congr {σ : Subst S (Hole S α) α} (h : ∀ q ∈ d.pars, σ q.1 q.2 = q.2) :
    d.ctx.subst σ = l :=
  (Term.subst_congr_holes (d.allHoles_of_pars h)).trans d.inst

/-- **A substitution of recipes instantiates the context into a recipe.** -/
theorem recipeIn_inst {V : Set (Sigma α)} {σ : Subst S (Hole S α) α}
    (h : ∀ q ∈ d.pars, RecipeIn V (σ q.1 q.2)) : RecipeIn V (d.ctx.subst σ) :=
  recipeIn_subst_holes d.pubCtx (d.allHoles_of_pars h)

/-- A proper decomposition's context has a head symbol, which is public. -/
theorem exists_head (hproper : d.Proper) :
    ∃ (f : S.Op) (hf : S.resSort f = τ₀)
      (Ds : (i : Fin (S.arity f)) → Term S (Hole S α) (S.argSort f i)),
      d.ctx = .app f hf Ds ∧ Kinds.Pub f := by
  cases hd : d.ctx with
  | var m => exact absurd hd (hproper m)
  | app f hf Ds =>
    refine ⟨f, hf, Ds, rfl, d.pubCtx f ?_⟩
    rw [hd]
    exact Occurs.head hf Ds

/-! ## The occurs-check `Context-1` needs

A proper decomposition instantiated at its holes is *strictly larger* than what any one hole became.
So the recipe a `Context` rule builds cannot sit inside the recipe assigned to one of its own fresh
variables — which is how `Context-1`'s soundness knows that the rule it adds to `Φ` takes no part in
the deduction of its own new constraints.
-/

/-- **The recipe a proper decomposition builds is not a subterm of what one of its holes
became.** -/
theorem not_mem_subterms_inst (hproper : d.Proper) {σ : Subst S (Hole S α) α}
    {q : Sigma (Hole S α)} (hq : HoleIn q d.ctx) :
    (⟨τ₀, d.ctx.subst σ⟩ : (υ : S.Srt) × Term S α υ) ∉ (σ q.1 q.2).subterms := by
  intro hc
  have hle : (d.ctx.subst σ).size ≤ (σ q.1 q.2).size := Term.size_le_of_mem_subterms hc
  obtain ⟨f, hf, Ds, hctx, -⟩ := d.exists_head hproper
  rw [hctx] at hq hle
  have hlt : (σ q.1 q.2).size < ((Term.app f hf Ds).subst σ).size :=
    Term.size_subst_lt_of_holeIn hq
  omega

/-! ## What a `Context` rule inserts

Both `Context` rules insert the same three kinds of item at the position they choose — the thesis'
free arity `k`: a constraint `Yᵢ ▷? yᵢ` for each variable of the `lᵢ`, a normalisation condition for
each `lᵢ`, and one equation between the two recipes they build. `Context-1` adds, on top, the rule
`M' ▷ r` it derives.
-/

section Block

variable {ι : Type} (Ys : (q : Sigma (Hole S α)) → α q.1)

/-- The constraints `Y₁ ▷? y₁, …, Y_p ▷? y_p`. -/
def constraints : XSystem S α ι := d.ys.map fun q => XItem.ded (Ys q) (fun _ => q.2)

/-- The normalisation conditions `l₁, …, lₙ`. -/
def norms : XSystem S α ι := d.ls.map fun q => XItem.norm (fun _ => q.2)

/-- The variables `Z₁,…,Z_q` the equation binds. -/
def binders : List (Sigma α) := d.zs.map fun q => ⟨q.1, Ys q⟩

/-- The block `Context-2` inserts: the constraints, the normalisation conditions, and the equation
between the recipe for `l` and the recipe for `r`. -/
def block₂ (rcp : Subst S (Hole S α) α) (ctx' : Term S (Hole S α) τ₀) : XSystem S α ι :=
  d.constraints (ι := ι) Ys ++ d.norms ++
    [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (ctx'.subst rcp)]

/-- The block `Context-1` inserts: the same, plus the rule it derives. -/
def block₁ (rcp rcp' : Subst S (Hole S α) α) (r : Term S α τ₀) : XSystem S α ι :=
  d.constraints (ι := ι) Ys ++ d.norms ++
    [XItem.know (d.ctx.subst rcp') (fun _ => r),
      XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')]

@[simp] theorem xPars_constraints : xPars (d.constraints (ι := ι) Ys) = ∅ :=
  xPars_eq_empty fun it hit => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hit
    rfl

@[simp] theorem xPars_norms : xPars (d.norms (ι := ι)) = ∅ :=
  xPars_eq_empty fun it hit => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hit
    rfl

@[simp] theorem xFacts_constraints (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    xFacts rc lv (d.constraints Ys) = ∅ :=
  xFacts_eq_empty rc lv fun it hit => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hit
    rfl

@[simp] theorem xFacts_norms (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    xFacts rc lv (d.norms (ι := ι)) = ∅ :=
  xFacts_eq_empty rc lv fun it hit => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hit
    rfl

@[simp] theorem xPars_block₂ (rcp : Subst S (Hole S α) α) (ctx' : Term S (Hole S α) τ₀) :
    xPars (d.block₂ (ι := ι) Ys rcp ctx') = ∅ := by
  rw [block₂, xPars_append, xPars_append, xPars_constraints, xPars_norms,
    xPars_eq_empty (Γ := [XItem.eqn (ι := ι) (d.binders Ys) (d.ctx.subst rcp) (ctx'.subst rcp)])
      (by simp [XItem.par])]
  simp

@[simp] theorem xFacts_block₂ (rcp : Subst S (Hole S α) α) (ctx' : Term S (Hole S α) τ₀)
    (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    xFacts rc lv (d.block₂ Ys rcp ctx') = ∅ := by
  rw [block₂, xFacts_append, xFacts_append, xFacts_constraints, xFacts_norms,
    xFacts_eq_empty rc lv (Γ := [XItem.eqn (ι := ι) (d.binders Ys) (d.ctx.subst rcp)
      (ctx'.subst rcp)]) (by simp [XItem.fact])]
  simp

@[simp] theorem xPars_block₁ (rcp rcp' : Subst S (Hole S α) α) (r : Term S α τ₀) :
    xPars (d.block₁ (ι := ι) Ys rcp rcp' r) = ∅ := by
  rw [block₁, xPars_append, xPars_append, xPars_constraints, xPars_norms,
    xPars_eq_empty (Γ := [XItem.know (ι := ι) (d.ctx.subst rcp') (fun _ => r),
      XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')]) (by simp [XItem.par])]
  simp

/-- The one fact the block of `Context-1` offers: the rule the step derives. -/
theorem xFacts_block₁ (rcp rcp' : Subst S (Hole S α) α) (r : Term S α τ₀) (rc : Subst S α α)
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

/-- **The values the block carries are built from the holes' matched terms**: the constraints ask
for them, the normalisation conditions record them, and the rule `Context-1` derives has a value
whose variables the right-hand side keeps inside the `lᵢ`. -/
theorem valVars_block₂ (rcp : Subst S (Hole S α) α) (ctx' : Term S (Hole S α) τ₀) :
    ∀ jt ∈ d.block₂ (ι := ι) Ys rcp ctx',
      XItem.valVars jt ⊆ ⋃ q ∈ d.pars, ↑(q.2).varFinset := by
  intro jt hjt
  rw [block₂] at hjt
  rcases List.mem_append.mp hjt with hj | hj
  · rcases List.mem_append.mp hj with hj | hj
    · rw [constraints] at hj
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hj
      intro p hp
      obtain ⟨j, hj'⟩ := Set.mem_iUnion.mp hp
      exact Set.mem_biUnion (List.mem_append_left _ (List.mem_append_right _ hq)) hj'
    · rw [norms] at hj
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hj
      intro p hp
      obtain ⟨j, hj'⟩ := Set.mem_iUnion.mp hp
      exact Set.mem_biUnion (List.mem_append_left _ (List.mem_append_left _ hq)) hj'
  · obtain rfl : jt = XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (ctx'.subst rcp) := by
      simpa using hj
    simp [XItem.valVars]

/-- The same for `Context-1`'s block, whose extra item is the rule it derives. -/
theorem valVars_block₁ (rcp rcp' : Subst S (Hole S α) α) {r : Term S α τ₀}
    (hrvars : ↑r.varFinset ⊆ d.lsVars) :
    ∀ jt ∈ d.block₁ (ι := ι) Ys rcp rcp' r,
      XItem.valVars jt ⊆ ⋃ q ∈ d.pars, ↑(q.2).varFinset := by
  intro jt hjt
  rw [block₁] at hjt
  rcases List.mem_append.mp hjt with hj | hj
  · refine valVars_block₂ d Ys rcp d.ctx jt ?_
    rw [block₂]
    exact List.mem_append_left _ hj
  · rcases List.mem_cons.mp hj with rfl | hj
    · intro p hp
      obtain ⟨j, hj'⟩ := Set.mem_iUnion.mp hp
      obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.mp (hrvars hj')
      exact Set.mem_biUnion (List.mem_append_left _ (List.mem_append_left _ hq)) hpq
    · obtain rfl : jt = XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp') := by
        simpa using hj
      simp [XItem.valVars]

/-- **And it introduces only the fresh variables the step invents**: the constraints introduce the
`Yᵢ` and the equation binds the `Z_j`. -/
theorem mem_intro_block₂ (rcp : Subst S (Hole S α) α) (ctx' : Term S (Hole S α) τ₀)
    {p : Sigma α} (hp : p ∈ xIntro (d.block₂ (ι := ι) Ys rcp ctx')) :
    ∃ q ∈ d.ys ++ d.zs, p = (⟨q.1, Ys q⟩ : Sigma α) := by
  obtain ⟨jt, hjt, hpjt⟩ := Set.mem_iUnion₂.mp hp
  rw [block₂] at hjt
  rcases List.mem_append.mp hjt with hj | hj
  · rcases List.mem_append.mp hj with hj | hj
    · rw [constraints] at hj
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hj
      rw [XItem.intro_ded, Set.mem_singleton_iff] at hpjt
      exact ⟨q, List.mem_append_left _ hq, hpjt⟩
    · rw [norms] at hj
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hj
      exact absurd hpjt (by simp)
  · obtain rfl : jt = XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (ctx'.subst rcp) := by
      simpa using hj
    rw [XItem.intro_eqn] at hpjt
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpjt
    exact ⟨q, List.mem_append_right _ hq, rfl⟩

/-- The same for `Context-1`'s block: the rule it derives introduces nothing. -/
theorem mem_intro_block₁ (rcp rcp' : Subst S (Hole S α) α) (r : Term S α τ₀)
    {p : Sigma α} (hp : p ∈ xIntro (d.block₁ (ι := ι) Ys rcp rcp' r)) :
    ∃ q ∈ d.ys ++ d.zs, p = (⟨q.1, Ys q⟩ : Sigma α) := by
  obtain ⟨jt, hjt, hpjt⟩ := Set.mem_iUnion₂.mp hp
  rw [block₁] at hjt
  rcases List.mem_append.mp hjt with hj | hj
  · refine mem_intro_block₂ d Ys rcp d.ctx (Set.mem_iUnion₂.mpr ⟨jt, ?_, hpjt⟩)
    rw [block₂]
    exact List.mem_append_left _ hj
  · rcases List.mem_cons.mp hj with rfl | hj
    · exact absurd hpjt (by simp)
    · obtain rfl : jt = XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp') := by
        simpa using hj
      rw [XItem.intro_eqn] at hpjt
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpjt
      exact ⟨q, List.mem_append_right _ hq, rfl⟩

end Block

/-! ## The two computations the `Context` rules rest on

The first is the redundancy of the rule `Context-1` derives: the recipe `M'` it offers computes, out
of the frame alone, something `E`-equal to `r`. The second is the correctness of the equation both
rules record. Both are the same calculation — the context over what its holes compute — read once
with deductions and once with the initial frame's evaluation.

The substitution `zc` below is the first-order side of the thesis' `{Z_j ↦ c}`: it puts at the
variable `z_j` the very term the recipe puts at the hole, which is legitimate because a public
*closed* term is at once a recipe and a value of the algebra — and computes itself.
-/

/-- What `Context-1` asks of a right-hand side, in the form the computation uses: `r` has no
variable outside the `lᵢ`. -/
theorem varFinset_subset_lsVars {r : Term S α τ₀}
    (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : (υ : S.Srt) × Term S α υ) ∈ (q.2).subterms) ∨
      r.varFinset = ∅) : ↑r.varFinset ⊆ d.lsVars := by
  rcases hr with ⟨q, hq, hsub⟩ | hcl
  · intro p hp
    refine Set.mem_biUnion hq (Finset.mem_coe.mpr ?_)
    exact Term.varFinset_subset_of_mem_subterms hsub (Finset.mem_coe.mp hp)
  · rw [hcl, Finset.coe_empty]
    exact Set.empty_subset _

/-- The `z_j` are variables of neither the `lᵢ` nor the `yᵢ`, so extending the assignment at them
changes nothing the other holes compute. -/
theorem dsubst_updHoles_of_mem {ι : Type} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    {vs : (q : Sigma (Hole S α)) → Val S α ι q.1} {q : Sigma (Hole S α)}
    (hq : q ∈ d.ls ++ d.ys) :
    dsubst (updHoles lv d.zs vs) q.2 = dsubst lv q.2 := by
  refine dsubst_congr fun υ y hy => ?_
  refine updHoles_of_not_mem fun hmem => ?_
  rcases List.mem_append.mp hq with hq' | hq'
  · exact (d.zsVar _ hmem).2 q hq' ⟨y, rfl, hy⟩
  · obtain ⟨p, hp, y', hy', hy'p⟩ := d.ysVar q hq'
    rw [hy', Term.varFinset_var, Finset.mem_singleton] at hy
    refine (d.zsVar _ hmem).2 p hp ⟨y, rfl, ?_⟩
    rw [hy]
    exact hy'p

/-- **A public context over values that agree with the assignment on the `lᵢ` and the `yᵢ` computes
the decomposition's own instance, under the assignment extended at the `z_j`.** This is the thesis'
`λ''`, and the computation both `Context` rules' equations rest on: `D[M₁,…,Mₙ,Y,Z]` evaluates to
`D[l₁,…,lₙ,y,z]λ'' = lλ''`, and `D'[…]` likewise to `rλ''`. -/
theorem eqv_dsubstH_inst {ι : Type} {E : Rules S α} {ctx₂ : Term S (Hole S α) τ₀}
    {t : Term S α τ₀} (hinst : ctx₂.subst (fun _ m => m) = t)
    (hvars : ∀ q : Sigma (Hole S α), HoleIn q ctx₂ → q ∈ d.pars)
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {vs : (q : Sigma (Hole S α)) → Val S α ι q.1}
    (hagree : ∀ q ∈ d.ls ++ d.ys, Val.Eqv E (vs q) (dsubst lv q.2)) :
    Val.Eqv E (dsubstH vs ctx₂) (dsubst (updHoles lv d.zs vs) t) := by
  classical
  have hpar : AllHoles (fun q => Val.Eqv E (vs q)
      (dsubst (updHoles lv d.zs vs) q.2)) ctx₂ := by
    refine allHoles_iff.mpr fun q hq => ?_
    rcases List.mem_append.mp (hvars q hq) with hq' | hq'
    · rw [d.dsubst_updHoles_of_mem hq']
      exact hagree q hq'
    · obtain ⟨υ, m⟩ := q
      obtain ⟨y, hy⟩ := (d.zsVar _ hq').1
      cases m with
      | var y' =>
        rw [dsubst_var, updHoles_of_mem hq']
        exact Val.Eqv.refl _
      | app f hf ts => exact absurd hy (by simp)
  have h2 : dsubstH (fun q => dsubst (updHoles lv d.zs vs) q.2) ctx₂
      = dsubst (updHoles lv d.zs vs) t := by
    have h3 := dsubstH_subst (updHoles lv d.zs vs) (fun _ m => m) ctx₂
    rw [hinst] at h3
    exact h3
  rw [← h2]
  exact eqv_dsubstH hpar

/-- **And if the rule's right-hand side has no variable outside the `lᵢ`, the extension does not
change what it computes.** So the context over such values computes `rλ` itself — which is why the
equation `Context-1` records holds for *every* instantiation of its bound variables. -/
theorem eqv_dsubstH_ctx {E R : Rules S α} {r : Term S α τ₀} {ι : Type}
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hR : (⟨τ₀, l, r⟩ : Rule S α) ∈ R)
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {vs : (q : Sigma (Hole S α)) → Val S α ι q.1}
    (hagree : ∀ q ∈ d.ls ++ d.ys, Val.Eqv E (vs q) (dsubst lv q.2))
    (hrvars : ↑r.varFinset ⊆ d.lsVars) :
    Val.Eqv E (dsubstH vs d.ctx) (dsubst lv r) := by
  classical
  have h1 : Val.Eqv E (dsubstH vs d.ctx) (dsubst (updHoles lv d.zs vs) l) :=
    d.eqv_dsubstH_inst d.inst (fun q hq => d.mem_pars_of_holeIn hq) hagree
  have h3 : Val.Eqv E (dsubst (updHoles lv d.zs vs) l) (dsubst (updHoles lv d.zs vs) r) :=
    fun i => conv_of_step_sound hRE (Step.rule (fun τ y => updHoles lv d.zs vs τ y i) hR)
  have h4 : dsubst (updHoles lv d.zs vs) r = dsubst lv r := by
    refine dsubst_congr fun υ y hy => ?_
    refine updHoles_of_not_mem fun hmem => ?_
    obtain ⟨p, hp, hyp⟩ := Set.mem_iUnion₂.mp (hrvars (by simpa using hy))
    exact (d.zsVar _ hmem).2 p hp ⟨y, rfl, by simpa using hyp⟩
  rw [← h4]
  exact h1.trans h3

/-- **The rule `Context-1` derives is redundant modulo `E`.** -/
theorem redundant {E R : Rules S α} {r : Term S α τ₀} {ι : Type}
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hR : (⟨τ₀, l, r⟩ : Rule S α) ∈ R)
    {F : Set (XFact S α ι)} {rcp' : Subst S (Hole S α) α} {zc : Subst S α α}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (hded : ∀ q ∈ d.ls ++ d.ys, ∃ u, XDed F (rcp' q.1 q.2) u ∧ Val.Eqv E u (dsubst lv q.2))
    (hzpub : ∀ q ∈ d.zs, PubTerm (rcp' q.1 q.2) ∧ (rcp' q.1 q.2).varFinset = ∅)
    (hzc : ∀ q ∈ d.zs, (q.2).subst zc = rcp' q.1 q.2)
    (hzfix : ∀ q ∈ d.ls ++ d.ys, (q.2).subst zc = q.2)
    (hrvars : ↑r.varFinset ⊆ d.lsVars) :
    ∃ u, XDed F (d.ctx.subst rcp') u ∧ Val.Eqv E u (dsubst lv r) := by
  classical
  -- the value each hole's recipe computes: what the hole holds, `zc` applied
  set vs : (q : Sigma (Hole S α)) → Val S α ι q.1 :=
    fun q => dsubst lv ((q.2).subst zc) with hvs
  have hpar : AllHoles (fun q => ∃ u, XDed F (rcp' q.1 q.2) u ∧ Val.Eqv E u (vs q)) d.ctx := by
    refine d.allHoles_of_pars fun q hq => ?_
    rcases List.mem_append.mp hq with hq' | hq'
    · obtain ⟨u, hu, heqv⟩ := hded q hq'
      rw [hvs]
      simp only []
      rw [hzfix q hq']
      exact ⟨u, hu, heqv⟩
    · obtain ⟨hpub, hcl⟩ := hzpub q hq'
      obtain ⟨u, hu, heqv⟩ := xDed_closed (E := E) (F := F) (vs := lv) hpub hcl
      have hdcl : dsubst lv (rcp' q.1 q.2) = fun _ => rcp' q.1 q.2 :=
        funext fun _ => subst_eq_self_of_varFinset_empty hcl _
      rw [hvs]
      simp only []
      rw [hzc q hq', hdcl]
      exact ⟨u, hu, heqv⟩
  -- so the recipe computes the context over those values
  obtain ⟨u, hu, heqv⟩ := xDed_inst_holes (E := E) (σ := rcp') (vs := vs) d.pubCtx hpar
  refine ⟨u, hu, heqv.trans ?_⟩
  -- and the context over those values is `l{z ↦ c}λ`, which the rule makes `E`-equal to `rλ`
  have hctx : dsubstH vs d.ctx = dsubst lv (l.subst zc) := by
    rw [hvs]
    have h1 : (fun q : Sigma (Hole S α) => dsubst lv ((q.2).subst zc))
        = fun q : Sigma (Hole S α) => dsubst lv ((Subst.comp (fun _ m => m) zc) q.1 q.2) := rfl
    rw [h1, dsubstH_subst, Term.subst_comp, d.inst]
  rw [hctx]
  have hrfix : r.subst zc = r := by
    refine Term.subst_eq_self_of_eq_var fun p hp => ?_
    obtain ⟨q, hq, hqp⟩ := Set.mem_iUnion₂.mp (hrvars (by simpa using hp))
    exact Term.eq_var_of_subst_eq_self (hzfix q (List.mem_append.mpr (Or.inl hq))) p
      (by simpa using hqp)
  have hstep : Conv E (l.subst zc) (r.subst zc) := conv_of_step_sound hRE (Step.rule zc hR)
  rw [← hrfix]
  exact fun i => conv_subst hstep _

/-! ## The trivial decomposition

Every rewrite rule has one decomposition that is not proper: the context is a single hole, holding
`l` itself. It is the one the rules exclude, and it exists exactly when `l` is not a variable —
which the conventions of §4.1 give.
-/

/-- The decomposition `l = w₁[l]`, which is never proper. -/
def single (hl : ∀ y : α τ₀, l ≠ .var y) : Decomp l where
  ctx := .var l
  pubCtx := pubTerm_var _
  inst := rfl
  ls := [⟨τ₀, l⟩]
  ys := []
  zs := []
  mem_pars := by simp
  nodup := by simp
  lsApp := by
    intro q hq y
    rw [List.mem_singleton] at hq
    subst hq
    exact hl y
  ysVar := by simp
  zsVar := by simp

theorem not_proper_single (hl : ∀ y : α τ₀, l ≠ .var y) :
    ¬ (Decomp.single hl).Proper := fun h => h l rfl

end Decomp

end Decompositions

/-! ## Any public context is a decomposition of what it instantiates to

The three groups are *readings* of the context, so a decomposition can be built from the context
alone: list its holes, and split them by whether they hold a variable and whether that variable
occurs in one of the other holes. This is what makes Lemma 4.6 land in `Decomp` with nothing in
between.
-/

namespace Decomp

section OfCtx

attribute [local instance] Classical.propDecidable

variable {τ₀ : S.Srt}

/-- A hole holding a variable. -/
def IsVarHole (q : Sigma (Hole S α)) : Prop := ∃ y : α q.1, q.2 = .var y

/-- The holes of a context that hold a term other than a variable: the `lᵢ`. -/
noncomputable def lsOf (ctx : Term S (Hole S α) τ₀) : List (Sigma (Hole S α)) :=
  (holeList ctx).dedup.filter fun q => decide (¬ IsVarHole q)

theorem mem_lsOf {ctx : Term S (Hole S α) τ₀} {q : Sigma (Hole S α)} :
    q ∈ lsOf ctx ↔ HoleIn q ctx ∧ ¬ IsVarHole q := by
  rw [lsOf, List.mem_filter, List.mem_dedup, mem_holeList, decide_eq_true_iff]

variable [DecidableEq (Sigma α)]

/-- Those that hold a variable of one of the `lᵢ`: the `yᵢ`. -/
noncomputable def ysOf (ctx : Term S (Hole S α) τ₀) : List (Sigma (Hole S α)) :=
  (holeList ctx).dedup.filter fun q => decide (∃ p ∈ lsOf ctx, HoleVarIn q p.2)

/-- And those that hold any other variable: the `z_j`. -/
noncomputable def zsOf (ctx : Term S (Hole S α) τ₀) : List (Sigma (Hole S α)) :=
  (holeList ctx).dedup.filter fun q =>
    decide (IsVarHole q ∧ ¬ ∃ p ∈ lsOf ctx, HoleVarIn q p.2)

theorem mem_ysOf {ctx : Term S (Hole S α) τ₀} {q : Sigma (Hole S α)} :
    q ∈ ysOf ctx ↔ HoleIn q ctx ∧ ∃ p ∈ lsOf ctx, HoleVarIn q p.2 := by
  rw [ysOf, List.mem_filter, List.mem_dedup, mem_holeList, decide_eq_true_iff]

theorem mem_zsOf {ctx : Term S (Hole S α) τ₀} {q : Sigma (Hole S α)} :
    q ∈ zsOf ctx ↔ HoleIn q ctx ∧ IsVarHole q ∧ ¬ ∃ p ∈ lsOf ctx, HoleVarIn q p.2 := by
  rw [zsOf, List.mem_filter, List.mem_dedup, mem_holeList, decide_eq_true_iff]

variable [Kinds S]

/-- **Every public context is a decomposition of the term it reads to.** -/
noncomputable def ofCtx {l : Term S α τ₀} (ctx : Term S (Hole S α) τ₀) (hpub : PubTerm ctx)
    (hinst : ctx.subst (fun _ m => m) = l) : Decomp l where
  ctx := ctx
  pubCtx := hpub
  inst := hinst
  ls := lsOf ctx
  ys := ysOf ctx
  zs := zsOf ctx
  mem_pars := by
    intro q
    constructor
    · intro hq
      by_cases hvar : IsVarHole q
      · by_cases hocc : ∃ p ∈ lsOf ctx, HoleVarIn q p.2
        · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
            (mem_ysOf.mpr ⟨hq, hocc⟩))))
        · exact List.mem_append.mpr (Or.inr (mem_zsOf.mpr ⟨hq, hvar, hocc⟩))
      · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
          (mem_lsOf.mpr ⟨hq, hvar⟩))))
    · intro hq
      rcases List.mem_append.mp hq with hq' | hq'
      · rcases List.mem_append.mp hq' with hq'' | hq''
        · exact (mem_lsOf.mp hq'').1
        · exact (mem_ysOf.mp hq'').1
      · exact (mem_zsOf.mp hq').1
  nodup := by
    have hnd : (holeList ctx).dedup.Nodup := List.nodup_dedup _
    refine List.Nodup.append (List.Nodup.append (hnd.filter _) (hnd.filter _) ?_)
      (hnd.filter _) ?_
    · intro q hq hq'
      obtain ⟨p, -, y, hy, -⟩ := (mem_ysOf.mp hq').2
      exact (mem_lsOf.mp hq).2 ⟨y, hy⟩
    · intro q hq hq'
      rcases List.mem_append.mp hq with hq'' | hq''
      · exact (mem_lsOf.mp hq'').2 (mem_zsOf.mp hq').2.1
      · exact (mem_zsOf.mp hq').2.2 (mem_ysOf.mp hq'').2
  lsApp := by
    intro q hq y hy
    exact (mem_lsOf.mp hq).2 ⟨y, hy⟩
  ysVar := fun q hq => (mem_ysOf.mp hq).2
  zsVar := fun q hq => ⟨(mem_zsOf.mp hq).2.1, fun p hp hc => (mem_zsOf.mp hq).2.2 ⟨p, hp, hc⟩⟩

end OfCtx

end Decomp

/-! ## Lemma 4.6: a match of a rule against a public context comes from a decomposition

Lemma 4.6 is the converse of Definition 4.5, and the reason decompositions are the right notion:
whenever a public context over known terms is an instance of a rule's left-hand side, the two have a
**greatest common context** (`Preliminaires.exists_common_ctx`), and reading it on the rule's side
*is* a decomposition of that side. The thesis states this with a shared context `D₀`, parameters
`α₁,…` of `D` and `α'₁,…` of `C`, and public contexts `D₁,…,D_{m₁}`; here there is one object, `D`,
and the thesis' equations (i) and (ii) are its two readings.

What the holes say is exactly the thesis' three "en particulier" clauses:

* at a hole whose rule side is *not* a variable, the context side is a parameter — so that `lᵢσ` is
  one of the known terms `t_j`;
* at a hole whose rule side *is* a variable — a `yᵢ` or a `z_j` — the context side is a public
  context over the known terms, which is the thesis' `yᵢσ = D_k[t₁,…,t_n]`;
* and the decomposition is proper as soon as the known terms are `R`-normal (`ne_var_of_normal`).
-/

section Lemma46

/-- **A hole's left reading is a subterm of the whole left reading.** The descent of Lemma 4.6 goes
down both terms at once, so what it leaves in a hole on the context side is a *sub-context* of the
context it started from — not merely a public term over the same variables. That is what a step
reading a recipe at one of the holes needs: the recipe it builds there is strictly smaller than the
one it replaces, which is the occurs-check `Context-1` spends. -/
theorem allHoles_mem_subterms_fst :
    ∀ {τ : S.Srt} (D : Ctx S α τ),
      AllHoles (fun q => (⟨q.1, q.2.1⟩ : (υ : S.Srt) × Term S α υ) ∈ D.fst.subterms) D
  | _, .var q => Term.self_mem_subterms _
  | _, .app f hf Ds => by
    intro i
    refine AllHoles.mono (fun q hq => ?_) (allHoles_mem_subterms_fst (Ds i))
    rw [Ctx.fst_app, Term.subterms_app]
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, hq⟩)

/-- **What a proper decomposition's hole is matched to is strictly smaller than the term it
decomposes.** The context not being a bare hole, the hole sits strictly below its root. -/
theorem Decomp.size_subst_lt_of_mem_pars [Kinds S] [DecidableEq (Sigma α)] {τ₀ : S.Srt}
    {l : Term S α τ₀} (d : Decomp l) (hproper : d.Proper) {σ : Subst S α α}
    {q : Sigma (Hole S α)} (hq : q ∈ d.pars) : ((q.2).subst σ).size < (l.subst σ).size := by
  obtain ⟨g, hg, Ds, hctx, -⟩ := d.exists_head hproper
  have hinst : d.ctx.subst (fun υ (m : Hole S α υ) => m.subst σ) = l.subst σ := by
    have h1 : (d.ctx.subst (fun _ m => m)).subst σ = l.subst σ := by rw [d.inst]
    rwa [Term.subst_subst] at h1
  rw [← hinst, hctx]
  exact Term.size_subst_lt_of_holeIn (σ := fun υ (m : Hole S α υ) => m.subst σ)
    (hctx ▸ d.holeIn_of_mem_pars hq)

/-- **What a hole becomes is a subterm of what the context becomes.** -/
theorem mem_subterms_subst_of_holeIn {β : S.Srt → Type} {σ : Subst S β α} {q : Sigma β} :
    ∀ {τ : S.Srt} {t : Term S β τ}, HoleIn q t →
      (⟨q.1, σ q.1 q.2⟩ : (υ : S.Srt) × Term S α υ) ∈ (t.subst σ).subterms
  | _, .var x, h => by
    rw [holeIn_var] at h
    subst h
    rw [Term.subst_var]
    exact Term.self_mem_subterms _
  | _, .app f hf ts, h => by
    obtain ⟨i, hi⟩ := (holeIn_app f hf ts).mp h
    rw [Term.subst_app, Term.subterms_app]
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, mem_subterms_subst_of_holeIn hi⟩)

/-- **And so what a hole of a decomposition holds is a subterm of `l`** — which is what §4.5's size
bound reads the block's own terms through: they are the rule's, so `st(ℛ)` bounds them. -/
theorem Decomp.mem_subterms_of_mem_pars [Kinds S] [DecidableEq (Sigma α)] {τ₀ : S.Srt}
    {l : Term S α τ₀} (d : Decomp l) {q : Sigma (Hole S α)} (hq : q ∈ d.pars) :
    (⟨q.1, q.2⟩ : (υ : S.Srt) × Term S α υ) ∈ l.subterms := by
  have h1 := mem_subterms_subst_of_holeIn (σ := fun _ (m : Hole S α _) => m)
    (d.holeIn_of_mem_pars hq)
  rwa [d.inst] at h1

/-- **A decomposition is proper as soon as the known terms are `R`-normal**: a single hole would
make the rule's left-hand side one of those terms, and it is a redex. Normality is asked only at the
*context's own* variables, which is what the thesis has — "les `t₁λ`, …, `tₘλ` sont `R`-réduits",
the rules' values and nothing else. -/
theorem ne_var_of_normal [DecidableEq (Sigma α)] {R : Rules S α} {τ₀ : S.Srt}
    {C l r : Term S α τ₀} {ν σ : Subst S α α} (hR : (⟨τ₀, l, r⟩ : Rule S α) ∈ R)
    (hnorm : ∀ p ∈ C.varFinset, Normal R (ν p.1 p.2))
    (hl : ∀ y : α τ₀, l ≠ .var y) {D : Ctx S α τ₀} (hfst : D.fst = C) (hsnd : D.snd = l)
    (hholes : AllHoles (fun q => ((∃ w, q.2.1 = .var w) ∨ (∃ y, q.2.2 = .var y)) ∧
      q.2.1.subst ν = q.2.2.subst σ) D) :
    ∀ q : Term S α τ₀ × Term S α τ₀, D ≠ Term.var q := by
  intro q hq
  subst hq
  obtain ⟨hvar, heq'⟩ := hholes
  rcases hvar with ⟨w, hw⟩ | ⟨y, hy⟩
  · have hwC : (⟨τ₀, w⟩ : Sigma α) ∈ C.varFinset := by
      rw [← hfst, Ctx.fst_var, hw, Term.varFinset_var]
      exact Finset.mem_singleton_self _
    refine hnorm ⟨τ₀, w⟩ hwC (r.subst σ) ?_
    rw [hw, Term.subst_var] at heq'
    rw [heq', Ctx.snd_var] at *
    rw [hsnd]
    exact Step.rule σ hR
  · exact hl y (by rw [← hsnd, Ctx.snd_var, hy])

variable [Kinds S]

/-- **Lemma 4.6.** A public context over known terms that is an instance of `l` shares with `l` a
context whose holes hold, on the context side, a public sub-context, and on the rule side either a
variable or a term the known terms match. -/
theorem exists_decomp [DecidableEq (Sigma α)] {τ₀ : S.Srt} {C l : Term S α τ₀}
    {ν σ : Subst S α α} (hC : PubTerm C) (heq : C.subst ν = l.subst σ) :
    ∃ D : Ctx S α τ₀, D.fst = C ∧ D.snd = l ∧
      AllHoles (fun q => (PubTerm q.2.1 ∧ ↑(q.2.1).varFinset ⊆ (↑C.varFinset : Set (Sigma α)) ∧
          (⟨q.1, q.2.1⟩ : (υ : S.Srt) × Term S α υ) ∈ C.subterms) ∧
        (((∃ w, q.2.1 = .var w) ∨ (∃ y, q.2.2 = .var y)) ∧
          q.2.1.subst ν = q.2.2.subst σ)) D := by
  obtain ⟨D, hfst, hsnd, hholes⟩ := exists_common_ctx (σ := ν) (θ := σ) C l heq
  refine ⟨D, hfst, hsnd, AllHoles.and (AllHoles.and ?_ (AllHoles.and ?_ ?_)) hholes⟩
  · exact allHoles_occurs_fst D fun f hf => hC f (hfst ▸ hf)
  · exact allHoles_varFinset_fst D (by rw [hfst])
  · exact (allHoles_mem_subterms_fst D).mono fun q hq => hfst ▸ hq

/-- **Lemma 4.6, as a decomposition.** A public context over known terms that is an instance of `l`
gives a *decomposition* of `l` — proper, if the known terms are `R`-normal — in which every hole is
matched by a public part of the context: at a hole holding a non-variable term (an `lᵢ`) that part
is a parameter, so the term is one of the known ones; at a hole holding a variable (a `yᵢ` or a
`z_j`) it is a public context over them. This is the thesis' three "en particulier" clauses, and
the two readings of its `D₀` are `Ctx.fst` and `Ctx.snd`. -/
theorem exists_decomp_of_match [DecidableEq (Sigma α)] {R : Rules S α} {τ₀ : S.Srt}
    {C l r : Term S α τ₀} {ν σ : Subst S α α} (hC : PubTerm C) (heq : C.subst ν = l.subst σ)
    (hR : (⟨τ₀, l, r⟩ : Rule S α) ∈ R) (hnorm : ∀ p ∈ C.varFinset, Normal R (ν p.1 p.2))
    (hl : ∀ y : α τ₀, l ≠ .var y) :
    ∃ d : Decomp l, d.Proper ∧ ∀ q : Sigma (Hole S α), HoleIn q d.ctx →
      ∃ c : Term S α q.1, PubTerm c ∧ ↑c.varFinset ⊆ (↑C.varFinset : Set (Sigma α)) ∧
        (⟨q.1, c⟩ : (υ : S.Srt) × Term S α υ) ∈ C.subterms ∧
        c.subst ν = (q.2).subst σ ∧ ((∃ w, c = .var w) ∨ ∃ y, q.2 = .var y) := by
  obtain ⟨D, hfst, hsnd, hholes⟩ := exists_decomp (ν := ν) (σ := σ) hC heq
  have hinst : (D.subst fun _ q => Term.var q.2).subst (fun _ m => m) = l := by
    rw [Term.subst_subst]
    exact hsnd
  have hpub : PubTerm (D.subst fun _ q => Term.var q.2) := by
    intro f hf
    refine hC f ?_
    rw [← hfst]
    exact occurs_subst_var (h := fun _ q => q.1) hf
  refine ⟨Decomp.ofCtx _ hpub hinst, ?_, fun q hq => ?_⟩
  · -- proper: a single hole would make `l` one of the known terms, and it is a redex
    intro m hm
    have hm' : (D.subst fun _ q => Term.var q.2) = Term.var m := hm
    cases D with
    | var p =>
      exact ne_var_of_normal hR hnorm hl hfst hsnd (hholes.mono fun _ hq => hq.2) p rfl
    | app f hf Ds => exact absurd hm' (by simp [Term.subst_app])
  · obtain ⟨p, hp, rfl⟩ :=
      (holeIn_subst_var (g := fun _ (q : Term S α _ × Term S α _) => q.2)).mp hq
    obtain ⟨⟨hpubc, hvarsc, hsubc⟩, hvar, heq'⟩ := allHoles_iff.mp hholes p hp
    exact ⟨p.2.1, hpubc, hvarsc, hsubc, heq', hvar⟩

/-- **A subterm of a public context's instance is either the instance of a sub-context, or a
subterm of what one of the holes holds.** This is the descent the two `Context` rules are
distinguished by: the thesis' case (1) is where the rule's right-hand side is a context over the
decomposition's holes, and its case (2) where it sits strictly inside one of them. -/
theorem pubCtx_cases_of_mem_subterms {τ₀ : S.Srt} :
    ∀ {D : Term S (Hole S α) τ₀}, PubTerm D → ∀ {υ : S.Srt} {r : Term S α υ},
      (⟨υ, r⟩ : (ν : S.Srt) × Term S α ν) ∈ (D.subst fun _ m => m).subterms →
        (∃ ctx' : Term S (Hole S α) υ, PubTerm ctx' ∧ (ctx'.subst fun _ m => m) = r ∧
          ∀ q : Sigma (Hole S α), HoleIn q ctx' → HoleIn q D) ∨
        ∃ q : Sigma (Hole S α), HoleIn q D ∧
          (⟨υ, r⟩ : (ν : S.Srt) × Term S α ν) ∈ (q.2).subterms
  | .var m, _, υ, r, hr => Or.inr ⟨⟨τ₀, m⟩, rfl, hr⟩
  | .app f hf Ds, hD, υ, r, hr => by
    rw [Term.subst_app, Term.subterms_app, Set.mem_insert_iff] at hr
    rcases hr with heq | hr
    · have h1 : (⟨τ₀, Term.app f hf fun i => (Ds i).subst fun _ m => m⟩ :
          (ν : S.Srt) × Term S α ν) = ⟨υ, r⟩ := heq.symm
      have h2 : τ₀ = υ := congrArg (fun q : (ν : S.Srt) × Term S α ν => q.1) h1
      subst h2
      refine Or.inl ⟨Term.app f hf Ds, hD, ?_, fun q hq => hq⟩
      rw [Term.subst_app]
      simpa using h1
    · rw [Set.mem_iUnion] at hr
      obtain ⟨i, hi⟩ := hr
      rcases pubCtx_cases_of_mem_subterms (D := Ds i)
          (fun g hg => hD g (Occurs.arg Ds i hg)) hi with
        ⟨ctx', hpub', hinst', hholes'⟩ | ⟨q, hq, hrq⟩
      · exact Or.inl ⟨ctx', hpub', hinst', fun q hq => ⟨i, hholes' q hq⟩⟩
      · exact Or.inr ⟨q, ⟨i, hq⟩, hrq⟩

/-- **And on a decomposition**: a subterm of the left-hand side is a public context over the
decomposition's holes, or a *proper* subterm of one of the non-variable ones — which is exactly the
thesis' two cases for the rule's right-hand side. -/
theorem decomp_cases_of_mem_subterms [DecidableEq (Sigma α)] {τ₀ : S.Srt} {l : Term S α τ₀}
    (d : Decomp l) {υ : S.Srt} {r : Term S α υ}
    (hr : (⟨υ, r⟩ : (ν : S.Srt) × Term S α ν) ∈ l.subterms) :
    (∃ ctx' : Term S (Hole S α) υ, PubTerm ctx' ∧ (ctx'.subst fun _ m => m) = r ∧
      ∀ q : Sigma (Hole S α), HoleIn q ctx' → q ∈ d.pars) ∨
    ∃ q ∈ d.ls, (⟨υ, r⟩ : (ν : S.Srt) × Term S α ν) ∈ (q.2).subterms ∧
      (⟨υ, r⟩ : (ν : S.Srt) × Term S α ν) ≠ ⟨q.1, q.2⟩ := by
  rw [← d.inst] at hr
  rcases pubCtx_cases_of_mem_subterms d.pubCtx hr with
    ⟨ctx', hpub', hinst', hholes'⟩ | ⟨q, hq, hrq⟩
  · exact Or.inl ⟨ctx', hpub', hinst', fun q' hq' => (d.mem_pars q').mp (hholes' q' hq')⟩
  -- at a hole, either the subterm is the hole's own term — a bare hole is a context too — or it
  -- sits strictly inside it, which only a non-variable hole has room for
  by_cases hrq' : (⟨υ, r⟩ : (ν : S.Srt) × Term S α ν) = ⟨q.1, q.2⟩
  · obtain ⟨hs, hv⟩ := Sigma.mk.injEq .. ▸ hrq'
    subst hs
    obtain rfl : r = q.2 := eq_of_heq hv
    refine Or.inl ⟨Term.var q.2, pubTerm_var _, rfl, fun q' hq' => ?_⟩
    rw [holeIn_var] at hq'
    subst hq'
    exact (d.mem_pars _).mp hq
  · rcases List.mem_append.mp ((d.mem_pars q).mp hq) with hqls | hqyz
    · rcases List.mem_append.mp hqls with hqls | hqys
      · exact Or.inr ⟨q, hqls, hrq, hrq'⟩
      · -- a `yᵢ` is a variable, so the subterm is the variable itself
        obtain ⟨p, -, y, hy, -⟩ := d.ysVar q hqys
        rw [hy, Term.subterms_var, Set.mem_singleton_iff] at hrq
        exact absurd (hy ▸ hrq) hrq'
    · obtain ⟨⟨y, hy⟩, -⟩ := d.zsVar q hqyz
      rw [hy, Term.subterms_var, Set.mem_singleton_iff] at hrq
      exact absurd (hy ▸ hrq) hrq'

/-- **A public context whose instance reduces has a sub-context at whose root it reduces**: the
thesis' "il existe une position `p` de profondeur maximale et interne à `C₀` telle que
`C₀[t₁,…,tₘ]|_p λ` est réductible". Depth-maximality is what the conclusion carries — at the
sub-context the arguments' instances are reduced — and the descent stops before the context's
variables, whose values are reduced by the minimality the progression lemma chose them with. -/
theorem exists_subctx_redex [DecidableEq (Sigma α)] {R : Rules S α} {ν : Subst S α α} :
    ∀ {τ : S.Srt} {C : Term S α τ}, PubTerm C →
      (∀ p ∈ C.varFinset, Normal R (ν p.1 p.2)) → ¬ Normal R (C.subst ν) →
        ∃ (υ : S.Srt) (f : S.Op) (hf : S.resSort f = υ)
          (Cs : (i : Fin (S.arity f)) → Term S α (S.argSort f i)),
          (⟨υ, Term.app f hf Cs⟩ : (ν' : S.Srt) × Term S α ν') ∈ C.subterms ∧
            PubTerm (Term.app f hf Cs) ∧ ¬ Normal R ((Term.app f hf Cs).subst ν) ∧
            ∀ i, Normal R ((Cs i).subst ν)
  | _, .var x, _, hnorm, hred => absurd (hnorm ⟨_, x⟩ (by simp)) hred
  | τ, .app f hf Cs, hC, hnorm, hred => by
    classical
    by_cases hargs : ∀ i, Normal R ((Cs i).subst ν)
    · exact ⟨τ, f, hf, Cs, Term.self_mem_subterms _, hC, hred, hargs⟩
    · obtain ⟨i, hi⟩ := not_forall.mp hargs
      obtain ⟨υ, g, hg, Ds, hmem, hpub, hred', hargs'⟩ :=
        exists_subctx_redex (C := Cs i) (fun f' hf' => hC f' (Occurs.arg Cs i hf'))
          (fun p hp => hnorm p (by
            rw [Term.varFinset_app]
            exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩)) hi
      refine ⟨υ, g, hg, Ds, ?_, hpub, hred', hargs'⟩
      rw [Term.subterms_app]
      exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, hmem⟩)

/-- **The data the two `Context` rules are guessed from.** The thesis' premise is a public context
`C = f(C'₁,…,C'ₖ)` over the values of `m` environment rules whose instance has a redex — not
`R`-normal, while each `C'ᵢ[t₁,…,tₘ]λ` is — and its first two steps are: the redex is at the root,
so a rule `l → r` of `R` matches it (`exists_rule_of_not_normal`, the thesis'
`C[t₁,…,tₘ]λ = lμ₀`), and Lemma 4.6 cuts `l` along it (`exists_decomp_of_match`). The last clause is
the thesis' three "en particulier": at a hole holding one of the `lᵢ` the matching public part is a
*parameter*, so `lᵢμ₀` is one of the known terms — the thesis' `t_{jᵢ}λ = lᵢμ₀`, which is what the
unifier is then taken of — and at a hole holding a variable it is a public context over them. The
one hypothesis the thesis leaves silent is that no rule's left-hand side is a variable; with an
`f` of arity zero nothing else rules it out. -/
theorem exists_decomp_of_redex [DecidableEq (Sigma α)] {R : Rules S α} {τ₀ : S.Srt} {f : S.Op}
    {hf : S.resSort f = τ₀} {Cs : (i : Fin (S.arity f)) → Term S α (S.argSort f i)}
    {ν : Subst S α α} {V : Set (Sigma α)} (hC : PubTerm (Term.app f hf Cs))
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ .var y)
    (hfresh : ∀ (υ : S.Srt) (l₀ r₀ : Term S α υ) (σ₀ : Subst S α α),
      (⟨υ, l₀, r₀⟩ : Rule S α) ∈ R →
      ∃ (l r : Term S α υ) (σ : Subst S α α), (⟨υ, l, r⟩ : Rule S α) ∈ R ∧
        l.subst σ = l₀.subst σ₀ ∧ (∀ p ∈ l.varFinset, p ∉ V) ∧
        ↑r.varFinset ⊆ (↑l.varFinset : Set (Sigma α)))
    (hν : ∀ p ∈ (Term.app f hf Cs).varFinset, Normal R (ν p.1 p.2))
    (hargs : ∀ i, Normal R ((Cs i).subst ν))
    (hred : ¬ Normal R ((Term.app f hf Cs).subst ν)) :
    ∃ (l r : Term S α τ₀) (σ : Subst S α α) (d : Decomp l),
      (⟨τ₀, l, r⟩ : Rule S α) ∈ R ∧ l.subst σ = (Term.app f hf Cs).subst ν ∧ d.Proper ∧
        (∀ p ∈ l.varFinset, p ∉ V) ∧ ↑r.varFinset ⊆ (↑l.varFinset : Set (Sigma α)) ∧
        ∀ q : Sigma (Hole S α), HoleIn q d.ctx →
          ∃ c : Term S α q.1, PubTerm c ∧
            ↑c.varFinset ⊆ (↑(Term.app f hf Cs).varFinset : Set (Sigma α)) ∧
            (⟨q.1, c⟩ : (υ : S.Srt) × Term S α υ) ∈ (Term.app f hf Cs).subterms ∧
            c.subst ν = (q.2).subst σ ∧ ((∃ w, c = .var w) ∨ ∃ y, q.2 = .var y) := by
  -- the redex is at the root: the arguments' instances are `R`-reduced
  have hred' : ¬ Normal R (Term.app f hf fun i => (Cs i).subst ν) := by
    rw [← Term.subst_app]
    exact hred
  obtain ⟨l₀, r₀, σ₀, hR₀, heq₀⟩ := exists_rule_of_not_normal hargs hred'
  -- and the rule may be taken with its variables fresh: §4.1's renaming convention
  obtain ⟨l, r, σ, hR, hmatchσ, hlfresh, hrvars⟩ := hfresh _ l₀ r₀ σ₀ hR₀
  have heq' : (Term.app f hf Cs).subst ν = l.subst σ := by
    rw [Term.subst_app, hmatchσ]
    exact heq₀.symm
  obtain ⟨d, hproper, hholes⟩ :=
    exists_decomp_of_match hC heq' hR hν (hRvar τ₀ l r hR)
  exact ⟨l, r, σ, d, hR, heq' ▸ rfl, hproper, hlfresh, hrvars, hholes⟩

end Lemma46

/-! ## The `Context` rules' data, read on the system

The thesis' premise names the rules `M₁ ▷ t₁, …, Mₘ ▷ tₘ` and the public context `C₀` over them
separately, and this is that premise on the list: the context is a public *term* whose variables
stand for the rules — `rcp` gives each one's recipe and `vv` its value — so that the context's two
readings are `C rcp` (the recipe) and the instance of `C` under the values. What comes out is
the rule the redex uses, Lemma 4.6's decomposition of it, and, at each hole holding one of the
`lᵢ`, *which* rule matches it — the thesis' `t_{jᵢ}λ = lᵢμ₀`, which is what the unifier of
`Procedure/Diagonal.lean` is then taken of. -/

section Redex

variable [Kinds S] [DecidableEq (Sigma α)] {ι : Type} {Γ : XSystem S α ι} {R : Rules S α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The data the two `Context` rules run on.** At a hole holding one of the `lᵢ` the matching
public part is a bare variable of the context — a *parameter*, in the thesis' reading — so that
hole's term is matched by the value of the environment rule that variable stands for. At the other
holes it is a public context over those same variables, which is what the rules' `rcp'` and their
closed terms at the `z_j` are built from. -/
theorem exists_decomp_of_rules_redex {τ₀ : S.Srt} {f : S.Op} {hf : S.resSort f = τ₀}
    {Cs : (i : Fin (S.arity f)) → Term S α (S.argSort f i)} {vv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    {V : Set (Sigma α)} (i₀ : ι) (hC : PubTerm (Term.app f hf Cs))
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ .var y)
    (hfresh : ∀ (υ : S.Srt) (l₀ r₀ : Term S α υ) (σ₀ : Subst S α α),
      (⟨υ, l₀, r₀⟩ : Rule S α) ∈ R →
      ∃ (l r : Term S α υ) (σ : Subst S α α), (⟨υ, l, r⟩ : Rule S α) ∈ R ∧
        l.subst σ = l₀.subst σ₀ ∧ (∀ p ∈ l.varFinset, p ∉ V) ∧
        ↑r.varFinset ⊆ (↑l.varFinset : Set (Sigma α)))
    (hnorm : ∀ p ∈ (Term.app f hf Cs).varFinset, Normal R (Val.isubst lv (vv p.1 p.2) i₀))
    (hargs : ∀ i, Normal R ((Cs i).subst fun υ y => Val.isubst lv (vv υ y) i₀))
    (hred : ¬ Normal R ((Term.app f hf Cs).subst fun υ y => Val.isubst lv (vv υ y) i₀)) :
    ∃ (l r : Term S α τ₀) (σ : Subst S α α) (d : Decomp l),
      (⟨τ₀, l, r⟩ : Rule S α) ∈ R ∧ d.Proper ∧
      l.subst σ = (Term.app f hf Cs).subst (fun υ y => Val.isubst lv (vv υ y) i₀) ∧
      (∀ p ∈ l.varFinset, p ∉ V) ∧ ↑r.varFinset ⊆ (↑l.varFinset : Set (Sigma α)) ∧
      (∀ q ∈ d.ls, ∃ w : α q.1, (⟨q.1, w⟩ : Sigma α) ∈ (Term.app f hf Cs).varFinset ∧
        Val.isubst lv (vv q.1 w) i₀ = (q.2).subst σ) ∧
      ∀ q : Sigma (Hole S α), HoleIn q d.ctx →
        ∃ c : Term S α q.1, PubTerm c ∧
          ↑c.varFinset ⊆ (↑(Term.app f hf Cs).varFinset : Set (Sigma α)) ∧
          (⟨q.1, c⟩ : (υ : S.Srt) × Term S α υ) ∈ (Term.app f hf Cs).subterms ∧
          c.subst (fun υ y => Val.isubst lv (vv υ y) i₀) = (q.2).subst σ ∧
          (q ∈ d.ls → ∃ w : α q.1, c = Term.var w) := by
  obtain ⟨l, r, σ, d, hR, heq, hproper, hlfresh, hrvars, hholes⟩ :=
    exists_decomp_of_redex (R := R) (ν := fun υ y => Val.isubst lv (vv υ y) i₀) hC hRvar hfresh
      hnorm hargs hred
  refine ⟨l, r, σ, d, hR, hproper, heq, hlfresh, hrvars, fun q hq => ?_,
    fun q hq => by
      obtain ⟨c, hpub, hvars, hsub, hc, hcase⟩ := hholes q hq
      refine ⟨c, hpub, hvars, hsub, hc, fun hls' => ?_⟩
      rcases hcase with hw | ⟨y, hy⟩
      · exact hw
      · exact absurd hy (d.lsApp q hls' y)⟩
  -- at a hole holding one of the `lᵢ` the public part cannot be the term's own variable
  obtain ⟨c, -, hvars, -, hc, hcase⟩ :=
    hholes q (d.holeIn_of_mem_pars (List.mem_append_left _ (List.mem_append_left _ hq)))
  rcases hcase with ⟨w, rfl⟩ | ⟨y, hy⟩
  · refine ⟨w, hvars ?_, ?_⟩
    · rw [Finset.mem_coe, Term.varFinset_var]
      exact Finset.mem_singleton_self _
    · rw [← hc, Term.subst_var]
  · exact absurd hy (d.lsApp q hq y)

end Redex

/-! ## The hole data a `Context` step runs on

What the rules ask for at the holes is four functions: the recipe each hole offers (`rcp`), the
value it stands for (`tv`), the recipe the *offered* term has at the holes the right-hand side does
not see (`rcp'`, a closed public term there) and the substitution `zc` that puts those terms in.
Given a matching environment rule at each `lᵢ` — which is what `exists_decomp_of_rules_redex`
delivers — and a closed public term of each sort, the thesis' "constante fixée `c_τ`", this
assembles all four, with one fresh variable at each of the other holes. Whatever else the caller
knows of the rule it supplies at a hole travels with it (`P`), which is how the occurs-check reads
the recipe there as one of the replaced context's own. -/

section HoleData

variable [Kinds S] [DecidableEq (Sigma α)] {ι : Type} {Γ Γ₁ : XSystem S α ι}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {σ : Subst S α α}

/-- **The four hole functions, assembled**, with every premise the two `Context` rules read off
them. -/
theorem exists_hole_data [∀ τ : S.Srt, Infinite (α τ)] (i₀ : ι) {τ₀ : S.Srt} {l : Term S α τ₀}
    (d : Decomp l) (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ))
    {P : (q : Sigma (Hole S α)) → Term S α q.1 → Prop}
    (hls : ∀ q ∈ d.ls, ∃ (M : Term S α q.1) (t : Val S α ι q.1), XRule Γ M t ∧
      XRecipeOpen Γ₁ M ∧ Val.vars t ⊆ xCovered Γ₁ ∧ Val.isubst lv t i₀ = (q.2).subst σ ∧
      P q M)
    {V : Set (Sigma α)} (hV : V.Finite) :
    ∃ (rcp rcp' : Subst S (Hole S α) α) (zc : Subst S α α)
      (tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ) (Ys : (q : Sigma (Hole S α)) → α q.1),
      (∀ q ∈ d.ls, XRule Γ (rcp q.1 q.2) (tv q.1 q.2)) ∧
      (∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = Term.var (Ys q)) ∧
      (∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2) ∧
      (∀ q ∈ d.zs, PubTerm (rcp' q.1 q.2) ∧ rcp' q.1 q.2 = cstTerm S α q.1) ∧
      (∀ q ∈ d.zs, (q.2).subst zc = rcp' q.1 q.2) ∧
      (∀ q ∈ d.ls ++ d.ys, (q.2).subst zc = q.2) ∧
      (∀ q ∈ d.ls, XRecipeOpen Γ₁ (rcp q.1 q.2)) ∧
      (∀ q ∈ d.ls, Val.vars (tv q.1 q.2) ⊆ xCovered Γ₁) ∧
      (∀ q ∈ d.ls, Val.isubst lv (tv q.1 q.2) i₀ = (q.2).subst σ) ∧
      (∀ q ∈ d.ls, P q (rcp q.1 q.2)) ∧
      (∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ V) ∧
      ∀ q ∈ d.ys ++ d.zs, ∀ q' ∈ d.ys ++ d.zs,
        (⟨q.1, Ys q⟩ : Sigma α) = ⟨q'.1, Ys q'⟩ → q = q' := by
  classical
  -- the three lists are disjoint, the decomposition listing each hole once
  obtain ⟨hnd₁, hndzs, hdz⟩ := List.nodup_append.mp d.nodup
  obtain ⟨-, hndys, hdy⟩ := List.nodup_append.mp hnd₁
  have hlsz : ∀ q : Sigma (Hole S α), q ∈ d.ls → q ∈ d.zs → False :=
    fun q h₁ h₂ => hdz q (List.mem_append_left _ h₁) q h₂ rfl
  have hysz : ∀ q : Sigma (Hole S α), q ∈ d.ys → q ∈ d.zs → False :=
    fun q h₁ h₂ => hdz q (List.mem_append_right _ h₁) q h₂ rfl
  have hlsy : ∀ q : Sigma (Hole S α), q ∈ d.ls → q ∈ d.ys → False :=
    fun q h₁ h₂ => hdy q h₁ q h₂ rfl
  -- the fresh variables, the closed terms, and the rules the `lᵢ` are matched by
  obtain ⟨Ys, hYnew, hYinj⟩ := exists_fresh_holes (d.ys ++ d.zs)
    (List.nodup_append.mpr ⟨hndys, hndzs, fun a ha b hb =>
      hdz a (List.mem_append_right _ ha) b hb⟩) hV
  have htot : ∀ q : Sigma (Hole S α), ∃ (M : Term S α q.1) (t : Val S α ι q.1), q ∈ d.ls →
      XRule Γ M t ∧ XRecipeOpen Γ₁ M ∧ Val.vars t ⊆ xCovered Γ₁ ∧
        Val.isubst lv t i₀ = (q.2).subst σ ∧ P q M := by
    intro q
    by_cases h : q ∈ d.ls
    · obtain ⟨M, t, hM⟩ := hls q h
      exact ⟨M, t, fun _ => hM⟩
    · exact ⟨Term.var (Classical.arbitrary (α q.1)),
        fun _ => Term.var (Classical.arbitrary (α q.1)), fun hc => absurd hc h⟩
  choose Mf tf hMf using htot
  refine ⟨fun υ m => if (⟨υ, m⟩ : Sigma (Hole S α)) ∈ d.ls then Mf ⟨υ, m⟩
      else Term.var (Ys ⟨υ, m⟩),
    fun υ m => if (⟨υ, m⟩ : Sigma (Hole S α)) ∈ d.zs then cstTerm S α υ
      else if (⟨υ, m⟩ : Sigma (Hole S α)) ∈ d.ls then Mf ⟨υ, m⟩ else Term.var (Ys ⟨υ, m⟩),
    fun υ y => if (⟨υ, Term.var y⟩ : Sigma (Hole S α)) ∈ d.zs then cstTerm S α υ
      else Term.var y,
    fun υ m => if (⟨υ, m⟩ : Sigma (Hole S α)) ∈ d.ls then tf ⟨υ, m⟩ else fun _ => m, Ys,
    fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_,
    fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, hYnew, hYinj⟩
  · simp only [Sigma.eta, hq, ite_true]
    exact (hMf q hq).1
  · rcases List.mem_append.mp hq with h | h
    · simp only [Sigma.eta, show (q ∈ d.ls) = False from eq_false fun hc => hlsy q hc h, ite_false]
    · simp only [Sigma.eta, show (q ∈ d.ls) = False from eq_false fun hc => hlsz q hc h, ite_false]
  · rcases List.mem_append.mp hq with h | h
    · simp only [Sigma.eta, show (q ∈ d.zs) = False from eq_false (hlsz q h), ite_false]
    · simp only [Sigma.eta, show (q ∈ d.zs) = False from eq_false (hysz q h), ite_false]
  · simp only [Sigma.eta, hq, ite_true]
    exact ⟨hcst q.1, trivial⟩
  · obtain ⟨⟨z, hz⟩, -⟩ := d.zsVar q hq
    have hq' : (⟨q.1, Term.var z⟩ : Sigma (Hole S α)) ∈ d.zs := by
      rw [← hz]
      exact hq
    rw [hz, Term.subst_var]
    simp only [hq', ite_true]
  · -- `zc` fixes the `lᵢ` and the `yᵢ`, the `z_j` being variables of neither
    refine Eq.trans (subst_congr_of_vars (σ' := Term.idSubst) fun υ y hy => ?_) (Term.subst_id _)
    refine ite_eq_right fun hc => ?_
    obtain ⟨-, hzls⟩ := d.zsVar _ hc
    rcases List.mem_append.mp hq with h | h
    · exact hzls q h ⟨y, rfl, hy⟩
    · -- a `yᵢ` hole and a `z_j` hole holding the same variable are the same hole
      obtain ⟨y', hy'⟩ := d.exists_var_of_mem (List.mem_append_left _ h)
      rw [hy', Term.varFinset_var, Finset.mem_singleton] at hy
      have h1 : (⟨υ, Term.var y⟩ : Sigma (Hole S α)) = ⟨q.1, Term.var y'⟩ :=
        congrArg (fun p : Sigma α => (⟨p.1, Term.var p.2⟩ : Sigma (Hole S α))) hy
      have h2 : q = (⟨q.1, Term.var y'⟩ : Sigma (Hole S α)) := by rw [← hy']
      refine hysz q h ?_
      rw [h2, ← h1]
      exact hc
  · simp only [Sigma.eta, hq, ite_true]
    exact (hMf q hq).2.1
  · simp only [Sigma.eta, hq, ite_true]
    exact (hMf q hq).2.2.1
  · simp only [Sigma.eta, hq, ite_true]
    exact (hMf q hq).2.2.2.1
  · simp only [Sigma.eta, hq, ite_true]
    exact (hMf q hq).2.2.2.2

end HoleData

end Procedure
