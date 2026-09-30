import Procedure.Resolve
import Procedure.Narrow

/-!
# §4.4's two `Context` rules: the assignment the step moves to

The `Context` rules are the two that both *move the values* and *move the recipes*, and the thesis'
`lem:comp_context` builds their assignment in stages. This file is those stages, in the encoding's
terms.

The step fires at a redex inside the value a constraint's derivation computes: reading that
derivation as a public context over the environment rules it uses, some sub-context's instance is
not `R`-reduced. What the step offers is the same context with the *reduct* in place of that
sub-context — a public context over the same rules, plus the closed terms it puts at the holes the
rule's right-hand side does not see. So both the recipe and the value of the designated constraint
change, and every other constraint follows:

* the **recipes** move by Lemma 4.18 (`SoSys.exists_solves_substRhs`) at a fresh hole `W` standing
  for the sub-recipe the step replaces — `exists_rc_replace_hole` below, which is the `Context`
  analogue of `Coalesce`'s `exists_xSatBy_replace_recipe` and is simpler, the hole not being a
  constraint of the system;
* the **values** are then the solution of the first-order problem the constraints describe with
  those new recipes, which `Procedure/Narrow.lean`'s `exists_lv_of_symb` solves.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section Recipes

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ : XSystem S α ι}

/-- **The recipes a `Context` step moves.** The designated constraint's recipe is a context `A` over
the system's variables and a fresh hole `W`, which the old assignment fills with the sub-recipe `M`
the step replaces; filling it with the replacement `N` instead, Lemma 4.18 moves the assignment to
one that reads every constraint's recipe that way. What comes out is the new assignment, the
designated constraint's equation, the other constraints' conditions — still satisfied, their
contexts being unchanged — and Lemma 4.18's three comparisons, which are what `lem:rfun` and the
arity conditions of §4.3 then ask for. -/
theorem exists_rc_replace_hole {τ₀ : S.Srt} {X₀ : α τ₀} {W : Sigma α} {A : Term S α τ₀}
    {M N : Term S α W.1} (hwf : XSysWF Γ) (hstrat : XStrat Γ) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) (hWd : W ∉ xDed Γ) (hWp : W ∉ xPars Γ)
    (hX₀ : (⟨τ₀, X₀⟩ : Sigma α) ∈ xDed Γ)
    (hA : (A.subst (oneSubst W.2 M)).subst rc = rc τ₀ X₀)
    (hAshape : ∀ y : α τ₀, A.subst (oneSubst W.2 M) = Term.var y →
      (⟨τ₀, y⟩ : Sigma α) ∈ xPars Γ)
    (hMN : ∀ p ∈ N.varFinset,
      (⟨W.1, M.subst rc⟩ : (υ : S.Srt) × Term S α υ) ∉ (rc p.1 p.2).subterms)
    (hAleg : RecipeIn (insert W (xPars Γ ∪ xDed Γ)) A)
    (hNleg : RecipeIn (xPars Γ ∪ xDed Γ) N) :
    ∃ rc' : Subst S α α, RcOk rc' Γ ∧
      rc' τ₀ X₀ = (A.subst (oneSubst W.2 N)).subst rc' ∧
      (∀ p ∈ xDed Γ, RecipeIn (xPars Γ) (rc' p.1 p.2)) ∧
      (∀ (τ : S.Srt) (X : α τ) (s : Val S α ι τ), XItem.ded X s ∈ Γ →
        (⟨τ, X⟩ : Sigma α) ≠ ⟨τ₀, X₀⟩ → XDed (xFacts rc' lv Γ) (rc' τ X) (Val.isubst lv s)) ∧
      M.subst rc' = M.subst rc ∧ N.subst rc' = N.subst rc ∧
      (∀ p : Sigma α, rc' p.1 p.2 ≠ rc p.1 p.2 →
        (⟨W.1, M.subst rc⟩ : (υ : S.Srt) × Term S α υ) ∈ (rc p.1 p.2).subterms) ∧
      (∀ {ι' : Type} {Δ : XSystem S α ι'}, XEqv Δ (M.subst rc) (N.subst rc) →
        ∀ p : Sigma α, XEqv Δ (rc' p.1 p.2) (rc p.1 p.2)) ∧
      ∀ {ι' : Type} {Δ : XSystem S α ι'}, maxpar Δ (N.subst rc) ≤ maxpar Δ (M.subst rc) →
        ∀ p : Sigma α, maxpar Δ (rc' p.1 p.2) ≤ maxpar Δ (rc p.1 p.2) := by
  classical
  obtain ⟨U₀, C, hvars, hrhs, hCX₀, hCsubst, hCshape, hCleg, hCded⟩ :=
    exists_soSys_override (X₀ := X₀) A hwf hstrat hrc hsat hWd
  -- no context but the designated one mentions the hole
  have hWnotC : ∀ p ∈ xDed Γ, p ≠ (⟨τ₀, X₀⟩ : Sigma α) →
      (⟨W.1, W.2⟩ : Sigma α) ∉ (C p.1 p.2).varFinset := by
    intro p hp hpX hc
    rcases (hCleg p hp hpX).2 (Finset.mem_coe.mpr hc) with h | h
    · exact hWp (by simpa using h)
    · exact hWd (by simpa using h)
  have hfix : ∀ p ∈ xDed Γ, p ≠ (⟨τ₀, X₀⟩ : Sigma α) → ∀ P : Term S α W.1,
      (C p.1 p.2).subst (oneSubst W.2 P) = C p.1 p.2 :=
    fun p hp hpX P => subst_oneSubst_of_not_mem (hWnotC p hp hpX)
  -- the old assignment solves the system with the hole filled by `M`
  have hsol : (U₀.substRhs (oneSubst W.2 M)).Solves rc := by
    intro p hp
    rw [SoSys.rhs_substRhs, hrhs]
    by_cases hpX : p = (⟨τ₀, X₀⟩ : Sigma α)
    · subst hpX
      rw [hCX₀]
      exact hA.symm
    · rw [hfix p ((hvars p).mp hp) hpX M]
      exact (hCsubst p ((hvars p).mp hp) hpX).symm
  -- and no right-hand side is a variable the system constrains
  have hnv : ∀ p ∈ U₀.vars, ∀ y : α p.1,
      (U₀.substRhs (oneSubst W.2 M)).rhs p.1 p.2 = Term.var y →
        (⟨p.1, y⟩ : Sigma α) ∉ U₀.vars := by
    intro p hp y hy hc
    rw [SoSys.rhs_substRhs, hrhs] at hy
    have hpar : (⟨p.1, y⟩ : Sigma α) ∈ xPars Γ := by
      by_cases hpX : p = (⟨τ₀, X₀⟩ : Sigma α)
      · subst hpX
        rw [hCX₀] at hy
        exact hAshape y hy
      · rw [hfix p ((hvars p).mp hp) hpX M] at hy
        exact hCshape p ((hvars p).mp hp) hpX y hy
    exact hwf.not_mem_xDed hpar ((hvars _).mp hc)
  -- Lemma 4.18 at the hole
  obtain ⟨rc', hsol', hoff, hMeq, hNeq, hchange, hEqv, hmax, -⟩ :=
    SoSys.exists_solves_substRhs (X₀ := W) (M := M) (N := N) hsol hnv hMN
  have hrc' : RcOk rc' Γ := by
    intro q hq
    rw [hoff q fun hc => hwf.not_mem_xDed hq ((hvars q).mp hc)]
    exact hrc q hq
  -- the new recipes are legal, by induction on the rank of the dependency
  have hrank : (U₀.substRhs (oneSubst W.2 N)).RankOk (U₀.substRhs (oneSubst W.2 N)).rank :=
    SoSys.rankOk_of_acyclic (SoSys.acyclic_substRhs (X₀ := W) (N := N) hsol hnv hMN)
  have hlegrc : ∀ p ∈ xDed Γ, RecipeIn (xPars Γ) (rc p.1 p.2) := fun p hp =>
    recipeIn_of_xSatBy hsat hp
  have hrhsleg : ∀ p ∈ U₀.vars,
      RecipeIn (xPars Γ ∪ xDed Γ) ((U₀.substRhs (oneSubst W.2 N)).rhs p.1 p.2) := by
    intro p hp
    rw [SoSys.rhs_substRhs, hrhs]
    by_cases hpX : p = (⟨τ₀, X₀⟩ : Sigma α)
    · subst hpX
      rw [hCX₀]
      refine recipeIn_subst hAleg.1 fun q hq => ?_
      by_cases hqW : q = W
      · subst hqW
        rw [oneSubst_self]
        exact hNleg
      · rw [oneSubst_of_ne W.2 N q.2 fun hc => hqW (by simpa using hc)]
        refine ⟨pubTerm_var _, fun r hr => ?_⟩
        obtain rfl : r = q := by simpa using hr
        rcases hAleg.2 hq with h | h
        · exact absurd (by simpa using h) hqW
        · exact h
    · rw [hfix p ((hvars p).mp hp) hpX N]
      exact hCleg p ((hvars p).mp hp) hpX
  have hmain : ∀ p ∈ U₀.vars,
      (∀ q ∈ U₀.vars, (U₀.substRhs (oneSubst W.2 N)).rank q
          < (U₀.substRhs (oneSubst W.2 N)).rank p → RecipeIn (xPars Γ) (rc' q.1 q.2)) →
      RecipeIn (xPars Γ) (rc' p.1 p.2) := by
    intro p hp ih
    rw [hsol' p hp]
    refine recipeIn_subst (hrhsleg p hp).1 fun q hq => ?_
    by_cases hqv : q ∈ U₀.vars
    · exact ih q hqv (hrank p hp q hq hqv)
    · rcases (hrhsleg p hp).2 hq with hqp | hqd
      · rw [hoff q hqv, hrc q hqp]
        refine ⟨pubTerm_var _, fun r hr => ?_⟩
        obtain rfl : r = q := by simpa using hr
        exact hqp
      · rw [hoff q hqv]
        exact hlegrc q hqd
  have hall : ∀ n : ℕ, ∀ p ∈ U₀.vars,
      (U₀.substRhs (oneSubst W.2 N)).rank p ≤ n → RecipeIn (xPars Γ) (rc' p.1 p.2) := by
    intro n
    induction n with
    | zero =>
      intro p hp hrk
      exact hmain p hp fun q hq hlt => absurd (lt_of_lt_of_le hlt hrk) (Nat.not_lt_zero _)
    | succ n ih =>
      intro p hp hrk
      exact hmain p hp fun q hq hlt => ih q hq (by omega)
  refine ⟨rc', hrc', ?_, fun p hp => hall _ p ((hvars p).mpr hp) le_rfl,
    fun τ X s hit hne => ?_, hMeq, hNeq, hchange, hEqv, hmax⟩
  · have h1 := hsol' (⟨τ₀, X₀⟩ : Sigma α) ((hvars _).mpr hX₀)
    rw [SoSys.rhs_substRhs, hrhs, hCX₀] at h1
    exact h1
  · -- the other constraints keep their contexts, so their conditions hold under the new assignment
    have hXd : (⟨τ, X⟩ : Sigma α) ∈ xDed Γ := List.mem_map.mpr ⟨_, hit, rfl⟩
    have h1 := hsol' (⟨τ, X⟩ : Sigma α) ((hvars _).mpr hXd)
    rw [SoSys.rhs_substRhs, hrhs, hfix ⟨τ, X⟩ hXd hne N] at h1
    rw [h1]
    exact hCded τ X s hit hne rc' hrc'

/-- **The recipe a `Context` step offers is below the one it replaces.** The two are the same
public context: the step's premises make the images agree away from the holes the rule's right-hand
side does not see, and *closed* terms stand there — so the offered recipe names a subset of the
variables, hence needs no more parameters, and `⪰` holds by its first clause alone. -/
theorem xPrec_subst_holes {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {rcp rcp' : Subst S (Hole S α) α}
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hzcl : ∀ q ∈ d.zs, (rcp' q.1 q.2).varFinset = ∅) :
    XPrec Γ (d.ctx.subst rcp') (d.ctx.subst rcp) := by
  have hsub : (d.ctx.subst rcp').varFinset ⊆ (d.ctx.subst rcp).varFinset := by
    intro p hp
    obtain ⟨q, hq, hpq⟩ := exists_holeIn_of_mem_varFinset d.ctx hp
    rcases List.mem_append.mp (d.mem_pars_of_holeIn hq) with h | h
    · rw [hsame q h] at hpq
      exact mem_varFinset_subst_of_holeIn hq hpq
    · rw [hzcl q h] at hpq
      exact absurd hpq (Finset.notMem_empty p)
  exact ⟨Finset.sup_mono hsub, fun p hp => Or.inl (hsub hp)⟩

/-- **And so no image of a variable it names holds the recipe it replaces**, which is Lemma 4.18's
occurs-check. The replaced recipe is an application — a proper decomposition's context is not a bare
hole — so the two clauses about a variable right-hand side are vacuous, and what is left is
Lemma 4.17(5) (`not_mem_subterms_subst_of_xPrec`). -/
theorem not_mem_subterms_of_subst_holes {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    (hproper : d.Proper) {rcp rcp' : Subst S (Hole S α) α}
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hzcl : ∀ q ∈ d.zs, (rcp' q.1 q.2).varFinset = ∅) (hrc : RcOk rc Γ)
    (hlevel : ∀ p ∈ (d.ctx.subst rcp').varFinset, p ∉ xPars Γ →
      maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p) :
    ∀ p ∈ (d.ctx.subst rcp').varFinset,
      (⟨τ₀, (d.ctx.subst rcp).subst rc⟩ : (υ : S.Srt) × Term S α υ) ∉ (rc p.1 p.2).subterms := by
  obtain ⟨f, hf, Ds, hctx, -⟩ := d.exists_head hproper
  refine not_mem_subterms_subst_of_xPrec (xPrec_subst_holes d hsame hzcl) (fun y hy => ?_)
    (fun y hy => ?_) hrc hlevel
  · exact absurd hy (by rw [hctx, Term.subst_app]; simp)
  · exact absurd hy (by rw [hctx, Term.subst_app]; simp)

end Recipes

/-! ## The items a reduction of the values leaves alone

The `Context` rules do not touch the items of the system: what moves is the assignment, the
designated constraint's value being replaced by its reduct and the recipes following. So the other
items' conditions have to be read again at the moved assignment, and this is that reading — the
counterpart of `Procedure/Narrow.lean`'s `XItemOk.narrows`, with the identity as the replacement.
-/

section Items

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {rc rc' : Subst S α α}
  {lv lv' : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ Γ' pre pre' : XSystem S α ι}

/-- **An item holds again under an assignment whose values only reduced.** The constraints are the
caller's business (`hcon`), and so are the resolution records (`hrec`), the recipes having moved;
what this settles is everything else: the equalities and disequalities, because a reduction is sound
for `E`; and the normalisation conditions and the first-order records, because what they constrain
is normal already, so the reduction is empty there. -/
theorem XItemOk.reduces {it : XItem S α ι} (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs)
    (hres : XPreResolved Γ)
    (hred : ∀ (τ : S.Srt) (y : α τ) (i : ι),
      Relation.ReflTransGen (Step R) (lv τ y i) (lv' τ y i))
    (hcon : ∀ (τ : S.Srt) (X x : α τ), it = (XItem.ded X (fun _ => Term.var x) : XItem S α ι) →
      XItemOk E R false rc' lv' Γ' pre' it)
    (hsol : ∀ (τ : S.Srt) (x : α τ) (t : Val S α ι τ), XItem.solFo x t ∈ Γ →
      ∀ i : ι, Normal R (Val.isubst lv t i))
    (hrec : ∀ (τ : S.Srt) (X : α τ) (M : Term S α τ), XItem.solSo X M ∈ Γ →
      rc' τ X = M.subst rc')
    (hmem : it ∈ Γ) (h : XItemOk E R false rc lv Γ pre it) :
    XItemOk E R false rc' lv' Γ' pre' it := by
  have hconv : ∀ {υ : S.Srt} (u : Val S α ι υ), Val.Eqv E (Val.isubst lv u) (Val.isubst lv' u) :=
    fun u i => conv_of_reflTransGen_sound hRE (reflTransGen_isubst hred u i)
  cases it with
  | pub w t => exact trivial
  | know M t => exact trivial
  | eqn Zs M N => exact trivial
  | @ded υ X t =>
    obtain ⟨x, rfl⟩ := hres.varRhs _ hmem
    exact hcon υ X x rfl
  | eq u v => exact ((hconv u).symm.trans h).trans (hconv v)
  | neq u v => exact Val.Neqv.congr (hconv u).symm (hconv v).symm h
  | @norm υ t =>
    intro i
    rw [← (h i).eq_of_reflTransGen (reflTransGen_isubst hred t i)]
    exact h i
  | @solFo υ y t =>
    funext i
    have hn : Normal R (Val.isubst lv t i) := hsol υ y t hmem i
    have hnx : Normal R (lv υ y i) := by
      rw [congrFun h i]
      exact hn
    rw [← hnx.eq_of_reflTransGen (hred υ y i),
      ← hn.eq_of_reflTransGen (reflTransGen_isubst hred t i)]
    exact congrFun h i
  | solSo X M => exact hrec _ X M hmem

/-- **The run the step leaves, item by item.** The prefix each item is read at does not move — the
`Context` rules change no item of the system — so the only clauses to re-establish are the
constraints' (`hded`, at the prefix each one sits at) and the records' (`hrec`). -/
theorem xRunsFrom_reduces (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hres : XPreResolved Γ)
    (hred : ∀ (τ : S.Srt) (y : α τ) (i : ι),
      Relation.ReflTransGen (Step R) (lv τ y i) (lv' τ y i))
    (hsolnorm : ∀ (τ : S.Srt) (x : α τ) (t : Val S α ι τ), XItem.solFo x t ∈ Γ →
      ∀ i : ι, Normal R (Val.isubst lv t i))
    (hded : ∀ (τ : S.Srt) (X x : α τ) (p tail : XSystem S α ι),
      Γ = p ++ XItem.ded X (fun _ => Term.var x) :: tail →
      XItemOk E R false rc' lv' Γ' p (XItem.ded X (fun _ => Term.var x) : XItem S α ι))
    (hrec : ∀ (τ : S.Srt) (X : α τ) (M : Term S α τ), XItem.solSo X M ∈ Γ →
      rc' τ X = M.subst rc') :
    ∀ {Δ p tail : XSystem S α ι}, Γ = p ++ Δ ++ tail →
      XRunsFrom E R false rc lv Γ p Δ → XRunsFrom E R false rc' lv' Γ' p Δ := by
  intro Δ
  induction Δ with
  | nil => intro _ _ _ _; exact trivial
  | cons it rest ih =>
    intro p tail hsplit h
    have hsplit' : Γ = p ++ it :: (rest ++ tail) := by
      rw [hsplit]
      simp
    have hmem : it ∈ Γ := by
      rw [hsplit']
      exact List.mem_append_right _ (List.mem_cons_self ..)
    refine ⟨XItemOk.reduces hRE hres hred (fun τ X x hit => ?_) hsolnorm hrec hmem h.1,
      ih (p := p ++ [it]) (tail := tail) (by rw [hsplit]; simp) h.2⟩
    subst hit
    exact hded τ X x p (rest ++ tail) hsplit'

/-- **The whole system, satisfied by the moved assignment.** This is
`exists_xSatBy_of_constraints` with the values allowed to *reduce*: the constraints' conditions are
the caller's (`hded`), the records of `σ` are patched here, and everything else is
`XItemOk.reduces`. -/
theorem exists_xSatBy_of_constraints_reduces {rc₁ : Subst S α α} (hwf : XSysWF Γ)
    (hsat : XSatBy E R false rc lv Γ) (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs)
    (hres : XPreResolved Γ)
    (hred : ∀ (τ : S.Srt) (y : α τ) (i : ι),
      Relation.ReflTransGen (Step R) (lv τ y i) (lv' τ y i))
    (hsolnorm : ∀ (τ : S.Srt) (x : α τ) (t : Val S α ι τ), XItem.solFo x t ∈ Γ →
      ∀ i : ι, Normal R (Val.isubst lv t i))
    (hrc₁ : RcOk rc₁ Γ)
    (hded : ∀ (τ : S.Srt) (X : α τ) (s : Val S α ι τ), XItem.ded X s ∈ Γ →
      XDed (xFacts rc₁ lv' Γ) (rc₁ τ X) (Val.isubst lv' s))
    (hleg₁ : ∀ p ∈ xDed Γ, RecipeIn (xPars Γ) (rc₁ p.1 p.2))
    (hmax : ∀ p ∈ xDed Γ, maxpar Γ (rc₁ p.1 p.2) ≤ maxpar Γ (rc p.1 p.2)) :
    ∃ rc₂ : Subst S α α,
      (∀ (τ : S.Srt) (x : α τ), (∀ M : Term S α τ, XItem.solSo x M ∉ Γ) → rc₂ τ x = rc₁ τ x) ∧
      (∀ (τ : S.Srt) (x : α τ) (M : Term S α τ), XItem.solSo x M ∈ Γ → rc₂ τ x = M.subst rc₁) ∧
      RcOk rc₂ Γ ∧ XSatBy E R false rc₂ lv' Γ := by
  classical
  -- the assignment, patched at the variables the system has resolved
  have hpatch : ∀ (τ : S.Srt) (x : α τ), ∃ P : Term S α τ,
      (∀ M : Term S α τ, XItem.solSo x M ∈ Γ → P = M.subst rc₁) ∧
        ((∀ M : Term S α τ, XItem.solSo x M ∉ Γ) → P = rc₁ τ x) := by
    intro τ x
    by_cases hx : ∃ M : Term S α τ, XItem.solSo x M ∈ Γ
    · obtain ⟨M, hM⟩ := hx
      refine ⟨M.subst rc₁, fun M' hM' => ?_, fun hc => absurd hM (hc M)⟩
      rw [eq_of_solSo_mem hwf hM' hM]
    · exact ⟨rc₁ τ x, fun M hM => absurd ⟨M, hM⟩ hx, fun _ => rfl⟩
  choose rc₂ hrec hnorec using hpatch
  have hfacts₂ : xFacts rc₂ lv' Γ = xFacts rc₁ lv' Γ :=
    xFacts_congr_rc fun it hit q hq =>
      hnorec q.1 q.2 fun P hP' => not_solSo_of_mem_recipeVars hwf hit hq hP'
  have hrcok₂ : RcOk rc₂ Γ := by
    intro q hq
    rw [hnorec q.1 q.2 fun M hM => not_solSo_of_mem_xPars hwf hq hM]
    exact hrc₁ q hq
  refine ⟨rc₂, hnorec, hrec, hrcok₂, ?_⟩
  -- the constraints hold at their own positions, and the records by construction
  have hded₂ : ∀ (τ : S.Srt) (X x : α τ) (p tail : XSystem S α ι),
      Γ = p ++ XItem.ded X (fun _ => Term.var x) :: tail →
      XItemOk E R false rc₂ lv' Γ p (XItem.ded X (fun _ => Term.var x) : XItem S α ι) := by
    intro τ X x p tail hsplit
    have hit : XItem.ded X (fun _ => Term.var x) ∈ Γ := by
      rw [hsplit]
      exact List.mem_append_right _ (List.mem_cons_self ..)
    have hXd : (⟨τ, X⟩ : Sigma α) ∈ xDed Γ := List.mem_map.mpr ⟨_, hit, rfl⟩
    have hrc₂X : rc₂ τ X = rc₁ τ X :=
      hnorec τ X fun M hM => not_solSo_of_ded_mem hwf hit hM
    -- the old condition gives the legality the new recipe inherits, position by position
    obtain ⟨hlegold, -⟩ := hsat.ok_of_eq hsplit
    have hbr := subset_xPars_iff_maxpar_le (Γ₁ := p)
      (Γ₂ := XItem.ded X (fun _ => Term.var x) :: tail) (M := rc τ X)
      (hlegold.2.trans (by rw [xPars_append]; exact Set.subset_union_left))
    have hmaxold : maxpar (p ++ XItem.ded X (fun _ => Term.var x) :: tail) (rc τ X) ≤ nPars p :=
      hbr.mp hlegold.2
    have hvarsX : ↑(rc₂ τ X).varFinset
        ⊆ xPars (p ++ XItem.ded X (fun _ => Term.var x) :: tail) := by
      rw [hrc₂X, ← hsplit]
      exact (hleg₁ _ hXd).2
    refine ⟨⟨by rw [hrc₂X]; exact (hleg₁ _ hXd).1,
      (subset_xPars_iff_maxpar_le hvarsX).mpr ?_⟩, ?_⟩
    · rw [← hsplit] at hmaxold ⊢
      rw [hrc₂X]
      exact le_trans (hmax _ hXd) hmaxold
    · rw [hrc₂X, hfacts₂]
      exact hded τ X _ hit
  have hsolSo₂ : ∀ (τ : S.Srt) (X : α τ) (M : Term S α τ), XItem.solSo X M ∈ Γ →
      rc₂ τ X = M.subst rc₂ := by
    intro τ X M hit
    rw [hrec τ X M hit]
    refine (Term.subst_congr fun q hq => ?_).symm
    exact hnorec q.1 q.2 fun P hP' =>
      not_solSo_of_mem_recipeVars hwf hit (Finset.mem_coe.mpr hq) hP'
  exact xRunsFrom_reduces hRE hres hred hsolnorm hded₂ hsolSo₂ (p := []) (tail := [])
    (by simp) hsat

end Items

/-! ## The premise of `lem:comp_context`

The thesis' premise names a public context `C₀` over environment rules, a position `p` in it, and
the redex `C = C₀|_p`. In this encoding that is a *derivation with one sub-derivation left open*,
and the hole has two sides: a second-order variable `W` where the sub-recipe sits, and a
first-order variable `h` where the value it computes sits. Filling both — the recipe by any `Q`
that derives a value `u`, the value by `u` itself — gives back a derivation, which is the clause
`fill` below; the old
derivation is the case `Q := M`, `u := the redex's value`, and the step's is `Q := N`,
`u := the reduct's`.

This is the one datum the two `Context` lemmas take rather than build, exactly as the thesis does.
Building it from a derivation is an induction on the position, and belongs with the progression
lemma, which is what has to *guess* the step. -/

section Premise

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **A constraint's derivation with one sub-derivation left open.** -/
structure CtxHole (Γ : XSystem S α ι) (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    {τ₀ : S.Srt} (X₀ x₀ : α τ₀) {υ : S.Srt} (W h : α υ) where
  /-- The recipe side: the constraint's recipe, with `W` where the replaced sub-recipe sits. -/
  ctxR : Term S α τ₀
  /-- The value side: the value it computes, with `h` where that sub-recipe's value sits. -/
  ctxV : Val S α ι τ₀
  /-- The sub-recipe the step replaces, and the value it computes. -/
  sub : Term S α υ
  subVal : Val S α ι υ
  /-- The recipe side reads as the constraint's recipe. -/
  readR : (ctxR.subst (oneSubst W sub)).subst rc = rc τ₀ X₀
  /-- Its leaves are the system's variables and the hole. -/
  legR : RecipeIn (insert (⟨υ, W⟩ : Sigma α) (xPars Γ ∪ xDed Γ)) ctxR
  /-- If the recipe side is a variable at all it is a parameter, which is what Lemma 4.18 asks of
  a right-hand side. -/
  shapeR : ∀ y : α τ₀, ctxR.subst (oneSubst W sub) = Term.var y → (⟨τ₀, y⟩ : Sigma α) ∈ xPars Γ
  /-- The value side reads as the constraint's value, the hole carrying the sub-recipe's value. -/
  readV : Val.isubst (updSubst lv h subVal) ctxV = Val.isubst lv (fun _ => Term.var x₀)
  /-- Every variable of the value side that a constraint asks for ranks below the constraint's own
  recipe, which is Lemma 4.20's second half at this derivation. -/
  rankV : ∀ z ∈ Val.vars ctxV, ∀ Y : α z.1, XItem.ded Y (fun _ => Term.var z.2) ∈ Γ →
    maxpar Γ (rc z.1 Y) < maxpar Γ (rc τ₀ X₀) ∨
      (maxpar Γ (rc z.1 Y) ≤ maxpar Γ (rc τ₀ X₀) ∧ (rc z.1 Y).size < (rc τ₀ X₀).size)
  /-- **And filling the hole on both sides gives a derivation again**: this is the derivation the
  premise is, read at whatever the step puts there. -/
  fill : ∀ (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ) (Q : Term S α υ)
    (u : Val S α ι υ), RcOk rc' Γ → XDed (xFacts rc' lv' Γ) (Q.subst rc') u →
    XDed (xFacts rc' lv' Γ) ((ctxR.subst (oneSubst W Q)).subst rc')
      (Val.isubst (updSubst lv' h u) ctxV)

end Premise

end Procedure
