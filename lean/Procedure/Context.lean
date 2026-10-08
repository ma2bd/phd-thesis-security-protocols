import Procedure.Resolve
import Procedure.Narrow
import Compute.Unifier
import Compute.Decomp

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
    (htot : XTotStratSys Γ)
    (hlevel : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (hsat : XSatBy E R false rc lv Γ) (hWd : W ∉ xDed Γ) (hWp : W ∉ xPars Γ)
    (hX₀ : (⟨τ₀, X₀⟩ : Sigma α) ∈ xDed Γ)
    (hA : (A.subst (oneSubst W.2 M)).subst rc = rc τ₀ X₀)
    (hAshape : ∀ y : α τ₀, A.subst (oneSubst W.2 M) = Term.var y →
      (⟨τ₀, y⟩ : Sigma α) ∈ xPars Γ)
    (hMN : ∀ p ∈ N.varFinset,
      (⟨W.1, M.subst rc⟩ : (υ : S.Srt) × Term S α υ) ∉ (rc p.1 p.2).subterms)
    (hAleg : RecipeIn (insert W (xPars Γ ∪ xDed Γ)) A) (hNpub : PubTerm N)
    (hNvars : ∀ p ∈ N.varFinset,
      p ∈ xDed Γ ∨ RecipeIn (xPars Γ) (rc p.1 p.2)) :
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
      (∀ {ι' : Type} {Δ : XSystem S α ι'}, maxpar Δ (N.subst rc) ≤ maxpar Δ (M.subst rc) →
        ∀ p : Sigma α, maxpar Δ (rc' p.1 p.2) ≤ maxpar Δ (rc p.1 p.2)) ∧
      ∀ p : Sigma α, rc' p.1 p.2 ≠ rc p.1 p.2 →
        p = (⟨τ₀, X₀⟩ : Sigma α) ∨ dedLevel Γ (⟨τ₀, X₀⟩ : Sigma α) < dedLevel Γ p := by
  classical
  obtain ⟨U₀, C, hvars, hrhs, hCX₀, hCsubst, hCshape, hCleg, hCtot, hCded⟩ :=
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
  -- the variables a new right-hand side may name: those the system constrains, and those the
  -- *old* assignment already sends to a closed recipe — which is where a step's own fresh
  -- second-order variables sit (finding 59)
  set V : Set (Sigma α) := {p : Sigma α | p ∈ xDed Γ ∨ RecipeIn (xPars Γ) (rc p.1 p.2)} with hV
  have hVmono : xPars Γ ∪ xDed Γ ⊆ V := by
    intro p hp
    rcases hp with hp | hp
    · refine Or.inr ⟨?_, fun r hr => ?_⟩
      · rw [hrc p hp]
        exact pubTerm_var _
      · rw [hrc p hp] at hr
        obtain rfl : r = p := by simpa using hr
        exact hp
    · exact Or.inl hp
  have hrhsleg : ∀ p ∈ U₀.vars,
      RecipeIn V ((U₀.substRhs (oneSubst W.2 N)).rhs p.1 p.2) := by
    intro p hp
    rw [SoSys.rhs_substRhs, hrhs]
    by_cases hpX : p = (⟨τ₀, X₀⟩ : Sigma α)
    · subst hpX
      rw [hCX₀]
      refine recipeIn_subst hAleg.1 fun q hq => ?_
      by_cases hqW : q = W
      · subst hqW
        rw [oneSubst_self]
        exact ⟨hNpub, fun r hr => hNvars r (Finset.mem_coe.mp hr)⟩
      · rw [oneSubst_of_ne W.2 N q.2 fun hc => hqW (by simpa using hc)]
        refine ⟨pubTerm_var _, fun r hr => ?_⟩
        obtain rfl : r = q := by simpa using hr
        rcases hAleg.2 hq with h | h
        · exact absurd (by simpa using h) hqW
        · exact hVmono h
    · rw [hfix p ((hvars p).mp hp) hpX N]
      exact RecipeIn.mono hVmono (hCleg p ((hvars p).mp hp) hpX)
  have hmain : ∀ p ∈ U₀.vars,
      (∀ q ∈ U₀.vars, (U₀.substRhs (oneSubst W.2 N)).rank q
          < (U₀.substRhs (oneSubst W.2 N)).rank p → RecipeIn (xPars Γ) (rc' q.1 q.2)) →
      RecipeIn (xPars Γ) (rc' p.1 p.2) := by
    intro p hp ih
    rw [hsol' p hp]
    refine recipeIn_subst (hrhsleg p hp).1 fun q hq => ?_
    by_cases hqv : q ∈ U₀.vars
    · exact ih q hqv (hrank p hp q hq hqv)
    · rw [hoff q hqv]
      rcases (hrhsleg p hp).2 hq with hqd | hqrc
      · exact absurd ((hvars q).mpr hqd) hqv
      · exact hqrc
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
  -- **The arity reading of Lemma 4.18's movement clause** (finding 79). A recipe that moved has
  -- a *variable of its own context* that moved: the two assignments solve the same right-hand
  -- side, which for every constraint but the designated one is the context unchanged. That
  -- variable is no parameter — a parameter is its own recipe under either assignment — so total
  -- stratification of the context puts its arity strictly below the context's `maxpar`, hence
  -- below the constraint's own arity. Reading this down the chain, the only recipes that move are
  -- the designated constraint's and those of *strictly larger* arity, which is the thesis'
  -- `X_iλ'' ≠ X_iλ ⟹ X_i = X_0 ∨ ar(X_0) < ar(X_i)`.
  have hstep : ∀ p : Sigma α, p ≠ (⟨τ₀, X₀⟩ : Sigma α) → rc' p.1 p.2 ≠ rc p.1 p.2 →
      ∃ z ∈ (C p.1 p.2).varFinset, dedLevel Γ z < dedLevel Γ p ∧ rc' z.1 z.2 ≠ rc z.1 z.2 := by
    intro p hpX hne
    by_cases hpd : p ∈ xDed Γ
    · have h1 : rc' p.1 p.2 = (C p.1 p.2).subst rc' := by
        rw [hsol' p ((hvars p).mpr hpd), SoSys.rhs_substRhs, hrhs, hfix p hpd hpX N]
      have h2 : rc p.1 p.2 = (C p.1 p.2).subst rc := (hCsubst p hpd hpX).symm
      have h3 : ∃ z ∈ (C p.1 p.2).varFinset, rc' z.1 z.2 ≠ rc z.1 z.2 := by
        by_contra hc
        refine hne ?_
        rw [h1, h2]
        refine Term.subst_congr fun z hz => ?_
        by_contra hz2
        exact hc ⟨z, hz, hz2⟩
      obtain ⟨z, hz, hzne⟩ := h3
      refine ⟨z, hz, ?_, hzne⟩
      have h4 : dedLevel Γ z < maxpar Γ (C p.1 p.2) :=
        dedLevel_lt_of_totStrat (hCtot htot p hpd hpX) hz
      have h5 : maxpar Γ (C p.1 p.2) ≤ maxpar Γ ((C p.1 p.2).subst rc) :=
        maxpar_le_maxpar_subst hrc _
      rw [hCsubst p hpd hpX] at h5
      have h6 := hlevel p hpd
      omega
    · exact absurd (hoff p fun hc => hpd ((hvars p).mp hc)) hne
  have harity : ∀ (n : ℕ) (p : Sigma α), dedLevel Γ p ≤ n → rc' p.1 p.2 ≠ rc p.1 p.2 →
      p = (⟨τ₀, X₀⟩ : Sigma α) ∨ dedLevel Γ (⟨τ₀, X₀⟩ : Sigma α) < dedLevel Γ p := by
    intro n
    induction n with
    | zero =>
      intro p hp hne
      by_cases hpX : p = (⟨τ₀, X₀⟩ : Sigma α)
      · exact Or.inl hpX
      · obtain ⟨z, -, hlt, -⟩ := hstep p hpX hne
        omega
    | succ n ih =>
      intro p hp hne
      by_cases hpX : p = (⟨τ₀, X₀⟩ : Sigma α)
      · exact Or.inl hpX
      · obtain ⟨z, -, hlt, hzne⟩ := hstep p hpX hne
        rcases ih z (by omega) hzne with rfl | hlt'
        · exact Or.inr hlt
        · exact Or.inr (by omega)
  refine ⟨rc', hrc', ?_, fun p hp => hall _ p ((hvars p).mpr hp) le_rfl,
    fun τ X s hit hne => ?_, hMeq, hNeq, hchange, hEqv, hmax,
    fun p hne => harity (dedLevel Γ p) p le_rfl hne⟩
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
    (hred : ∀ p ∈ xVars Γ, ∀ i : ι,
      Relation.ReflTransGen (Step R) (lv p.1 p.2 i) (lv' p.1 p.2 i))
    (hcon : ∀ (τ : S.Srt) (X x : α τ), it = (XItem.ded X (fun _ => Term.var x) : XItem S α ι) →
      XItemOk E R false rc' lv' Γ' pre' it)
    (hsol : ∀ (τ : S.Srt) (x : α τ) (t : Val S α ι τ), XItem.solFo x t ∈ Γ →
      ∀ i : ι, Normal R (Val.isubst lv t i))
    (hrec : ∀ (τ : S.Srt) (X : α τ) (M : Term S α τ), XItem.solSo X M ∈ Γ →
      rc' τ X = M.subst rc')
    (hmem : it ∈ Γ) (h : XItemOk E R false rc lv Γ pre it) :
    XItemOk E R false rc' lv' Γ' pre' it := by
  have hredt : ∀ {υ : S.Srt} (t : Val S α ι υ), (∀ p ∈ Val.vars t, p ∈ xVars Γ) → ∀ i : ι,
      Relation.ReflTransGen (Step R) (Val.isubst lv t i) (Val.isubst lv' t i) := by
    intro υ t ht i
    exact Step.reflTransGen_subst_of_varFinset (t i) fun q hq =>
      hred q (ht q (Set.mem_iUnion.mpr ⟨i, by simpa using hq⟩)) i
  have hvals : ∀ {υ : S.Srt} (t : Val S α ι υ), Val.vars t ⊆ XItem.valVars it →
      ∀ p ∈ Val.vars t, p ∈ xVars Γ :=
    fun t hsub p hp => mem_xVars_of_mem_xValVars (Set.mem_biUnion hmem (hsub hp))
  have hconv : ∀ {υ : S.Srt} (t : Val S α ι υ), Val.vars t ⊆ XItem.valVars it →
      Val.Eqv E (Val.isubst lv t) (Val.isubst lv' t) :=
    fun t hsub i => conv_of_reflTransGen_sound hRE (hredt t (hvals t hsub) i)
  cases it with
  | pub w => exact trivial
  | know M t => exact trivial
  | eqn Zs M N => exact trivial
  | @ded υ X t =>
    obtain ⟨x, rfl⟩ := hres.varRhs _ hmem
    exact hcon υ X x rfl
  | eq u v =>
    exact ((hconv u (by rw [XItem.valVars]; exact Set.subset_union_left)).symm.trans h).trans
      (hconv v (by rw [XItem.valVars]; exact Set.subset_union_right))
  | neq u v =>
    exact Val.Neqv.congr (hconv u (by rw [XItem.valVars]; exact Set.subset_union_left)).symm
      (hconv v (by rw [XItem.valVars]; exact Set.subset_union_right)).symm h
  | @norm υ t =>
    intro i
    rw [← (h i).eq_of_reflTransGen
      (hredt t (hvals t (by rw [XItem.valVars])) i)]
    exact h i
  | @solFo υ y t =>
    funext i
    have hn : Normal R (Val.isubst lv t i) := hsol υ y t hmem i
    have hnx : Normal R (lv υ y i) := by
      rw [congrFun h i]
      exact hn
    have hy : (⟨υ, y⟩ : Sigma α) ∈ xVars Γ :=
      mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (List.mem_map.mpr ⟨_, hmem, rfl⟩))
    rw [← hnx.eq_of_reflTransGen (hred _ hy i),
      ← hn.eq_of_reflTransGen (hredt t (hvals t (by rw [XItem.valVars])) i)]
    exact congrFun h i
  | solSo X M => exact hrec _ X M hmem

/-- **The run the step leaves, item by item.** The prefix each item is read at does not move — the
`Context` rules change no item of the system — so the only clauses to re-establish are the
constraints' (`hded`, at the prefix each one sits at) and the records' (`hrec`). -/
theorem xRunsFrom_reduces (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hres : XPreResolved Γ)
    (hred : ∀ p ∈ xVars Γ, ∀ i : ι,
      Relation.ReflTransGen (Step R) (lv p.1 p.2 i) (lv' p.1 p.2 i))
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
theorem exists_xSatBy_of_constraints_reduces {rc₁ : Subst S α α} {Γf : XSystem S α ι}
    (hwf : XSysWF Γ) (hsat : XSatBy E R false rc lv Γ) (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs)
    (hres : XPreResolved Γ)
    (hred : ∀ p ∈ xVars Γ, ∀ i : ι,
      Relation.ReflTransGen (Step R) (lv p.1 p.2 i) (lv' p.1 p.2 i))
    (hsolnorm : ∀ (τ : S.Srt) (x : α τ) (t : Val S α ι τ), XItem.solFo x t ∈ Γ →
      ∀ i : ι, Normal R (Val.isubst lv t i))
    (hrc₁ : RcOk rc₁ Γ)
    (hded : ∀ (τ : S.Srt) (X : α τ) (s : Val S α ι τ), XItem.ded X s ∈ Γ →
      XDed (xFacts rc₁ lv' Γf) (rc₁ τ X) (Val.isubst lv' s))
    (hleg₁ : ∀ p ∈ xDed Γ, RecipeIn (xPars Γ) (rc₁ p.1 p.2))
    (hmax : ∀ p ∈ xDed Γ, maxpar Γ (rc₁ p.1 p.2) ≤ maxpar Γ (rc p.1 p.2))
    (hΓext : ∀ it ∈ Γf, ∀ q ∈ XItem.recipeVars it, ∀ M : Term S α q.1,
      XItem.solSo q.2 M ∉ Γ) :
    ∃ rc₂ : Subst S α α,
      (∀ (τ : S.Srt) (x : α τ), (∀ M : Term S α τ, XItem.solSo x M ∉ Γ) → rc₂ τ x = rc₁ τ x) ∧
      (∀ (τ : S.Srt) (x : α τ) (M : Term S α τ), XItem.solSo x M ∈ Γ → rc₂ τ x = M.subst rc₁) ∧
      RcOk rc₂ Γ ∧ XRunsFrom E R false rc₂ lv' Γf [] Γ := by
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
  have hfacts₂ : xFacts rc₂ lv' Γf = xFacts rc₁ lv' Γf :=
    xFacts_congr_rc fun it hit q hq => hnorec q.1 q.2 (hΓext it hit q hq)
  have hrcok₂ : RcOk rc₂ Γ := by
    intro q hq
    rw [hnorec q.1 q.2 fun M hM => not_solSo_of_mem_xPars hwf hq hM]
    exact hrc₁ q hq
  refine ⟨rc₂, hnorec, hrec, hrcok₂, ?_⟩
  -- the constraints hold at their own positions, and the records by construction
  have hded₂ : ∀ (τ : S.Srt) (X x : α τ) (p tail : XSystem S α ι),
      Γ = p ++ XItem.ded X (fun _ => Term.var x) :: tail →
      XItemOk E R false rc₂ lv' Γf p (XItem.ded X (fun _ => Term.var x) : XItem S α ι) := by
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
  /-- The value side is over the system's own variables and the hole. -/
  varsV : ∀ z ∈ Val.vars ctxV, z ∈ xVars Γ ∨ z = (⟨υ, h⟩ : Sigma α)
  /-- Every variable of the value side that a constraint asks for ranks below the constraint's own
  recipe, which is Lemma 4.20's second half at this derivation. -/
  rankV : ∀ z ∈ Val.vars ctxV, ∀ Y : α z.1, XItem.ded Y (fun _ => Term.var z.2) ∈ Γ →
    maxpar Γ (rc z.1 Y) < maxpar Γ (rc τ₀ X₀) ∨
      (maxpar Γ (rc z.1 Y) ≤ maxpar Γ (rc τ₀ X₀) ∧ (rc z.1 Y).size < (rc τ₀ X₀).size)
  /-- **And filling the hole on both sides gives a derivation again**: this is the derivation the
  premise is, read at whatever the step puts there. The facts are any set containing the system's,
  because `Context-1`'s offered recipe derives the reduct only through the rule that step *adds*
  (finding 59). -/
  fill : ∀ (F : Set (XFact S α ι)) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (Q : Term S α υ) (u : Val S α ι υ), RcOk rc' Γ → xFacts rc' lv' Γ ⊆ F →
    XDed F (Q.subst rc') u →
    XDed F ((ctxR.subst (oneSubst W Q)).subst rc') (Val.isubst (updSubst lv' h u) ctxV)

end Premise

/-! ## The assignment the step moves to

Everything is in place. The recipes move by Lemma 4.18 at the hole, each constraint's entry in the
first-order problem is its derivation under the *new* recipes — for the designated one through
`CtxHole.fill`, filled with the reduct — the solver returns the reduced values, and
`exists_xSatBy_of_constraints_reduces` closes the system. -/

section Assignment

variable [Kinds S] [DecidableEq (Sigma α)] [Nonempty ι] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ : XSystem S α ι}

/-- **The assignment a `Context` step moves to.** The step's premise is `c`; `N` is the recipe it
offers and `uv` the reduct that recipe derives, read symbolically so that the derivation holds under
*any* assignment; `λ₁` is `λ ⊎ μ₀`, the assignment extended at the rewrite rule's own variables, and
`λ₀` is where the hole's value has been reduced. The derivations are read in the facts of `Γf`, the
system the step **builds**, because `Context-1`'s offered recipe derives the reduct only through the
rule that step adds (finding 59); what comes out is the pair the step needs — the recipes Lemma 4.18
moved, the values the first-order problem solves for, the reductions the measure is spent on — with
the old items' conditions read in `Γf`, which is what `comp_context₁`/`₂` now ask for. The offered
recipe is asked only to be public and to name variables the *old* assignment already sends to a
closed recipe — which is where the fresh second-order variables of the block sit, their recipes
being an input of the step (finding 59) — and not to be legal in the old system, which for
`Context-1` it is not. The last conclusion is the one the **measure** needs: at the designated
constraint the value does not merely reduce but *moves*. The hole holds a redex where the step
leaves the reduct, so the two readings of the context differ there (`subst_eq_of_subst_eq`), and a
value that reduced to another and back would not have moved at all
(`ARS.Terminating.eq_of_reflTransGen`) — which is why the hole's occurrence and the termination of
`R` are inputs (finding 62).

What is asked of `Γf` is deliberately less than its well-formedness: its rules' *recipes* are legal
where they stand (`XRulesLegal`), and each rule satisfies Proposition 4.19 **at the variables the
old system covers** (`XRuleOkOn Γ`). That is all the inversion of the designated constraint's
derivation and Lemma 4.20's ranking use, and it is all a `Context-1` block satisfies before the
unifier has run: the rule the step adds has the rewrite rule's own right-hand side as its value, and
those variables are fresh for the old system — covered only once the unifier has sent them inside
the matched terms (finding 60). Reading the ranking at the *old* system is what makes the fresh
constraints' own recipes irrelevant to it, which is why no condition on them is left here. -/
theorem exists_xSatBy_context {τ₀ : S.Srt} {X₀ x₀ : α τ₀} {υ : S.Srt} {W hh : α υ}
    {N : Term S α υ} {uv : Val S α ι υ} {υ₂ : S.Srt} {pat tgt : Term S α υ₂}
    {Γf : XSystem S α ι}
    {lv₁ : ∀ τ : S.Srt, α τ → Val S α ι τ} (c : CtxHole Γ rc lv X₀ x₀ W hh)
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (hres : XPreResolved Γ) (hrc : RcOk rc Γ)
    (htot : XTotStratSys Γ)
    (hlevel : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    -- the system the step builds, whose facts the moved derivations are read in
    (hΓsub : ∀ it ∈ Γ, it ∈ Γf) (hlegf : XRulesLegal Γf) (hparsf : xPars Γf ⊆ xPars Γ)
    (hstratf : ∀ (ν : S.Srt) (M : Term S α ν) (t : Val S α ι ν), XRule Γf M t →
      XRuleOkOn Γ M t)
    (hΓext : ∀ it ∈ Γf, ∀ q ∈ XItem.recipeVars it, ∀ M : Term S α q.1,
      XItem.solSo q.2 M ∉ Γ)
    (hsat : XSatBy E R false rc lv Γ) (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs)
    (hsolnorm : ∀ (τ : S.Srt) (x : α τ) (t : Val S α ι τ), XItem.solFo x t ∈ Γ →
      ∀ i : ι, Normal R (Val.isubst lv t i))
    (hW : (⟨υ, W⟩ : Sigma α) ∉ xVars Γ) (hhfresh : (⟨υ, hh⟩ : Sigma α) ∉ xVars Γ)
    (hX₀ : XItem.ded X₀ (fun _ => Term.var x₀) ∈ Γ)
    (hNpub : PubTerm N)
    (hNvars : ∀ p ∈ N.varFinset, p ∈ xDed Γ ∨ RecipeIn (xPars Γ) (rc p.1 p.2))
    (hMN : ∀ p ∈ N.varFinset,
      (⟨υ, c.sub.subst rc⟩ : (ν : S.Srt) × Term S α ν) ∉ (rc p.1 p.2).subterms)
    (hmaxN : ∀ {ι' : Type} {Δ : XSystem S α ι'},
      maxpar Δ (N.subst rc) ≤ maxpar Δ (c.sub.subst rc))
    (hNded : ∀ (rc'' : Subst S α α) (lv'' : ∀ τ : S.Srt, α τ → Val S α ι τ), RcOk rc'' Γ →
      (∀ p : Sigma α, (⟨υ, c.sub.subst rc⟩ : (ν : S.Srt) × Term S α ν) ∉ (rc p.1 p.2).subterms →
        rc'' p.1 p.2 = rc p.1 p.2) →
      XDed (xFacts rc'' lv'' Γf) (N.subst rc'') (Val.isubst lv'' uv))
    (hredex : ∀ i : ι, Relation.ReflTransGen (Step R) (c.subVal i) (Val.isubst lv₁ uv i))
    (hterm : Terminating R) (hholeocc : (⟨υ, hh⟩ : Sigma α) ∈ Val.vars c.ctxV)
    (hmove : ∀ i : ι, c.subVal i ≠ Val.isubst lv₁ uv i)
    (hlv₁Γ : ∀ p ∈ xVars Γ, lv₁ p.1 p.2 = lv p.1 p.2) (hlv₁h : lv₁ υ hh = c.subVal)
    (hnorm₀ : ∀ p ∈ pat.varFinset, ∀ i : ι, Normal R (lv₁ p.1 p.2 i))
    (hkey₀ : ∀ i : ι, Relation.ReflTransGen (Step R)
      (pat.subst fun ν z => lv₁ ν z i) (tgt.subst fun ν z => lv₁ ν z i))
    (hfresh : ∀ p ∈ tgt.varFinset, p ∉ xVars Γ) :
    ∃ (rc'' : Subst S α α) (lv'' : ∀ τ : S.Srt, α τ → Val S α ι τ), RcOk rc'' Γ ∧
      XRunsFrom E R false rc'' lv'' Γf [] Γ ∧
      (∀ (τ : S.Srt) (y : α τ), (∀ X : α τ, XItem.ded X (fun _ => Term.var y) ∉ Γ) →
        lv'' τ y = lv₁ τ y) ∧
      (∀ (τ : S.Srt) (y : α τ) (i : ι),
        Relation.ReflTransGen (Step R) (lv₁ τ y i) (lv'' τ y i)) ∧
      (∀ p : Sigma α, (∀ M : Term S α p.1, XItem.solSo p.2 M ∉ Γ) →
        (⟨υ, c.sub.subst rc⟩ : (ν : S.Srt) × Term S α ν) ∉ (rc p.1 p.2).subterms →
          rc'' p.1 p.2 = rc p.1 p.2) ∧
      (∀ p : Sigma α, (∀ M : Term S α p.1, XItem.solSo p.2 M ∉ Γ) →
        rc'' p.1 p.2 ≠ rc p.1 p.2 →
          p = (⟨τ₀, X₀⟩ : Sigma α) ∨ dedLevel Γ (⟨τ₀, X₀⟩ : Sigma α) < dedLevel Γ p) ∧
      (∀ p : Sigma α, (∀ M : Term S α p.1, XItem.solSo p.2 M ∉ Γ) →
        maxpar Γ (rc'' p.1 p.2) ≤ maxpar Γ (rc p.1 p.2)) ∧
      (∀ (k : ℕ) (V : Set (Sigma α)),
        (∀ p ∈ V, ∀ X : α p.1, XItem.ded X (fun _ => Term.var p.2) ∈ Γ →
          (⟨p.1, X⟩ : Sigma α) ≠ ⟨τ₀, X₀⟩ ∧ dedLevel Γ (⟨p.1, X⟩ : Sigma α) ≤ k ∧
            ∀ (ν : S.Srt) (M : Term S α ν) (u : Val S α ι ν), XRule Γf M u →
              maxpar Γ M ≤ k → ∀ z ∈ Val.vars u, z ∈ V) →
        ∀ p ∈ V, lv'' p.1 p.2 = lv₁ p.1 p.2) ∧
      ∃ j : ι, lv'' τ₀ x₀ j ≠ lv τ₀ x₀ j := by
  classical
  have hWd : (⟨υ, W⟩ : Sigma α) ∉ xDed Γ := fun hc =>
    hW (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ hc)))
  have hWp : (⟨υ, W⟩ : Sigma α) ∉ xPars Γ := fun hc =>
    hW (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xPars_subset_xBound _ hc)))
  have hX₀d : (⟨τ₀, X₀⟩ : Sigma α) ∈ xDed Γ := List.mem_map.mpr ⟨_, hX₀, rfl⟩
  -- the recipes move
  obtain ⟨rc', hrc', hX₀eq, hleg', hother, hMeq, hNeq, hchange, hEqv, hmax, harity⟩ :=
    exists_rc_replace_hole (X₀ := X₀) (W := (⟨υ, W⟩ : Sigma α)) (A := c.ctxR) (M := c.sub)
      (N := N) hwf hstrat hrc htot hlevel hsat hWd hWp hX₀d c.readR c.shapeR hMN c.legR hNpub
      hNvars
  have hlevel' : ∀ p ∈ xDed Γ, maxpar Γ (rc' p.1 p.2) ≤ dedLevel Γ p := fun p hp =>
    le_trans (hmax hmaxN p) (hlevel p hp)
  -- the system the step builds reads the same recipes, its parameters being the old ones
  have hrcf' : RcOk rc' Γf := RcOk.mono hparsf hrc'
  have hfsub : ∀ (rc'' : Subst S α α) (lv'' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      xFacts rc'' lv'' Γ ⊆ xFacts rc'' lv'' Γf :=
    fun rc'' lv'' => xFacts_mono rc'' lv'' hΓsub
  -- the extension at the rule's variables is invisible to the system
  have hfactsext : ∀ rc'' : Subst S α α, xFacts rc'' lv₁ Γ = xFacts rc'' lv Γ := fun rc'' =>
    xFacts_congr_lv fun it hit p hp =>
      hlv₁Γ p (mem_xVars_of_mem_xValVars (Set.mem_biUnion hit hp))
  -- each constraint's entry in the first-order problem: the value its *new* recipe derives
  have key : ∀ (τ : S.Srt) (y : α τ), ∃ (X : α τ) (w : Val S α ι τ),
      ∀ X' : α τ, XItem.ded X' (fun _ => Term.var y) ∈ Γ →
        X' = X ∧
        (∀ i : ι, Relation.ReflTransGen (Step R) (lv₁ τ y i) (Val.isubst lv₁ w i)) ∧
        (∀ z ∈ Val.vars w, ∀ Y : α z.1, XItem.ded Y (fun _ => Term.var z.2) ∈ Γ →
          maxpar Γ (rc' z.1 Y) < maxpar Γ (rc' τ X) ∨
            (maxpar Γ (rc' z.1 Y) ≤ maxpar Γ (rc' τ X) ∧
              (rc' z.1 Y).size < (rc' τ X).size)) ∧
        (∀ lv'' : ∀ ν : S.Srt, α ν → Val S α ι ν,
          XDed (xFacts rc' lv'' Γf) (rc' τ X) (Val.isubst lv'' w)) ∧
        (∀ lv'' : ∀ ν : S.Srt, α ν → Val S α ι ν,
          (∀ q ∈ Val.vars w, ∀ i : ι,
            Relation.ReflTransGen (Step R) (lv₁ q.1 q.2 i) (lv'' q.1 q.2 i)) →
          ∀ i : ι, Relation.ReflTransGen (Step R) (Val.isubst lv₁ w i) (Val.isubst lv'' w i)) ∧
        ((⟨τ, X'⟩ : Sigma α) = ⟨τ₀, X₀⟩ → ∃ j : ι, Val.isubst lv₁ w j ≠ lv₁ τ y j) ∧
        (∀ z ∈ Val.vars w, ∃ q : XFact S α ι,
          q ∈ xFacts Term.idSubst (dsubstVars S α ι) Γf ∧ z ∈ Val.vars q.2.2 ∧
            (⟨q.1, (q.2.1).subst rc'⟩ : (ν : S.Srt) × Term S α ν) ∈ (rc' τ X).subterms) ∧
        ((⟨τ, X'⟩ : Sigma α) ≠ ⟨τ₀, X₀⟩ → Val.isubst lv₁ w = lv₁ τ y) := by
    intro τ y
    by_cases hy : ∃ X : α τ, XItem.ded X (fun _ => Term.var y) ∈ Γ
    · obtain ⟨X, hit⟩ := hy
      -- the value the new recipe derives, and the reduction the old value makes to it
      have hstep : ∃ v : Val S α ι τ, XDed (xFacts rc' lv₁ Γf) (rc' τ X) v ∧
          (∀ i : ι, Relation.ReflTransGen (Step R) (lv₁ τ y i) (v i)) ∧
          ((⟨τ, X⟩ : Sigma α) = ⟨τ₀, X₀⟩ → ∃ j : ι, v j ≠ lv₁ τ y j) ∧
          ((⟨τ, X⟩ : Sigma α) ≠ ⟨τ₀, X₀⟩ → v = lv₁ τ y) := by
        by_cases hXX₀ : (⟨τ, X⟩ : Sigma α) = ⟨τ₀, X₀⟩
        · -- the designated constraint: the step's recipe derives the reduct in place
          obtain rfl : τ = τ₀ := congrArg Sigma.fst hXX₀
          obtain rfl : X = X₀ := by simpa using hXX₀
          obtain rfl : y = x₀ := by
            have h1 := eq_of_ded_mem hwf hit hX₀
            simpa using congrFun h1 (Classical.arbitrary ι)
          have hyΓ : (⟨τ, y⟩ : Sigma α) ∈ xVars Γ :=
            mem_xVars_of_mem_xValVars (Set.mem_biUnion hit (by
              rw [XItem.valVars]
              exact Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, by
                rw [Finset.mem_coe, Term.varFinset_var]
                exact Finset.mem_singleton_self _⟩))
          have hagree : ∀ z ∈ Val.vars c.ctxV,
              (updSubst lv hh c.subVal) z.1 z.2 = lv₁ z.1 z.2 := by
            intro z hz
            rcases c.varsV z hz with hzv | rfl
            · have hzne : z ≠ (⟨υ, hh⟩ : Sigma α) := fun hc => hhfresh (hc ▸ hzv)
              rw [updSubst_of_ne _ _ _ _ hzne, hlv₁Γ z hzv]
            · rw [updSubst_self, hlv₁h]
          have hold : Val.isubst lv₁ c.ctxV = lv₁ τ y := by
            have h1 : Val.isubst (updSubst lv hh c.subVal) c.ctxV = Val.isubst lv₁ c.ctxV := by
              funext j
              exact subst_congr_of_vars fun ν z hz =>
                congrFun (hagree ⟨ν, z⟩ (Set.mem_iUnion.mpr ⟨j, by simpa using hz⟩)) j
            rw [← h1, c.readV, isubst_var, hlv₁Γ _ hyΓ]
          refine ⟨Val.isubst (updSubst lv₁ hh (Val.isubst lv₁ uv)) c.ctxV, ?_, fun i => ?_,
            fun _ => ?_, fun hc => absurd rfl hc⟩
          · rw [hX₀eq]
            refine c.fill _ rc' lv₁ N (Val.isubst lv₁ uv) hrc' (hfsub rc' lv₁)
              (hNded rc' lv₁ hrc' fun p hp => ?_)
            by_contra hc
            exact hp (hchange p hc)
          · -- the old value is the same context with the redex, which reduces to the reduct
            rw [← hold]
            refine Step.reflTransGen_subst_of_varFinset (c.ctxV i) fun q hq => ?_
            by_cases hqh : q = (⟨υ, hh⟩ : Sigma α)
            · rw [hqh, updSubst_self, hlv₁h]
              exact hredex i
            · rw [updSubst_of_ne _ _ _ _ hqh]
          · -- and it moved, the hole holding a redex where the reduct now stands
            obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hholeocc
            refine ⟨j, fun hc => ?_⟩
            rw [← hold] at hc
            have h2 := subst_eq_of_subst_eq (t := c.ctxV j) hc (⟨υ, hh⟩ : Sigma α)
              (Finset.mem_coe.mp hj)
            rw [updSubst_self, hlv₁h] at h2
            exact hmove j h2.symm
        · -- every other constraint keeps its value, its context being untouched
          have hyΓ : (⟨τ, y⟩ : Sigma α) ∈ xVars Γ :=
            mem_xVars_of_mem_xValVars (Set.mem_biUnion hit (by
              rw [XItem.valVars]
              exact Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, by
                rw [Finset.mem_coe, Term.varFinset_var]
                exact Finset.mem_singleton_self _⟩))
          refine ⟨lv₁ τ y, ?_, fun i => Relation.ReflTransGen.refl, fun hc => absurd hc hXX₀,
            fun _ => rfl⟩
          have h1 : XDed (xFacts rc' lv Γ) (rc' τ X) (lv τ y) := by
            have h2 := hother τ X (fun _ => Term.var y) hit hXX₀
            rwa [isubst_var] at h2
          have h3 : XDed (xFacts rc' lv₁ Γ) (rc' τ X) (lv τ y) := by
            rw [hfactsext rc']
            exact h1
          rw [hlv₁Γ ⟨τ, y⟩ hyΓ]
          exact XDed.mono (hfsub rc' lv₁) h3
      obtain ⟨v, hdedv, hredv, hvne, hvfix⟩ := hstep
      obtain ⟨C, w, hC, hw, -, -, hused, hder, hcong⟩ :=
        exists_symb_ctx_of_xDed (R := R) hlegf hrcf' hdedv
      refine ⟨X, w, fun X' hit' => ?_⟩
      have hXX' : X' = X := by
        have h1 : (⟨τ, X'⟩ : Sigma α) = ⟨τ, X⟩ := eq_of_asked_eq hres hit' hit rfl
        simpa using h1
      refine ⟨hXX', fun i => ?_, fun z hz Y hitY => ?_, fun lv'' => ?_,
        (fun lv'' hredlv => hcong lv'' hredlv), fun heq => ?_, hused,
        fun hne => hw.trans (hvfix (hXX' ▸ hne))⟩
      · rw [hw]
        exact hredv i
      · obtain ⟨p, hcovp, hlt⟩ := covering_lt_of_uses hwf hrc' hlevel' hstratf hused z hz
          (mem_xCovered_of_ded_var hitY hz)
        obtain rfl : p = (⟨z.1, Y⟩ : Sigma α) :=
          eq_of_xCovers_of_preResolved hres hitY hcovp
        rcases hlt with hlt | ⟨hle, hps⟩
        · exact Or.inl hlt
        · exact Or.inr ⟨hle, Term.size_lt_of_isProperSubterm hps⟩
      · rw [← hC]
        exact hder rc' lv'' hrcf'
      · obtain ⟨j, hj⟩ := hvne (hXX' ▸ heq)
        exact ⟨j, by rw [hw]; exact hj⟩
    · exact ⟨y, fun _ => Term.var y, fun X' hit' => absurd ⟨X', hit'⟩ hy⟩
  choose Xof wof hof using key
  -- the first-order problem, solved
  obtain ⟨lv', hcon', hoff', hon', hred', hstable⟩ :=
    exists_lv_of_symb (lv := lv₁) (a := pat) (b := tgt) hwf hres
      hfresh hnorm₀ lv₁ (fun _ _ _ => Relation.ReflTransGen.refl) (fun _ _ => rfl) hkey₀
      (fun lv'' => xFacts rc' lv'' Γf) Xof wof wof
      fun τ y X' hit => ⟨(hof τ y X' hit).1, (hof τ y X' hit).2.1, Set.subset_union_left,
        (hof τ y X' hit).2.2.1, (hof τ y X' hit).2.2.2.1,
        fun lv'' _ hredlv => (hof τ y X' hit).2.2.2.2.1 lv'' hredlv⟩
  -- and the whole system, satisfied by the pair the step leaves
  have hredsys : ∀ p ∈ xVars Γ, ∀ i : ι,
      Relation.ReflTransGen (Step R) (lv p.1 p.2 i) (lv' p.1 p.2 i) := by
    intro p hp i
    rw [← hlv₁Γ p hp]
    exact hred' p.1 p.2 i
  have hded' : ∀ (τ : S.Srt) (X : α τ) (s : Val S α ι τ), XItem.ded X s ∈ Γ →
      XDed (xFacts rc' lv' Γf) (rc' τ X) (Val.isubst lv' s) := by
    intro τ X s hit
    obtain ⟨x, rfl⟩ := hres.varRhs _ hit
    exact hcon' τ X x hit
  obtain ⟨rc₂, hrc₂off, -, hrcok₂, hsat₂⟩ :=
    exists_xSatBy_of_constraints_reduces (rc₁ := rc') (lv' := lv') (Γf := Γf) hwf hsat hRE hres
      hredsys hsolnorm hrc' hded' hleg' (fun p hp => hmax hmaxN p) hΓext
  refine ⟨rc₂, lv', hrcok₂, hsat₂, hoff', hred', fun p hps hpsub => ?_, fun p hps hne => ?_,
    fun p hps => ?_, fun k V hV p hp => ?_, ?_⟩
  · -- away from what the system resolves and from the recipes the replaced one sits in, the
    -- assignment has not moved
    rw [hrc₂off p.1 p.2 hps]
    by_contra hc
    exact hpsub (hchange p hc)
  · -- and a recipe that *did* move is the designated constraint's or one of larger arity
    rw [hrc₂off p.1 p.2 hps] at hne
    exact harity p hne
  · -- nor does any of them need more parameters than it did
    rw [hrc₂off p.1 p.2 hps]
    exact hmax hmaxN p
  · -- and where the frame below the cut is read it has not moved either: the constraints there
    -- are untouched, and the rules their recipes reach stay below the cut
    refine hstable V (fun q hq X hitX => ⟨rfl, fun z hz => ?_,
      (hof q.1 q.2 X hitX).2.2.2.2.2.2.2 (hV q hq X hitX).1⟩) p hp
    have hXeq : Xof q.1 q.2 = X := ((hof q.1 q.2 X hitX).1).symm
    obtain ⟨r, hr, hzr, hsub⟩ := (hof q.1 q.2 X hitX).2.2.2.2.2.2.1 z hz
    obtain ⟨M, u, hrule, hM, hu⟩ := exists_xRule_of_mem_xFacts (fun _ _ => rfl) hr
    rw [Term.subst_id] at hM
    rw [Val.isubst_dsubstVars] at hu
    refine (hV q hq X hitX).2.2 r.1 M u hrule ?_ z ?_
    · refine le_trans (maxpar_le_maxpar_subst hrc' M) (le_trans ?_ (hV q hq X hitX).2.1)
      refine le_trans (maxpar_le_of_mem_subterms (q := ⟨r.1, M.subst rc'⟩) ?_)
        (hlevel' _ (List.mem_map.mpr ⟨_, hitX, rfl⟩))
      rw [← hM, ← hXeq]
      exact hsub
    · rw [hu]
      exact hzr
  -- and the designated constraint's value *moved*: the hole held a redex where the reduct now
  -- stands, and a value that reduced to another and back would not have moved at all
  obtain ⟨j, hj⟩ := (hof τ₀ x₀ X₀ hX₀).2.2.2.2.2.1 rfl
  have hx₀Γ : (⟨τ₀, x₀⟩ : Sigma α) ∈ xVars Γ :=
    mem_xVars_of_mem_xValVars (Set.mem_biUnion hX₀ (by
      rw [XItem.valVars]
      exact Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, by
        rw [Finset.mem_coe, Term.varFinset_var]
        exact Finset.mem_singleton_self _⟩))
  refine ⟨j, fun hc => ?_⟩
  have hlvx : lv τ₀ x₀ j = lv₁ τ₀ x₀ j := (congrFun (hlv₁Γ _ hx₀Γ) j).symm
  have hca : Val.isubst lv' (wof τ₀ x₀) j = lv₁ τ₀ x₀ j := by
    rw [← congrFun (hon' τ₀ X₀ x₀ hX₀) j, hc, hlvx]
  exact hj (((hterm τ₀).eq_of_reflTransGen ((hof τ₀ x₀ X₀ hX₀).2.1 j)
    (hca ▸ (hof τ₀ x₀ X₀ hX₀).2.2.2.2.1 lv' (fun q _ i => hred' q.1 q.2 i) j)).symm)

end Assignment

/-! ## `Context-2` and the frame below the cut

The last thing the phase a `Context-2` step opens needs is `lem:comp_context`'s final conclusion:
the quadruples the restricted frame still owes, at the equations the system *already* carried, are
none. The step inserts a block that offers no rule, so the new frame is the image of the old one
(`xFactsStrat_context₂`); it publishes nothing and its constraints are fresh, so the levels are the
old ones (`xLevelsOk_block`); and it moves neither the values nor the recipes the frame below the
cut reads, which is what `rStar_subst_subset_of_below` consumes. -/

section Below

variable [Kinds S] [DecidableEq (Sigma α)] {rc rc' : Subst S α α}
  {lv lv' : ∀ τ : S.Srt, α τ → Val S α ι τ} {μ : Subst S α α} {xs : List (Sigma α)}

/-- **A `Context` step owes no quadruple at the equations it carried.** This is the thesis'
`Rfun*(λ′, Φ₁μ, Ψ, t) = ∅` for the case that learns no rule (`procedure.tex:5136`), read as the
congruence findings 78 and 79 make it: `Ψ` is the *old* list of equations, not enlarged by the one
the step records, and the hypothesis consumed is `R(λ,Σ,t) = ∅` at the unrestricted frame.

Read at the block abstractly, and at an **away**-frame: the two `Context` rules insert different
blocks, and the one that publishes a recipe needs that recipe kept out of the new frame, which is
the only thing the inclusion `hfacts` has to say (findings 66 and 76). -/
theorem rStar_eq_empty_block {Γ₁ Γ₂ Θ : XSystem S α ι}
    {Ψ : XSystem S α ι} {k : ℕ} {V : Set (Sigma α)}
    {exc : Option ((τ : S.Srt) × Term S α τ)}
    (hwf : XSysWF (Γ₁ ++ Γ₂))
    (hΨΓ : ∀ it ∈ Ψ, it ∈ Γ₁ ++ Γ₂)
    (htoteq : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ → XTotStratEqn (Γ₁ ++ Γ₂) Zs A B)
    (hpar : ∀ jt ∈ Θ, XItem.par jt = none)
    (hfr : ∀ jt ∈ Θ, ∀ p : Sigma α,
      XItem.dedVar jt = some p → p ∉ xDed (Γ₁ ++ Γ₂))
    (hfacts : xFactsAway (xSubstFo μ (Γ₁ ++ Θ ++ Γ₂) ++ xRecordsFo xs μ) k exc
      ⊆ xFactsSubst₂ Term.idSubst μ (xFactsBelow (Γ₁ ++ Γ₂) k))
    (hrc : RcOk rc (Γ₁ ++ Γ₂))
    (hlevel : ∀ p ∈ xDed (Γ₁ ++ Γ₂),
      maxpar (Γ₁ ++ Γ₂) (rc p.1 p.2) ≤ dedLevel (Γ₁ ++ Γ₂) p)
    (hmaxpar : ∀ p ∈ V,
      maxpar (Γ₁ ++ Γ₂) (rc' p.1 p.2) ≤ maxpar (Γ₁ ++ Γ₂) (rc p.1 p.2))
    (hlv' : compFo μ lv' = lv')
    (hagree : ∀ q ∈ xFactsBelow (Γ₁ ++ Γ₂) k, ∀ p ∈ Val.vars q.2.2,
      lv' p.1 p.2 = lv p.1 p.2)
    (hfix : ∀ p ∈ V, (p ∈ xDed (Γ₁ ++ Γ₂) → dedLevel (Γ₁ ++ Γ₂) p < k) →
      rc' p.1 p.2 = rc p.1 p.2)
    (hFV : ∀ q ∈ xFactsBelow (Γ₁ ++ Γ₂) k, (↑(q.2.1).varFinset : Set (Sigma α)) ⊆ V)
    (hΨV : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ →
      (↑A.varFinset : Set (Sigma α)) ⊆ V ∧ (↑B.varFinset : Set (Sigma α)) ⊆ V)
    {υ : S.Srt} {u : Val S α ι υ}
    (hempty : rStar (Γ₁ ++ Γ₂) rc lv (xFactsStrat (Γ₁ ++ Γ₂)) Ψ u = ∅) :
    rStar (xSubstFo μ (Γ₁ ++ Θ ++ Γ₂) ++ xRecordsFo xs μ) rc' lv'
        (xFactsAway (xSubstFo μ (Γ₁ ++ Θ ++ Γ₂) ++ xRecordsFo xs μ) k exc) Ψ u
      = ∅ := by
  have hlev : XLevelsOk (Γ₁ ++ Γ₂)
      (xSubstFo μ (Γ₁ ++ Θ ++ Γ₂) ++ xRecordsFo xs μ) := xLevelsOk_block hpar hfr
  have h0 : rStar (Γ₁ ++ Γ₂) rc lv (xFactsBelow (Γ₁ ++ Γ₂) k) Ψ u = ∅ :=
    Set.subset_eq_empty (rStar_mono_facts fun r hr => hr.1) hempty
  have h1 : quadSubst Term.idSubst μ ''
      rStar (Γ₁ ++ Γ₂) rc lv (xFactsBelow (Γ₁ ++ Γ₂) k) Ψ u = ∅ := by
    rw [h0, Set.image_empty]
  refine Set.subset_eq_empty ?_ h1
  rw [rStar_congr_levels hlev]
  refine subset_trans (rStar_mono_facts hfacts) ?_
  refine subset_trans ?_ (rStar_subst_subset_of_below (ρ := Term.idSubst)
    (F := xFactsBelow (Γ₁ ++ Γ₂) k) (Ψ := Ψ) (V := V) (lv := lv) (lv' := lv') (k := k)
    hwf hΨΓ (compSo_id rc') hlv' hagree hfix hFV hΨV hmaxpar htoteq (fun q hq => hq.2.1)
    (fun q hq => xTotStrat_of_mem_xFactsStrat hq.1)
    (fun q hq => varFinset_subset_of_mem_xFactsStrat hwf hq.1) hrc hlevel)
  rw [xSubstSo_id]

/-- **And the same read off the step's own data.** The two sets the previous lemma is parametrised
by are determined by the system: the variables the frame and the carried equations can see are the
system's own and none of them is resolved (`not_solSo_of_mem_xPars`,
`not_solSo_of_mem_recipeVars`), and there the recipes have not moved — which is Lemma 4.18's
movement clause in the arity form finding 79 gives it, the designated constraint's own arity being
the cut. -/
theorem rStar_eq_empty_block_of_move {Γ₁ Γ₂ Θ : XSystem S α ι} {τ₀ : S.Srt} {X₀ : α τ₀}
    {Ψ : XSystem S α ι} {rc₁ : Subst S α α}
    {exc : Option ((τ : S.Srt) × Term S α τ)}
    (hwf : XSysWF (Γ₁ ++ Γ₂))
    (hX₀ : (⟨τ₀, X₀⟩ : Sigma α) ∈ xDed (Γ₁ ++ Γ₂))
    (hΨΓ : ∀ it ∈ Ψ, it ∈ Γ₁ ++ Γ₂)
    (htoteq : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ → XTotStratEqn (Γ₁ ++ Γ₂) Zs A B)
    (hpar : ∀ jt ∈ Θ, XItem.par jt = none)
    (hfr : ∀ jt ∈ Θ, ∀ p : Sigma α,
      XItem.dedVar jt = some p → p ∉ xDed (Γ₁ ++ Γ₂))
    (hfacts : xFactsAway (xSubstFo μ (Γ₁ ++ Θ ++ Γ₂) ++ xRecordsFo xs μ)
        (dedLevel (Γ₁ ++ Γ₂) (⟨τ₀, X₀⟩ : Sigma α)) exc
      ⊆ xFactsSubst₂ Term.idSubst μ
        (xFactsBelow (Γ₁ ++ Γ₂) (dedLevel (Γ₁ ++ Γ₂) (⟨τ₀, X₀⟩ : Sigma α))))
    (hrc : RcOk rc (Γ₁ ++ Γ₂))
    (hlevel : ∀ p ∈ xDed (Γ₁ ++ Γ₂),
      maxpar (Γ₁ ++ Γ₂) (rc p.1 p.2) ≤ dedLevel (Γ₁ ++ Γ₂) p)
    (hrc₁Γ : ∀ p ∈ xVars (Γ₁ ++ Γ₂), rc₁ p.1 p.2 = rc p.1 p.2)
    (hmaxpar : ∀ p : Sigma α, (∀ M : Term S α p.1, XItem.solSo p.2 M ∉ (Γ₁ ++ Γ₂)) →
      maxpar (Γ₁ ++ Γ₂) (rc' p.1 p.2) ≤ maxpar (Γ₁ ++ Γ₂) (rc₁ p.1 p.2))
    (hmove : ∀ p : Sigma α, (∀ M : Term S α p.1, XItem.solSo p.2 M ∉ (Γ₁ ++ Γ₂)) →
      rc' p.1 p.2 ≠ rc₁ p.1 p.2 →
      p = (⟨τ₀, X₀⟩ : Sigma α) ∨
        dedLevel (Γ₁ ++ Γ₂) (⟨τ₀, X₀⟩ : Sigma α) < dedLevel (Γ₁ ++ Γ₂) p)
    (hlv' : compFo μ lv' = lv')
    (hagree : ∀ q ∈ xFactsBelow (Γ₁ ++ Γ₂) (dedLevel (Γ₁ ++ Γ₂) (⟨τ₀, X₀⟩ : Sigma α)),
      ∀ p ∈ Val.vars q.2.2, lv' p.1 p.2 = lv p.1 p.2)
    {υ : S.Srt} {u : Val S α ι υ}
    (hempty : rStar (Γ₁ ++ Γ₂) rc lv (xFactsStrat (Γ₁ ++ Γ₂)) Ψ u = ∅) :
    rStar (xSubstFo μ (Γ₁ ++ Θ ++ Γ₂) ++ xRecordsFo xs μ) rc' lv'
        (xFactsAway (xSubstFo μ (Γ₁ ++ Θ ++ Γ₂) ++ xRecordsFo xs μ)
          (dedLevel (Γ₁ ++ Γ₂) (⟨τ₀, X₀⟩ : Sigma α)) exc) Ψ u = ∅ := by
  classical
  refine rStar_eq_empty_block (V := {p : Sigma α | p ∈ xVars (Γ₁ ++ Γ₂) ∧
      ∀ M : Term S α p.1, XItem.solSo p.2 M ∉ (Γ₁ ++ Γ₂)}) hwf hΨΓ htoteq hpar hfr hfacts
    hrc hlevel ?_ hlv' hagree ?_ ?_ ?_ hempty
  · -- the parameters the equations need, read at either assignment
    intro p hp
    rw [← hrc₁Γ p hp.1]
    exact hmaxpar p hp.2
  · -- the recipes have not moved below the cut
    intro p hp hdl
    by_contra hne
    rcases hmove p hp.2 (fun hc => hne (hc.trans (hrc₁Γ p hp.1))) with heq | hgt
    · rw [heq] at hdl
      exact absurd (hdl hX₀) (by omega)
    · have hpd : p ∈ xDed (Γ₁ ++ Γ₂) := by
        by_contra hc
        rw [dedLevel_eq_zero_of_not_mem hc] at hgt
        omega
      exact absurd (hdl hpd) (by omega)
  · -- the frame's recipes name the system's own variables, none of them resolved
    intro q hq p hp
    have hit' := xRule_of_mem_xFactsStrat hq.1
    exact ⟨mem_xVars_of_mem_recipeVars hit' hp, fun M =>
      not_solSo_of_mem_recipeVars hwf hit' hp⟩
  · -- and so do the equations the phase carries
    intro Zs υ' A B hmem
    exact ⟨fun p hp => ⟨mem_xVars_of_mem_recipeVars (hΨΓ _ hmem) (Or.inl hp),
        fun M => not_solSo_of_mem_recipeVars hwf (hΨΓ _ hmem) (Or.inl hp)⟩,
      fun p hp => ⟨mem_xVars_of_mem_recipeVars (hΨΓ _ hmem) (Or.inr hp),
        fun M => not_solSo_of_mem_recipeVars hwf (hΨΓ _ hmem) (Or.inr hp)⟩⟩

/-- **At `Context-2`'s block**, which offers no rule, so nothing has to be kept out of the new
frame: its rules are the old ones with the unifier applied to their values. -/
theorem rStar_eq_empty_context₂_of_move {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {X₀ : α τ₀}
    {ν₀ : S.Srt} {l : Term S α ν₀} (d : Decomp l) {ctx' : Term S (Hole S α) ν₀}
    {rcp : Subst S (Hole S α) α} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {Ψ : XSystem S α ι} {rc₁ : Subst S α α}
    (hwf : XSysWF (Γ₁ ++ Γ₂)) (htot : XTotStratSys (Γ₁ ++ Γ₂))
    (hX₀ : (⟨τ₀, X₀⟩ : Sigma α) ∈ xDed (Γ₁ ++ Γ₂))
    (hΨΓ : ∀ it ∈ Ψ, it ∈ Γ₁ ++ Γ₂)
    (htoteq : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ → XTotStratEqn (Γ₁ ++ Γ₂) Zs A B)
    (hfr : ∀ jt ∈ d.block₂ (ι := ι) Ys rcp ctx', ∀ p : Sigma α,
      XItem.dedVar jt = some p → p ∉ xDed (Γ₁ ++ Γ₂))
    (hrc : RcOk rc (Γ₁ ++ Γ₂))
    (hlevel : ∀ p ∈ xDed (Γ₁ ++ Γ₂),
      maxpar (Γ₁ ++ Γ₂) (rc p.1 p.2) ≤ dedLevel (Γ₁ ++ Γ₂) p)
    (hrc₁Γ : ∀ p ∈ xVars (Γ₁ ++ Γ₂), rc₁ p.1 p.2 = rc p.1 p.2)
    (hmaxpar : ∀ p : Sigma α, (∀ M : Term S α p.1, XItem.solSo p.2 M ∉ (Γ₁ ++ Γ₂)) →
      maxpar (Γ₁ ++ Γ₂) (rc' p.1 p.2) ≤ maxpar (Γ₁ ++ Γ₂) (rc₁ p.1 p.2))
    (hmove : ∀ p : Sigma α, (∀ M : Term S α p.1, XItem.solSo p.2 M ∉ (Γ₁ ++ Γ₂)) →
      rc' p.1 p.2 ≠ rc₁ p.1 p.2 →
      p = (⟨τ₀, X₀⟩ : Sigma α) ∨
        dedLevel (Γ₁ ++ Γ₂) (⟨τ₀, X₀⟩ : Sigma α) < dedLevel (Γ₁ ++ Γ₂) p)
    (hlv' : compFo μ lv' = lv')
    (hagree : ∀ q ∈ xFactsBelow (Γ₁ ++ Γ₂) (dedLevel (Γ₁ ++ Γ₂) (⟨τ₀, X₀⟩ : Sigma α)),
      ∀ p ∈ Val.vars q.2.2, lv' p.1 p.2 = lv p.1 p.2)
    {υ : S.Srt} {u : Val S α ι υ}
    (hempty : rStar (Γ₁ ++ Γ₂) rc lv (xFactsStrat (Γ₁ ++ Γ₂)) Ψ u = ∅) :
    rStar (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) rc' lv'
        (xFactsBelow (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ)
          (dedLevel (Γ₁ ++ Γ₂) (⟨τ₀, X₀⟩ : Sigma α))) Ψ u = ∅ :=
  rStar_eq_empty_block_of_move hwf hX₀ hΨΓ htoteq (par_eq_none_of_mem_block₂ d) hfr
    (xFactsBelow_subset_substs (xLevelsOk_block (par_eq_none_of_mem_block₂ d) hfr) (by simp)
      (xFactsStrat_context₂ d htot))
    hrc hlevel hrc₁Γ hmaxpar hmove hlv' hagree hempty

/-- **And at `Context-1`'s**, where the rule the step publishes is kept out of the frame
(`xFactsAway_context₁`) — the one difference between the two branches at this point, and the whole
of what excusing a rule costs the thesis' `Rfun*(λ′, Φ₁μ, Ψ, t) = ∅` (findings 66 and 76). -/
theorem rStar_eq_empty_context₁_of_move {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {X₀ : α τ₀}
    {ν₀ : S.Srt} {l r : Term S α ν₀} (d : Decomp l)
    {rcp rcp' : Subst S (Hole S α) α} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {Ψ : XSystem S α ι} {rc₁ : Subst S α α}
    (hwf : XSysWF (Γ₁ ++ Γ₂)) (htot : XTotStratSys (Γ₁ ++ Γ₂))
    (hX₀ : (⟨τ₀, X₀⟩ : Sigma α) ∈ xDed (Γ₁ ++ Γ₂))
    (hΨΓ : ∀ it ∈ Ψ, it ∈ Γ₁ ++ Γ₂)
    (htoteq : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ → XTotStratEqn (Γ₁ ++ Γ₂) Zs A B)
    (hfr : ∀ jt ∈ d.block₁ (ι := ι) Ys rcp rcp' r, ∀ p : Sigma α,
      XItem.dedVar jt = some p → p ∉ xDed (Γ₁ ++ Γ₂))
    (hrc : RcOk rc (Γ₁ ++ Γ₂))
    (hlevel : ∀ p ∈ xDed (Γ₁ ++ Γ₂),
      maxpar (Γ₁ ++ Γ₂) (rc p.1 p.2) ≤ dedLevel (Γ₁ ++ Γ₂) p)
    (hrc₁Γ : ∀ p ∈ xVars (Γ₁ ++ Γ₂), rc₁ p.1 p.2 = rc p.1 p.2)
    (hmaxpar : ∀ p : Sigma α, (∀ M : Term S α p.1, XItem.solSo p.2 M ∉ (Γ₁ ++ Γ₂)) →
      maxpar (Γ₁ ++ Γ₂) (rc' p.1 p.2) ≤ maxpar (Γ₁ ++ Γ₂) (rc₁ p.1 p.2))
    (hmove : ∀ p : Sigma α, (∀ M : Term S α p.1, XItem.solSo p.2 M ∉ (Γ₁ ++ Γ₂)) →
      rc' p.1 p.2 ≠ rc₁ p.1 p.2 →
      p = (⟨τ₀, X₀⟩ : Sigma α) ∨
        dedLevel (Γ₁ ++ Γ₂) (⟨τ₀, X₀⟩ : Sigma α) < dedLevel (Γ₁ ++ Γ₂) p)
    (hlv' : compFo μ lv' = lv')
    (hagree : ∀ q ∈ xFactsBelow (Γ₁ ++ Γ₂) (dedLevel (Γ₁ ++ Γ₂) (⟨τ₀, X₀⟩ : Sigma α)),
      ∀ p ∈ Val.vars q.2.2, lv' p.1 p.2 = lv p.1 p.2)
    {υ : S.Srt} {u : Val S α ι υ}
    (hempty : rStar (Γ₁ ++ Γ₂) rc lv (xFactsStrat (Γ₁ ++ Γ₂)) Ψ u = ∅) :
    rStar (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) rc' lv'
        (xFactsAway (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
          (dedLevel (Γ₁ ++ Γ₂) (⟨τ₀, X₀⟩ : Sigma α))
          (some (⟨ν₀, d.ctx.subst rcp'⟩ : (ν : S.Srt) × Term S α ν))) Ψ u = ∅ :=
  rStar_eq_empty_block_of_move hwf hX₀ hΨΓ htoteq (par_eq_none_of_mem_block₁ d) hfr
    (xFactsAway_context₁ d htot (xLevelsOk_block (par_eq_none_of_mem_block₁ d) hfr))
    hrc hlevel hrc₁Γ hmaxpar hmove hlv' hagree hempty

end Below

/-! ## `Context-2`'s lemma

The thesis' lemma for the rule that learns no new rule: the step applies, the assignment survives
it, and the measure drops. The assignment is `exists_xSatBy_context`'s — what is assumed here is
what that lemma returns, in the style of the other per-rule lemmas, plus the step's own premises. -/

section Rule

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {μ : Subst S α α}

/-- **The thesis' `Context-2` lemma**, given the assignment the step moves to: the step applies, the
moved assignment satisfies the system it produces, and the measure drops on its first component —
the values having reduced, strictly at the constraint the step was guessed from. -/
theorem comp_context₂ {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀}
    (hR : (⟨τ₀, l, r⟩ : Rule S α) ∈ R) (d : Decomp l) (hproper : d.Proper)
    (ctx' : Term S (Hole S α) τ₀) (hpub' : PubTerm ctx')
    (hinst' : ctx'.subst (fun _ m => m) = r)
    (hvars' : ∀ q : Sigma (Hole S α), HoleIn q ctx' → q ∈ d.pars)
    (rcp : Subst S (Hole S α) α) {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (Ys : (q : Sigma (Hole S α)) → α q.1)
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hYfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = Term.var (Ys q))
    {xs : List (Sigma α)}
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hμ : FoOk μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hleg : ∀ q ∈ d.ls, XRecipeOpen Γ₁ (rcp q.1 q.2))
    (hcovls : ∀ q ∈ d.ls, Val.vars (tv q.1 q.2) ⊆ xCovered Γ₁)
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
      xVars (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs} ∪ ⋃ q' ∈ d.pars, ↑(q'.2).varFinset)
    (hYinj : ∀ q ∈ d.ys ++ d.zs, ∀ q' ∈ d.ys ++ d.zs,
      (⟨q.1, Ys q⟩ : Sigma α) = ⟨q'.1, Ys q'⟩ → q = q')
    (hxsnd : xs.Nodup) (hxsfresh : ∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ Γ₂))
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧ q ∉ xSolved (Γ₁ ++ Γ₂))
    (hqfo : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xSolved (Γ₁ ++ Γ₂))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hμvars : ∀ p ∈ xs, ∀ r' ∈ (μ p.1 p.2).varFinset,
      ∃ q ∈ d.ls, r' ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    -- the assignment the step moves to, which `exists_xSatBy_context` builds
    {rc₂ rc₃ : Subst S α α} {lv' : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (hrc₂ : RcOk rc₂ (Γ₁ ++ Γ₂))
    (hagree : ∀ p ∈ xVars (Γ₁ ++ Γ₂), rc₃ p.1 p.2 = rc₂ p.1 p.2)
    (hlv' : compFo μ lv' = lv')
    (hsatnew : XSatBy E R false rc₃ lv' (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂))
    (hysnorm : ∀ q ∈ d.ys, ∀ i : ι, Normal R ((q.2).subst fun ν z => lv' ν z i))
    (hmgu : ∀ i : ι, Mgu μ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α)))
    (hμfix : ∀ i : ι, (∃ ν : Subst S α α, ∀ q ∈ d.ls, (q.2).subst ν = tv q.1 q.2 i) →
      ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2)
    (hstrict : MultiLt R (tMulti R lv' (Γ₁ ++ Γ₂)) (tMulti R lv (Γ₁ ++ Γ₂))) :
    XMainStep R (Γ₁ ++ Γ₂)
        (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) ∧
      RcOk rc₃ (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) ∧
      XSatBy E R false rc₃ lv'
        (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) ∧
      MultiLt R
        (tMulti R lv' (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ))
        (tMulti R lv (Γ₁ ++ Γ₂)) := by
  refine ⟨XMainStep.context₂ hR d hproper ctx' hpub' hinst' hvars' rcp Ys hrules hYfresh hunif hμ
      hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars hmgu hμfix,
    fun p hp => ?_,
    XSatBy.substFo_records hlv' hμ xs hsatnew,
    tMulti_lt_context₂ d hlv' hysnorm hstrict⟩
  -- the step publishes nothing, so the parameters are the old ones and the extension misses them
  rw [xPars_insert_substFo (par_eq_none_of_mem_block₂ d)] at hp
  rw [hagree p (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xPars_subset_xBound _ hp)))]
  exact hrc₂ p hp

/-- **And the thesis' `Context-1` lemma**, the same with the rule the step derives: its right-hand
side is a subterm of one of the `lᵢ` — or closed and reduced — so the attacker cannot build the
reduct otherwise, and the step hands it the rule `M' ▷ r` that does. What is assumed of the
assignment is the **new** system satisfied before the unifier is applied — not the old one, because
the rule this step adds is what derives the reduct, so the designated constraint's condition can
only be read where that rule is (finding 59). -/
theorem comp_context₁ {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀}
    (hR : (⟨τ₀, l, r⟩ : Rule S α) ∈ R) (d : Decomp l) (hproper : d.Proper)
    (hrsub : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : (υ : S.Srt) × Term S α υ) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : (υ : S.Srt) × Term S α υ) ≠ ⟨q.1, q.2⟩) ∨
      (r.varFinset = ∅ ∧ Normal R r))
    (rcp rcp' : Subst S (Hole S α) α) (zc : Subst S α α)
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} (Ys : (q : Sigma (Hole S α)) → α q.1)
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hYfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = Term.var (Ys q))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hzpub : ∀ q ∈ d.zs, PubTerm (rcp' q.1 q.2) ∧ rcp' q.1 q.2 = cstTerm S α q.1)
    (hzc : ∀ q ∈ d.zs, (q.2).subst zc = rcp' q.1 q.2)
    (hzfix : ∀ q ∈ d.ls ++ d.ys, (q.2).subst zc = q.2)
    {xs : List (Sigma α)}
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hμ : FoOk μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hleg : ∀ q ∈ d.ls, XRecipeOpen Γ₁ (rcp q.1 q.2))
    (hcovls : ∀ q ∈ d.ls, Val.vars (tv q.1 q.2) ⊆ xCovered Γ₁)
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
      xVars (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs} ∪ ⋃ q' ∈ d.pars, ↑(q'.2).varFinset)
    (hYinj : ∀ q ∈ d.ys ++ d.zs, ∀ q' ∈ d.ys ++ d.zs,
      (⟨q.1, Ys q⟩ : Sigma α) = ⟨q'.1, Ys q'⟩ → q = q')
    (hxsnd : xs.Nodup) (hxsfresh : ∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ Γ₂))
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧ q ∉ xSolved (Γ₁ ++ Γ₂))
    (hqfo : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xSolved (Γ₁ ++ Γ₂))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hμvars : ∀ p ∈ xs, ∀ r' ∈ (μ p.1 p.2).varFinset,
      ∃ q ∈ d.ls, r' ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    {rc₂ rc₃ : Subst S α α} {lv' : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (hrc₂ : RcOk rc₂ (Γ₁ ++ Γ₂))
    (hagree : ∀ p ∈ xVars (Γ₁ ++ Γ₂), rc₃ p.1 p.2 = rc₂ p.1 p.2)
    (hlv' : compFo μ lv' = lv')
    (hsatnew : XSatBy E R false rc₃ lv' (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂))
    (hysnorm : ∀ q ∈ d.ys, ∀ i : ι, Normal R ((q.2).subst fun ν z => lv' ν z i))
    (hrnorm : ∀ i : ι, Normal R (r.subst fun ν z => lv' ν z i))
    (hmgu : ∀ i : ι, Mgu μ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α)))
    (hμfix : ∀ i : ι, (∃ ν : Subst S α α, ∀ q ∈ d.ls, (q.2).subst ν = tv q.1 q.2 i) →
      ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2)
    (hstrict : MultiLt R (tMulti R lv' (Γ₁ ++ Γ₂)) (tMulti R lv (Γ₁ ++ Γ₂))) :
    XMainStep R (Γ₁ ++ Γ₂)
        (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) ∧
      RcOk rc₃ (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) ∧
      XSatBy E R false rc₃ lv'
        (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) ∧
      MultiLt R
        (tMulti R lv'
          (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ))
        (tMulti R lv (Γ₁ ++ Γ₂)) := by
  refine ⟨XMainStep.context₁ hR d hproper hrsub rcp rcp' zc Ys hrules hYfresh hsame hzpub hzc
      hzfix hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars
      hmgu hμfix,
    fun p hp => ?_, XSatBy.substFo_records hlv' hμ xs hsatnew,
    tMulti_lt_context₁ d hlv' hysnorm hrnorm hstrict⟩
  rw [xPars_insert_substFo (par_eq_none_of_mem_block₁ d)] at hp
  rw [hagree p (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xPars_subset_xBound _ hp)))]
  exact hrc₂ p hp

end Rule

/-! ## `lem:comp_prio`'s third case, at a variable a constraint asks for

The case picks a *variable* `x₀` whose value still reduces, and the thesis reads off the constraint
`X₀ ▷? x₀` that asks for it: "il existe un contexte public `C₀`, des règles `M₁ ▷ t₁`, …, `Mₘ ▷ tₘ`
telles que `X₀λ = C₀[M₁,…,Mₘ]λ` et `x₀λ = C₀[t₁,…,tₘ]λ`" — which is
`Procedure/Witness.lean`'s `exists_pub_ctx_of_xDed` — and then, the `tᵢλ` being reduced by the
minimality `x₀` was chosen with, "une position `p` de profondeur maximale et interne à `C₀` telle
que `C₀[t₁,…,tₘ]|_p λ` est réductible", which is `exists_subctx_redex`. Lemma 4.6 cuts the rewrite
rule along that sub-context (`exists_decomp_of_rules_redex`), and what comes out is the premise data
of the two `Context` rules.

Minimality enters twice: at a *proper* subterm it is the clause the dispatch carries, and at the
sub-context's own value it is the clause that no non-variable term of the system computes `x₀λ` —
which is what rules out the context being a bare hole, where the rules' own values would be where
the reduction happens and `Narrowing`, not `Context`, would be the rule. -/

section Abstract

/-- **A public term stays public under a substitution that is public at its own variables.** The
global form (`Specification.PubTerm.subst`) asks publicness everywhere, which a context over the
system's recipes cannot give: off its own variables the assignment is arbitrary. -/
theorem pubTerm_subst_of_vars [Kinds S] [DecidableEq (Sigma α)] {σ : Subst S α α} :
    ∀ {τ : S.Srt} {t : Term S α τ}, PubTerm t →
      (∀ p ∈ t.varFinset, PubTerm (σ p.1 p.2)) → PubTerm (t.subst σ)
  | _, .var x, _, hσ => by
    refine hσ ⟨_, x⟩ ?_
    rw [Term.varFinset_var]
    exact Finset.mem_singleton_self _
  | _, .app f hf ts, ht, hσ => by
    rw [Term.subst_app]
    intro g hg
    cases hg with
    | head _ => exact ht _ (Occurs.head hf ts)
    | arg _ i hi =>
      refine pubTerm_subst_of_vars (fun g' hg' => ht g' (Occurs.arg ts i hg')) (fun p hp => ?_) _ hi
      refine hσ p ?_
      rw [Term.varFinset_app]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩

/-- A closed term has no variables: with infinitely many variables of each sort, a term fixed by
every substitution is fixed by one that moves any variable it has. -/
theorem varFinset_eq_empty_of_isGround [DecidableEq (Sigma α)] [∀ τ : S.Srt, Infinite (α τ)]
    {τ : S.Srt} {t : Term S α τ} (h : IsGround t) :
    t.varFinset = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
  obtain ⟨y, hy⟩ := exists_ne p.2
  have h1 : (oneSubst p.2 (Term.var y)) p.1 p.2 = Term.var p.2 :=
    Term.eq_var_of_subst_eq_self (h _) p hp
  rw [oneSubst_self] at h1
  exact hy (by simpa using h1)

/-- A replacement by a public target keeps a public term public. -/
theorem pubTerm_of_replaces [Kinds S] {E : Rules S α} {ρ : ElemRepl S α}
    (htarget : PubTerm ρ.target)
    {τ : S.Srt} {C D : Term S α τ} (h : Replaces E ρ C D) (hC : PubTerm C) : PubTerm D := by
  induction h with
  | var x => exact hC
  | @hit τ' t hτ hm =>
    subst hτ
    exact htarget
  | @miss τ' g hg ts us hm hall ih =>
    intro g' hg'
    cases hg' with
    | head _ => exact hC _ (Occurs.head hg ts)
    | arg _ i hi => exact ih i (fun g'' hg'' => hC g'' (Occurs.arg ts i hg'')) _ hi

variable [DecidableEq (Sigma α)]

/-- And its variables are the term's or the target's. -/
theorem varFinset_of_replaces {E : Rules S α} {ρ : ElemRepl S α} :
    ∀ {τ : S.Srt} {C D : Term S α τ}, Replaces E ρ C D →
      ∀ p ∈ D.varFinset, p ∈ C.varFinset ∨ p ∈ ρ.target.varFinset := by
  intro τ C D h
  induction h with
  | var x => exact fun p hp => Or.inl hp
  | @hit τ' t hτ hm =>
    subst hτ
    exact fun p hp => Or.inr hp
  | @miss τ' g hg ts us hm hall ih =>
    intro p hp
    rw [Term.varFinset_app] at hp
    obtain ⟨i, -, hpi⟩ := Finset.mem_biUnion.mp hp
    rcases ih i p hpi with hc | hc
    · refine Or.inl ?_
      rw [Term.varFinset_app]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hc⟩
    · exact Or.inr hc

/-- **Abstracting a sub-context at a fresh variable is undone by filling that variable.** The
`Context` rules' premise is a derivation with one sub-derivation left open, and the hole is opened
exactly this way: replace the sub-context by a fresh variable throughout (§2.5's replacement, read
syntactically), and filling the variable with the sub-context again gives the context back. -/
theorem subst_oneSubst_of_synReplaces {f : S.Op}
    {Cs : (i : Fin (S.arity f)) → Term S α (S.argSort f i)} {W : α (S.resSort f)} :
    ∀ {τ : S.Srt} {C D : Term S α τ},
      SynReplaces (ElemRepl.mk f Cs (Term.var W)) C D →
      (⟨S.resSort f, W⟩ : Sigma α) ∉ C.varFinset →
      D.subst (oneSubst W (Term.app f rfl Cs)) = C := by
  intro τ C D h
  induction h with
  | var x =>
    intro hW
    rw [Term.varFinset_var, Finset.mem_singleton] at hW
    exact oneSubst_of_ne W (Term.app f rfl Cs) x fun hc => hW hc.symm
  | @hit τ' t hτ hm =>
    intro _
    have ht : t = Term.app f hτ Cs := by
      obtain ⟨hτ'', ts, rfl, hconv⟩ := hm
      have hts : ts = Cs := funext fun i => conv_empty_iff.mp (hconv i)
      rw [hts]
    rw [ht]
    clear ht hm
    cases hτ
    simp
  | @miss τ' g hg ts us hm hall ih =>
    intro hW
    rw [Term.subst_app]
    refine congrArg _ (funext fun i => ih i fun hc => hW ?_)
    rw [Term.varFinset_app]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hc⟩

end Abstract

section Hole

variable [Kinds S] [DecidableEq (Sigma α)] {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The `Context` rules' premise, built from the constraint's derivation.** The hole is opened by
replacing the sub-context the step fires at by a fresh variable throughout — `W` on the recipe side,
`h` on the value side — and every clause the premise carries is then a computation on that
replacement, except the ranking, which is Lemma 4.20's second half at the rules the context stands
over (`covering_lt_of_uses`), and the derivation clause, which is the context read as a derivation
again (`xDed_subst_of_pub`). The last conclusion is that the hole **occurs** on the value side: the
replacement fired, the sub-context being a subterm of the context
(`Replaces.subset_varFinset_of_hasMatch`), and that is what the measure's strict drop is read at —
the constraint's value holds the redex where the step leaves the reduct. -/
theorem exists_ctxHole [Nonempty ι] {Γ : XSystem S α ι} {τ₀ : S.Srt} {X₀ x₀ : α τ₀} {f : S.Op}
    {Cs : (i : Fin (S.arity f)) → Term S α (S.argSort f i)} {C : Term S α τ₀}
    {rcp : Subst S α α} {vv : ∀ υ : S.Srt, α υ → Val S α ι υ}
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (hres : XPreResolved Γ) (hrc : RcOk rc Γ)
    (hlevel : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (hC : PubTerm C) (hCrec : (C.subst rcp).subst rc = rc τ₀ X₀)
    (hCval : Val.isubst lv (dsubst vv C) = lv τ₀ x₀)
    (hrules : ∀ p ∈ C.varFinset, XRule Γ (rcp p.1 p.2) (vv p.1 p.2))
    (hmemC : (⟨S.resSort f, Term.app f rfl Cs⟩ : (ν : S.Srt) × Term S α ν) ∈ C.subterms)
    {W h : α (S.resSort f)} (hW : (⟨S.resSort f, W⟩ : Sigma α) ∉ xVars Γ)
    (hWC : (⟨S.resSort f, W⟩ : Sigma α) ∉ C.varFinset)
    (hh : (⟨S.resSort f, h⟩ : Sigma α) ∉ xVars Γ) :
    ∃ c : CtxHole Γ rc lv X₀ x₀ W h,
      c.sub = (Term.app f rfl Cs).subst rcp ∧
        c.subVal = Val.isubst lv (dsubst vv (Term.app f rfl Cs)) ∧
        (⟨S.resSort f, h⟩ : Sigma α) ∈ Val.vars c.ctxV := by
  classical
  -- the abstraction of the sub-context at `W`, and its inverse
  obtain ⟨D, hD⟩ := Replaces.total (E := (∅ : Rules S α)) (ElemRepl.mk f Cs (Term.var W)) C
  have hDC : D.subst (oneSubst W (Term.app f rfl Cs)) = C :=
    subst_oneSubst_of_synReplaces hD hWC
  have hDpub : PubTerm D := pubTerm_of_replaces (pubTerm_var W) hD hC
  have hDvars : ∀ p ∈ D.varFinset, p ∈ C.varFinset ∨ p = (⟨S.resSort f, W⟩ : Sigma α) := by
    intro p hp
    rcases varFinset_of_replaces hD p hp with hc | hc
    · exact Or.inl hc
    · rw [Term.varFinset_var, Finset.mem_singleton] at hc
      exact Or.inr hc
  -- the rules' recipes and values live on the system's own variables
  have hrecvars : ∀ p ∈ C.varFinset, ∀ q ∈ (rcp p.1 p.2).varFinset, q ∈ xVars Γ := by
    intro p hp q hq
    rcases (hwf.xRecipeOpen_of_xRule (hrules p hp)).2 (Finset.mem_coe.mpr hq) with hc | hc
    · exact mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xPars_subset_xBound _ hc))
    · exact mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ hc))
  have hvalvars : ∀ p ∈ C.varFinset, ∀ q ∈ Val.vars (vv p.1 p.2), q ∈ xVars Γ := by
    intro p hp q hq
    exact mem_xVars_of_mem_xValVars (Set.mem_biUnion (hrules p hp) hq)
  -- the recipe side, with the hole filled again
  have hkeyR : (D.subst (updT rcp W (Term.var W))).subst
      (oneSubst W ((Term.app f rfl Cs).subst rcp)) = C.subst rcp := by
    rw [Term.subst_subst, ← hDC, Term.subst_subst]
    refine Term.subst_congr fun p hp => ?_
    by_cases hpW : p = (⟨S.resSort f, W⟩ : Sigma α)
    · subst hpW
      rw [updT_self, oneSubst_self, Term.subst_var, oneSubst_self]
    · rw [updT_of_ne _ _ _ _ hpW, oneSubst_of_ne _ _ _ hpW, Term.subst_var]
      refine Term.subst_eq_self_of_eq_var fun q hq => ?_
      refine oneSubst_of_ne _ _ _ fun hc => ?_
      exact hW (hc ▸ hrecvars p ((hDvars p hp).resolve_right hpW) q hq)
  -- and the value side
  have hkeyV : ∀ i : ι,
      (dsubst (updSubst vv W (fun _ => Term.var h)) D i).subst
          (fun ν z => updSubst lv h (Val.isubst lv (dsubst vv (Term.app f rfl Cs))) ν z i)
        = (dsubst vv C i).subst fun ν z => lv ν z i := by
    intro i
    rw [dsubst, dsubst, Term.subst_subst, ← hDC, Term.subst_subst, Term.subst_subst]
    refine Term.subst_congr fun p hp => ?_
    by_cases hpW : p = (⟨S.resSort f, W⟩ : Sigma α)
    · subst hpW
      rw [updSubst_self, oneSubst_self]
      change (Term.var h).subst _ = _
      rw [Term.subst_var, updSubst_self, Val.isubst, dsubst, Term.subst_subst]
    · rw [updSubst_of_ne _ _ _ _ hpW, oneSubst_of_ne _ _ _ hpW, Term.subst_var]
      refine Term.subst_congr fun q hq => ?_
      refine congrFun (updSubst_of_ne lv h
        (Val.isubst lv (dsubst vv (Term.app f rfl Cs))) q.2 fun hc => ?_) i
      refine hh (hc ▸ hvalvars p ((hDvars p hp).resolve_right hpW) q ?_)
      exact Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hq⟩
  refine ⟨{ ctxR := D.subst (updT rcp W (Term.var W))
            ctxV := dsubst (updSubst vv W (fun _ => Term.var h)) D
            sub := (Term.app f rfl Cs).subst rcp
            subVal := Val.isubst lv (dsubst vv (Term.app f rfl Cs))
            readR := by rw [hkeyR, hCrec]
            legR := ?_
            shapeR := ?_
            readV := ?_
            varsV := ?_
            rankV := ?_
            fill := ?_ }, rfl, rfl, ?_⟩
  · -- the recipe side is legal, the hole included
    refine ⟨pubTerm_subst_of_vars hDpub fun p hp => ?_, fun q hq => ?_⟩
    · by_cases hpW : p = (⟨S.resSort f, W⟩ : Sigma α)
      · subst hpW
        rw [updT_self]
        exact pubTerm_var W
      · rw [updT_of_ne _ _ _ _ hpW]
        exact (hwf.xRecipeOpen_of_xRule (hrules p ((hDvars p hp).resolve_right hpW))).1
    · rw [Finset.mem_coe, Term.varFinset_subst] at hq
      obtain ⟨p, hp, hqp⟩ := Finset.mem_biUnion.mp hq
      by_cases hpW : p = (⟨S.resSort f, W⟩ : Sigma α)
      · subst hpW
        rw [updT_self, Term.varFinset_var, Finset.mem_singleton] at hqp
        exact Set.mem_insert_iff.mpr (Or.inl hqp)
      · rw [updT_of_ne _ _ _ _ hpW] at hqp
        refine Set.mem_insert_iff.mpr (Or.inr ?_)
        exact (hwf.xRecipeOpen_of_xRule
          (hrules p ((hDvars p hp).resolve_right hpW))).2 (Finset.mem_coe.mpr hqp)
  · -- a variable right-hand side is a parameter, the rule's recipe being one
    intro y hy
    rw [hkeyR] at hy
    obtain ⟨z, hCz, hrz⟩ := eq_var_of_subst_eq_var hy
    have hzC : (⟨τ₀, z⟩ : Sigma α) ∈ C.varFinset := by
      rw [hCz, Term.varFinset_var]
      exact Finset.mem_singleton_self _
    exact (xRuleOk_of_xRule hstrat (hrules ⟨τ₀, z⟩ hzC)).1 y hrz
  · -- the value side reads as the constraint's value
    funext i
    rw [Val.isubst, hkeyV i, isubst_var]
    exact congrFun hCval i
  · -- its variables are the rules' values' and the hole's
    intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    rw [Finset.mem_coe, dsubst, Term.varFinset_subst] at hi
    obtain ⟨p, hp, hzp⟩ := Finset.mem_biUnion.mp hi
    by_cases hpW : p = (⟨S.resSort f, W⟩ : Sigma α)
    · subst hpW
      rw [updSubst_self] at hzp
      show z ∈ xVars Γ ∨ z = (⟨S.resSort f, h⟩ : Sigma α)
      rw [Term.varFinset_var, Finset.mem_singleton] at hzp
      exact Or.inr hzp
    · rw [updSubst_of_ne _ _ _ _ hpW] at hzp
      exact Or.inl (hvalvars p ((hDvars p hp).resolve_right hpW) z
        (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hzp⟩))
  · -- the ranking, at the rules the context stands over
    intro z hz Y hitY
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    rw [Finset.mem_coe, dsubst, Term.varFinset_subst] at hi
    obtain ⟨p, hp, hzp⟩ := Finset.mem_biUnion.mp hi
    by_cases hpW : p = (⟨S.resSort f, W⟩ : Sigma α)
    · -- the hole's own variable: no constraint of the system asks for it
      subst hpW
      rw [updSubst_self, Term.varFinset_var, Finset.mem_singleton] at hzp
      subst hzp
      exact absurd (mem_xVars_of_mem_xValVars (Set.mem_biUnion hitY
        (Set.mem_iUnion.mpr ⟨i, by
          rw [Finset.mem_coe, Term.varFinset_var]
          exact Finset.mem_singleton_self _⟩))) hh
    · rw [updSubst_of_ne _ _ _ _ hpW] at hzp
      have hpC := (hDvars p hp).resolve_right hpW
      have hused : ∀ x ∈ Val.vars (vv p.1 p.2), ∃ q : XFact S α ι,
          q ∈ xFacts Term.idSubst (dsubstVars S α ι) Γ ∧ x ∈ Val.vars q.2.2 ∧
            (⟨q.1, (q.2.1).subst rc⟩ : (υ : S.Srt) × Term S α υ) ∈ (rc τ₀ X₀).subterms := by
        intro x hx
        refine ⟨⟨p.1, rcp p.1 p.2, vv p.1 p.2⟩, ?_, hx, ?_⟩
        · exact List.mem_map.mpr ⟨_, hrules p hpC, by
            simp [XItem.fact, Val.isubst_dsubstVars]⟩
        · rw [← hCrec]
          exact Term.mem_subterms_subst rc (mem_subterms_of_mem_varFinset hpC)
      obtain ⟨q, hcovq, hlt⟩ :=
        covering_lt_of_uses (P := rc τ₀ X₀) (w := vv p.1 p.2) hwf hrc hlevel
          (fun ν M t hrule => (xRuleOk_of_xRule hstrat hrule).on) hused z
        (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hzp⟩)
        (mem_xCovered_of_ded_var hitY (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hzp⟩))
      obtain rfl : q = (⟨z.1, Y⟩ : Sigma α) := eq_of_xCovers_of_preResolved hres hitY hcovq
      rcases hlt with hlt | ⟨hle, hps⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨hle, Term.size_lt_of_isProperSubterm hps⟩
  · -- and filling the hole on both sides gives a derivation again
    intro F rc' lv' Q u hrc' hFsub hQ
    have hQR : (D.subst (updT rcp W (Term.var W))).subst (oneSubst W Q)
        = D.subst (updT rcp W Q) := by
      rw [Term.subst_subst]
      refine Term.subst_congr fun p hp => ?_
      by_cases hpW : p = (⟨S.resSort f, W⟩ : Sigma α)
      · subst hpW
        rw [updT_self, updT_self, Term.subst_var, oneSubst_self]
      · rw [updT_of_ne _ _ _ _ hpW, updT_of_ne _ _ _ _ hpW]
        refine Term.subst_eq_self_of_eq_var fun q hq => ?_
        refine oneSubst_of_ne _ _ _ fun hc => ?_
        exact hW (hc ▸ hrecvars p ((hDvars p hp).resolve_right hpW) q hq)
    rw [hQR]
    refine xDed_subst_of_pub (F := F) (rc' := rc') (lv' := updSubst lv' h u)
      (ρ := updT rcp W Q) (vs := updSubst vv W fun _ => Term.var h) hDpub fun p hp => ?_
    by_cases hpW : p = (⟨S.resSort f, W⟩ : Sigma α)
    · subst hpW
      rw [updT_self, updSubst_self, isubst_var, updSubst_self]
      exact hQ
    · rw [updT_of_ne _ _ _ _ hpW, updSubst_of_ne _ _ _ _ hpW]
      have hpC := (hDvars p hp).resolve_right hpW
      have hval : Val.isubst (updSubst lv' h u) (vv p.1 p.2) = Val.isubst lv' (vv p.1 p.2) := by
        funext i
        refine Term.subst_congr fun q hq => ?_
        refine congrFun (updSubst_of_ne _ _ _ _ fun hc => ?_) i
        exact hh (hc ▸ hvalvars p hpC q (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hq⟩))
      rw [hval]
      exact XDed.fact (hFsub (mem_xFacts_of_xRule (hrules p hpC)))
  · -- the hole occurs on the value side: the replacement fired at the sub-context
    have hWD : (⟨S.resSort f, W⟩ : Sigma α) ∈ D.varFinset :=
      Replaces.subset_varFinset_of_hasMatch hD (hasMatch_of_mem_subterms hmemC matches_self)
        (by rw [Term.varFinset_var]; exact Finset.mem_singleton_self _)
    change (⟨S.resSort f, h⟩ : Sigma α)
      ∈ Val.vars (dsubst (updSubst vv W (fun _ => Term.var h)) D)
    refine Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, ?_⟩
    have h1 : dsubst (updSubst vv W (fun _ => Term.var h)) D (Classical.arbitrary ι)
        = D.subst fun υ x =>
            updSubst vv W (fun _ => Term.var h) υ x (Classical.arbitrary ι) := rfl
    rw [Finset.mem_coe, h1, Term.varFinset_subst, Finset.mem_biUnion]
    refine ⟨(⟨S.resSort f, W⟩ : Sigma α), hWD, ?_⟩
    simp only [updSubst_self, Term.varFinset_var]
    exact Finset.mem_singleton_self _

end Hole

section Assign

/-- **The recipes a `Context` step gives its fresh second-order variables**: at each hole, the
public context the hole's matched value is computed by, read over the rules' own recipes and then
through the assignment. The fresh variables not being parameters, the extension keeps the assignment
well formed, and away from them it changes nothing — which is what makes it invisible to the old
system (`XSatBy.congr_rc`). -/
theorem exists_rc_fam {Γ : XSystem S α ι} {rc : Subst S α α} (hrc : RcOk rc Γ) {n : Type}
    (srt : n → S.Srt) (ys : (k : n) → α (srt k)) (Qs : (k : n) → Term S α (srt k))
    (hinj : ∀ k k' : n, (⟨srt k, ys k⟩ : Sigma α) = ⟨srt k', ys k'⟩ → k = k')
    (hpar : ∀ k : n, (⟨srt k, ys k⟩ : Sigma α) ∉ xPars Γ) :
    ∃ rc' : Subst S α α, RcOk rc' Γ ∧
      (∀ p : Sigma α, (∀ k : n, (⟨srt k, ys k⟩ : Sigma α) ≠ p) → rc' p.1 p.2 = rc p.1 p.2) ∧
      ∀ k : n, rc' (srt k) (ys k) = Qs k :=
  ⟨updFam rc srt ys Qs,
    fun p hp => by
      rw [updFam_of_not_mem fun k hc => hpar k (hc ▸ hp)]
      exact hrc p hp,
    fun p hp => updFam_of_not_mem hp, updFam_of_mem hinj⟩

variable [DecidableEq (Sigma α)]

/-- **The assignment a `Context` step extends at the rewrite rule's own variables**: the matcher,
read as a constant family. The rule's variables being fresh for the system — §4.1's renaming
convention — the extension is invisible to it, which is what `XSatBy.congr_lv` asks; and on the
rule's own terms it computes the matched value, which is what both of the block's own conditions are
read at. -/
theorem exists_lv_match {Γ : XSystem S α ι} (lv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (σ : Subst S α α) (V : Finset (Sigma α)) (hV : ∀ p ∈ V, p ∉ xVars Γ) :
    ∃ lv₁ : ∀ τ : S.Srt, α τ → Val S α ι τ,
      (∀ p ∈ xVars Γ, lv₁ p.1 p.2 = lv p.1 p.2) ∧
      (∀ p ∈ V, lv₁ p.1 p.2 = fun _ => σ p.1 p.2) ∧
      ∀ {τ : S.Srt} (m : Term S α τ), ↑m.varFinset ⊆ (V : Set (Sigma α)) →
        Val.isubst lv₁ (fun _ => m : Val S α ι τ) = fun _ => m.subst σ := by
  classical
  have key : ∀ (τ : S.Srt) (z : α τ),
      (fun τ z => if (⟨τ, z⟩ : Sigma α) ∈ V then (fun _ => σ τ z) else lv τ z : ∀ τ : S.Srt,
          α τ → Val S α ι τ) τ z
        = if (⟨τ, z⟩ : Sigma α) ∈ V then (fun _ => σ τ z) else lv τ z := fun _ _ => rfl
  refine ⟨fun τ z => if (⟨τ, z⟩ : Sigma α) ∈ V then (fun _ => σ τ z) else lv τ z,
    fun p hp => ?_, fun p hp => ?_, fun m hm => ?_⟩
  · rw [key]
    split_ifs with h
    · exact absurd hp (hV p h)
    · rfl
  · rw [key]
    split_ifs with h
    · rfl
    · exact absurd hp h
  · funext i
    rw [Val.isubst]
    refine Term.subst_congr fun p hp => ?_
    split_ifs with h
    · rfl
    · exact absurd (hm hp) h

end Assign

section Reduced

variable [DecidableEq (Sigma α)] {R : Rules S α}

/-- **A reduced value is its own reduct**: a reduction of the assignment leaves it where it stands.
This is what makes the reduction a `Context` step spends invisible at the matched subterms, which
the depth-maximal position was chosen to have reduced. -/
theorem isubst_eq_of_normal {lv lv' : ∀ τ : S.Srt, α τ → Val S α ι τ} {τ : S.Srt}
    {t : Val S α ι τ}
    (hred : ∀ p ∈ Val.vars t, ∀ i : ι,
      Relation.ReflTransGen (Step R) (lv p.1 p.2 i) (lv' p.1 p.2 i))
    (hnorm : ∀ i : ι, Normal R (Val.isubst lv t i)) : Val.isubst lv' t = Val.isubst lv t := by
  funext i
  refine ((hnorm i).eq_of_reflTransGen ?_).symm
  exact Step.reflTransGen_subst_of_varFinset (t i) fun p hp =>
    hred p (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hp⟩) i

end Reduced

section Matched

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α}

/-- **A fresh constraint of a `Context` block holds at the assignment the step moves to.** Its
recipe is the public context the hole's matched value is computed by, read over the rules the
designated constraint's derivation used; the value that context computes is what the hole was
matched to, and nothing of the assignment enters but that it keeps the parameters. The step's own
reduction leaves that value alone (`isubst_eq_of_normal`), the matched subterms being reduced. -/
theorem xItemOk_ded_hole {Γf Γ₁ : XSystem S α ι} {rc' : Subst S α α}
    {lv' : ∀ τ : S.Srt, α τ → Val S α ι τ} {ρ : Subst S α α}
    {vs : ∀ τ : S.Srt, α τ → Val S α ι τ} {υ : S.Srt} {Y y : α υ} {c : Term S α υ}
    (hc : PubTerm c) (hrules : ∀ p ∈ c.varFinset, XRule Γf (ρ p.1 p.2) (vs p.1 p.2))
    (hrc' : RcOk rc' Γf) (hrcY : rc' υ Y = (c.subst ρ).subst rc')
    (hleg : XRecipe Γ₁ (rc' υ Y)) (hval : Val.isubst lv' (dsubst vs c) = lv' υ y) :
    XItemOk E R false rc' lv' Γf Γ₁ (XItem.ded Y (fun _ => Term.var y) : XItem S α ι) := by
  refine ⟨hleg, ?_⟩
  rw [isubst_var, ← hval, hrcY]
  exact xDed_pub_ctx_of_xRules hc hrules rc' lv' hrc'

/-- **And so does a normalisation condition of the block.** The matched subterm is reduced where the
step reads it, and the reduction the step spends leaves it there. -/
theorem xItemOk_norm_hole {Γf Γ₁ : XSystem S α ι} {rc' : Subst S α α}
    {lv lv' : ∀ τ : S.Srt, α τ → Val S α ι τ} {υ : S.Srt} {m : Term S α υ}
    (hred : ∀ p ∈ Val.vars (fun _ => m : Val S α ι υ), ∀ i : ι,
      Relation.ReflTransGen (Step R) (lv p.1 p.2 i) (lv' p.1 p.2 i))
    (hnorm : ∀ i : ι, Normal R (Val.isubst lv (fun _ => m : Val S α ι υ) i)) :
    XItemOk E R false rc' lv' Γf Γ₁ (XItem.norm (fun _ => m) : XItem S α ι) := by
  change ∀ i : ι, Normal R (Val.isubst lv' (fun _ => m : Val S α ι υ) i)
  rw [isubst_eq_of_normal hred hnorm]
  exact hnorm

/-- **And so is the rule a `Context-1` step learns.** Its right-hand side is either a proper subterm
of one of the matched subterms — which are reduced — or closed and reduced already: that is the
dichotomy `decomp_rule_cases` carries, and it is where the subterm property is spent. -/
theorem normal_subst_of_rsub {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l) {σ : Subst S α α}
    (hnorm : ∀ q ∈ d.pars, Normal R ((q.2).subst σ))
    (hrsub : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : (υ : S.Srt) × Term S α υ) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : (υ : S.Srt) × Term S α υ) ≠ ⟨q.1, q.2⟩) ∨
      (r.varFinset = ∅ ∧ Normal R r)) :
    Normal R (r.subst σ) := by
  rcases hrsub with ⟨q, hq, hsub, -⟩ | ⟨hnil, hr⟩
  · refine normal_of_mem_subterms
      (hnorm q (by rw [Decomp.pars]; exact List.mem_append_left _ (List.mem_append_left _ hq)))
      (q := ⟨τ₀, r.subst σ⟩) ?_
    exact Term.mem_subterms_subst σ hsub
  · have h1 : r.subst σ = r := by
      rw [show r.subst σ = r.subst Term.idSubst from Term.subst_congr fun p hp => by
        rw [hnil] at hp
        exact absurd hp (by simp), Term.subst_id]
    rw [h1]
    exact hr

/-- **The public part Lemma 4.6 leaves at a hole is a *proper* sub-context of the redex's.** It is a
sub-context, and it cannot be the whole one: its instance is what the hole was matched to, which is
strictly smaller than the redex. This is what makes the recipe a step gives the hole's fresh
second-order variable strictly smaller than the recipe it replaces. -/
theorem isProperSubterm_of_hole_ctx {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    (hproper : d.Proper) {σ ν : Subst S α α} {f : S.Op} {hf : S.resSort f = τ₀}
    {Cs : (i : Fin (S.arity f)) → Term S α (S.argSort f i)}
    (hmatch : l.subst σ = (Term.app f hf Cs).subst ν)
    {q : Sigma (Hole S α)} (hq : q ∈ d.pars) {c : Term S α q.1}
    (hsub : (⟨q.1, c⟩ : (υ : S.Srt) × Term S α υ) ∈ (Term.app f hf Cs).subterms)
    (hc : c.subst ν = (q.2).subst σ) : IsProperSubterm c (Term.app f hf Cs) := by
  rcases eq_or_isProperSubterm_of_mem_subterms hsub with heq | hps
  · exfalso
    have h1 := congrArg (fun p : (υ : S.Srt) × Term S α υ => (p.2.subst ν).size) heq
    simp only at h1
    rw [hc, ← hmatch] at h1
    exact absurd h1 (Nat.ne_of_lt (d.size_subst_lt_of_mem_pars hproper hq))
  · exact hps

/-- **What a proper decomposition's holes are matched to is reduced.** The context being proper,
every hole sits strictly below its root, so what the hole becomes is a *proper* subterm of the
redex — hence a subterm of one of its arguments, which the depth-maximal position was chosen to have
reduced (`exists_subctx_redex`'s last clause). This is the thesis' "`l₁, …, lₙ` réduits", the
normalisation conditions a `Context` block carries; and it is also what makes the reduction the step
spends invisible at the holes, a reduced term being its own reduct. -/
theorem Decomp.normal_subst_of_mem_pars {R : Rules S α} {τ₀ : S.Srt}
    {l : Term S α τ₀} (d : Decomp l) (hproper : d.Proper) {σ : Subst S α α} {f : S.Op}
    {hf : S.resSort f = τ₀} {Cs : (i : Fin (S.arity f)) → Term S α (S.argSort f i)}
    {ν : Subst S α α} (hmatch : l.subst σ = (Term.app f hf Cs).subst ν)
    (hargs : ∀ i, Normal R ((Cs i).subst ν)) {q : Sigma (Hole S α)} (hq : q ∈ d.pars) :
    Normal R ((q.2).subst σ) := by
  have hhole : HoleIn q d.ctx := d.holeIn_of_mem_pars hq
  have hinst : d.ctx.subst (fun υ (m : Hole S α υ) => m.subst σ) = l.subst σ := by
    have h1 : (d.ctx.subst (fun _ m => m)).subst σ = l.subst σ := by rw [d.inst]
    rwa [Term.subst_subst] at h1
  have hsub : (⟨q.1, (q.2).subst σ⟩ : (υ : S.Srt) × Term S α υ) ∈ (l.subst σ).subterms := by
    rw [← hinst]
    exact mem_subterms_subst_of_holeIn (σ := fun υ (m : Hole S α υ) => m.subst σ) hhole
  have hlt : ((q.2).subst σ).size < (l.subst σ).size := d.size_subst_lt_of_mem_pars hproper hq
  rw [hmatch, Term.subst_app, Term.subterms_app] at hsub
  rw [hmatch, Term.subst_app] at hlt
  rcases hsub with heq | hin
  · have h1 := congrArg (fun p : (υ : S.Srt) × Term S α υ => p.2.size) heq
    simp only at h1
    omega
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hin
    exact normal_of_mem_subterms (hargs i) hi

end Matched

/-! ### The unifier the step takes

The two rules unify the matched subterms with the matched rules' values — one first-order equation
per hole holding an `lᵢ`, which is what §2.2's algorithm runs on — and the premises they read off it
are its absorption of the moved assignment, its support, and the two conditions on its images that
the records `xSysWF_context` inserts ask for. The second of those needs nothing of the unifier: its
images' variables are the problem's own, and the problem is over the matched subterms' and the
matched rules' values' variables, which the step's freshness premises keep out of what the system
introduces. -/

section Unifier

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **The oriented unifier of a `Context` step's problem fixes the system, as soon as the problem
has a *common* matcher.** This is what makes the premise the two rules record — *if the problem has
a common matcher, the unifier applied fixes every variable the system has* — one the construction
can meet: it takes the oriented unifier (finding 130).

The argument is not the obvious one. The common matcher, restricted to the rule's own variables, is
**itself** a most general unifier (`mgu_of_matcher`): it unifies because the rule's variables are
fresh for the `tᵢ`, and it is most general because any unifier `τ` has `lᵢντ = lᵢτ`, so `ντ` and `τ`
agree wherever `lᵢ` can see. And it fixes the system. So `Mgu.fix_of_imgIn_of_fix` applies — an mgu
whose images stay inside a set another mgu fixes fixes it too — which gives the variables of the
`tᵢ`; the rest are outside the problem altogether, the support lying in its variables and the
rule's own being fresh. -/
theorem fix_xVars_of_oriented_of_matcher {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l : Term S α τ₀}
    (d : Decomp l) {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} (i₀ : ι) {σ : Subst S α α}
    {V : Set (Sigma α)}
    (hσ : Mgu σ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i₀, q.2⟩ : Rule S α)))
    (hsuppσ : σ.SuppIn (eqnVars (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i₀, q.2⟩ : Rule S α))))
    (himg : ∀ p : Sigma α, σ p.1 p.2 ≠ Term.var p.2 → ∀ q ∈ (σ p.1 p.2).varFinset, q ∈ V)
    (hVvals : ∀ q ∈ d.ls, ∀ z ∈ (tv q.1 q.2 i₀).varFinset, z ∈ V)
    (hVsys : ∀ z ∈ V, z ∈ xVars (Γ₁ ++ Γ₂))
    (hlsfresh : ∀ q ∈ d.ls, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hcm : ∃ ν : Subst S α α, ∀ q ∈ d.ls, (q.2).subst ν = tv q.1 q.2 i₀)
    {p : Sigma α} (hp : p ∈ xVars (Γ₁ ++ Γ₂)) : σ p.1 p.2 = Term.var p.2 := by
  classical
  obtain ⟨ν, hν⟩ := hcm
  have hmem : ∀ e ∈ d.ls.map fun q => (⟨q.1, tv q.1 q.2 i₀, q.2⟩ : Rule S α),
      ∃ q ∈ d.ls, (⟨q.1, tv q.1 q.2 i₀, q.2⟩ : Rule S α) = e :=
    fun e he => List.mem_map.mp he
  -- the rule's own variables are not the system's
  have hout : ∀ z ∈ xVars (Γ₁ ++ Γ₂), z ∉ d.lsVars := by
    intro z hz hc
    obtain ⟨q, hq, hzq⟩ := Set.mem_iUnion₂.mp hc
    exact hlsfresh q hq z (Finset.mem_coe.mp hzq) hz
  have houtV : ∀ z ∈ V, z ∉ d.lsVars := fun z hz => hout z (hVsys z hz)
  -- the matcher, restricted to the rule's own variables
  obtain ⟨ν', hν'pos, hν'fix⟩ : ∃ ν' : Subst S α α,
      (∀ z : Sigma α, z ∈ d.lsVars → ν' z.1 z.2 = ν z.1 z.2) ∧
      ∀ z : Sigma α, z ∉ d.lsVars → ν' z.1 z.2 = Term.var z.2 := by
    refine ⟨fun υ y => if (⟨υ, y⟩ : Sigma α) ∈ d.lsVars then ν υ y else Term.var y,
      fun z hz => ?_, fun z hz => ?_⟩
    · dsimp only
      split_ifs with h
      · rfl
      · exact absurd hz h
    · dsimp only
      split_ifs with h
      · exact absurd h hz
      · rfl
  have hν'ls : ∀ q ∈ d.ls, (q.2).subst ν' = tv q.1 q.2 i₀ := by
    intro q hq
    rw [show (q.2).subst ν' = (q.2).subst ν from Term.subst_congr fun z hz =>
      hν'pos z (Set.mem_iUnion₂.mpr ⟨q, hq, Finset.mem_coe.mpr hz⟩)]
    exact hν q hq
  -- and it is a most general unifier of the step's problem
  have hν'mgu : Mgu ν' (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i₀, q.2⟩ : Rule S α)) := by
    refine mgu_of_matcher (fun e he => ?_) (fun z hz => hν'fix z fun hc => ?_)
      (fun e he z hz => ?_)
    · obtain ⟨q, hq, rfl⟩ := hmem e he
      exact hν'ls q hq
    · obtain ⟨q, hq, hzq⟩ := Set.mem_iUnion₂.mp hc
      exact hz _ (List.mem_map.mpr ⟨q, hq, rfl⟩) (Finset.mem_coe.mp hzq)
    · obtain ⟨q, hq, rfl⟩ := hmem e he
      exact hν'fix z (houtV z (hVvals q hq z hz))
  -- so the oriented unifier fixes the variables of the `tᵢ`
  have hfixσ : ∀ z ∈ V, σ z.1 z.2 = Term.var z.2 := fun z hz =>
    hσ.fix_of_imgIn_of_fix hν'mgu himg (fun w hw => hν'fix w (houtV w hw)) hz
  -- and the rest of the problem's variables are the rule's, which the system does not have
  by_contra hc
  obtain ⟨e, he, hpe⟩ := mem_eqnVars_iff.mp (by
    by_contra hnm
    exact hc (hsuppσ p hnm))
  obtain ⟨q, hq, rfl⟩ := hmem e he
  rcases Finset.mem_union.mp hpe with h | h
  · exact hc (hfixσ p (hVvals q hq p h))
  · exact hout p hp (Set.mem_iUnion₂.mpr ⟨q, hq, Finset.mem_coe.mpr h⟩)

variable [Subsingleton ι] [Nonempty ι]

/-- **The premises a `Context` step reads off its unifier**, for whichever most general unifier of
its problem the layer hands over — all of them come from most generality and from the support and
the images staying inside the problem's variables (`unifier_data_of_mgu`), so the *choice* of
unifier is left to the step, which is what finding 130 asks of it. -/
theorem unifier_data_context {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l : Term S α τ₀}
    (d : Decomp l) {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} (i₀ : ι) (μ : Subst S α α)
    (hm : Mgu μ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i₀, q.2⟩ : Rule S α)))
    (hsuppμ : μ.SuppIn (eqnVars (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i₀, q.2⟩ : Rule S α))))
    (himgμ : μ.ImgIn (eqnVars (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i₀, q.2⟩ : Rule S α))))
    (hintro : ∀ q ∈ d.ls, ∀ p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)),
      p ∉ xIntro (Γ₁ ++ Γ₂)) :
    ∃ xs : List (Sigma α),
      (∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2) = Val.isubst (diag μ) (fun _ => q.2)) ∧
      (∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2) ∧
      (∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset) ∧ xs.Nodup ∧
      (∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ Γ₂)) ∧
      (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧ q ∉ xSolved (Γ₁ ++ Γ₂)) ∧
      (∀ p ∈ xs, ∀ r' ∈ (μ p.1 p.2).varFinset,
        ∃ q ∈ d.ls, r' ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset) ∧
      (∀ lv₂ : ∀ τ : S.Srt, α τ → Val S α ι τ,
        (∀ q ∈ d.ls, Val.isubst lv₂ (tv q.1 q.2) = Val.isubst lv₂ (fun _ => q.2)) →
          compFo μ lv₂ = lv₂) ∧
      ∀ i : ι, Mgu μ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α)) := by
  classical
  -- one equation per hole holding an `lᵢ`
  set es : List ((τ : S.Srt) × Val S α ι τ × Val S α ι τ) :=
    d.ls.map (fun q => ⟨q.1, tv q.1 q.2, fun _ => q.2⟩) with hes
  have hmemes : ∀ e ∈ es, ∃ q ∈ d.ls,
      (⟨q.1, tv q.1 q.2, fun _ => q.2⟩ : (τ : S.Srt) × Val S α ι τ × Val S α ι τ) = e := by
    intro e he
    rw [hes] at he
    exact List.mem_map.mp he
  have hesmem : ∀ q ∈ d.ls,
      (⟨q.1, tv q.1 q.2, fun _ => q.2⟩ : (τ : S.Srt) × Val S α ι τ × Val S α ι τ) ∈ es :=
    fun q hq => by rw [hes]; exact List.mem_map.mpr ⟨q, hq, rfl⟩
  -- the variables of one equation are the matched rule's value's and the subterm's
  have hvarse : ∀ q : Sigma (Hole S α),
      Val.vars (tv q.1 q.2) ∪ Val.vars (fun _ => q.2 : Val S α ι q.1)
        = Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)) := by
    intro q
    rw [vars_eq_varFinset (fun _ => q.2 : Val S α ι q.1) (Classical.arbitrary ι)]
  have heqs : es.map (fun e => (⟨e.1, e.2.1 i₀, e.2.2 i₀⟩ : Rule S α))
      = d.ls.map fun q => (⟨q.1, tv q.1 q.2 i₀, q.2⟩ : Rule S α) := by
    rw [hes, List.map_map]
    rfl
  obtain ⟨xs, hunif, hsupp, hxs, hxsnd, himg, hμvars, habs⟩ :=
    unifier_data_of_mgu es i₀ μ (by rw [heqs]; exact hm) (by rw [heqs]; exact hsuppμ)
      (by rw [heqs]; exact himgμ)
  have hxs' : ∀ p ∈ xs, ∃ q ∈ d.ls,
      p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)) := by
    intro p hp
    obtain ⟨e, he, hpe⟩ := hxs p hp
    obtain ⟨q, hq, rfl⟩ := hmemes e he
    exact ⟨q, hq, (hvarse q) ▸ hpe⟩
  have hμvars' : ∀ p ∈ xs, ∀ r' ∈ (μ p.1 p.2).varFinset, ∃ q ∈ d.ls,
      r' ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)) := by
    intro p hp r' hr'
    obtain ⟨e, he, hre⟩ := hμvars p hp r' hr'
    obtain ⟨q, hq, rfl⟩ := hmemes e he
    exact ⟨q, hq, (hvarse q) ▸ hre⟩
  refine ⟨xs, fun q hq => hunif _ (hesmem q hq), hsupp, hxs', hxsnd, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, hpq⟩ := hxs' p hp
    exact hintro q hq p hpq
  · intro p hp q hq
    refine ⟨himg p hp q hq, fun hc => ?_⟩
    obtain ⟨q', hq', hqq⟩ := hμvars' p hp q hq
    exact hintro q' hq' q hqq (xSolved_subset_xIntro _ hc)
  · exact hμvars'
  · intro lv₂ h
    exact habs.1 lv₂ fun e he => by
      obtain ⟨q, hq, rfl⟩ := hmemes e he
      exact h q hq
  · -- the unifier is most general at the list of pairs, read at any index
    intro i
    have h := habs.2 i
    rw [hes, List.map_map] at h
    exact h

/-- **And the step always has a unifier**: §2.2's algorithm on the list, which is the form the
construction used before finding 130 asked it to choose. -/
theorem exists_unifier_context {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l : Term S α τ₀}
    (d : Decomp l) {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (heq : ∀ q ∈ d.ls, Val.isubst lv (tv q.1 q.2) = Val.isubst lv (fun _ => q.2))
    (hintro : ∀ q ∈ d.ls, ∀ p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)),
      p ∉ xIntro (Γ₁ ++ Γ₂)) :
    ∃ (μ : Subst S α α) (xs : List (Sigma α)),
      (∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2) = Val.isubst (diag μ) (fun _ => q.2)) ∧
      (∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2) ∧
      (∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset) ∧ xs.Nodup ∧
      (∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ Γ₂)) ∧
      (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧ q ∉ xSolved (Γ₁ ++ Γ₂)) ∧
      (∀ p ∈ xs, ∀ r' ∈ (μ p.1 p.2).varFinset,
        ∃ q ∈ d.ls, r' ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset) ∧
      (∀ lv₂ : ∀ τ : S.Srt, α τ → Val S α ι τ,
        (∀ q ∈ d.ls, Val.isubst lv₂ (tv q.1 q.2) = Val.isubst lv₂ (fun _ => q.2)) →
          compFo μ lv₂ = lv₂) ∧
      ∀ i : ι, Mgu μ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α)) := by
  classical
  set i₀ := Classical.arbitrary ι with hi₀
  have hu : ∃ θ : Subst S α α,
      UnifiesAll θ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i₀, q.2⟩ : Rule S α)) :=
    ⟨fun υ y => lv υ y i₀, fun e he => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
      exact (isubst_eq_iff i₀).mp (heq q hq)⟩
  have hmgu := exists_mgu hu
  obtain ⟨μ, hm, hsuppμ, himgμ, -⟩ := hmgu
  obtain ⟨xs, h⟩ := unifier_data_context d i₀ μ hm hsuppμ himgμ hintro
  exact ⟨μ, xs, h⟩

/-- **And when its problem has a *common* matcher, it has one that fixes the system** (finding 130):
the **oriented** unifier, which `exists_mgu_imgIn_mem` builds from the instance hypothesis the
matcher supplies per equation, and which then cannot move a variable the system has
(`fix_xVars_of_oriented_of_matcher`). This is the premise the two `Context` rules record in place of
the convention §4.5 states and nothing can meet. -/
theorem exists_unifier_context_fix {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l : Term S α τ₀}
    (d : Decomp l) {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (heq : ∀ q ∈ d.ls, Val.isubst lv (tv q.1 q.2) = Val.isubst lv (fun _ => q.2))
    (hintro : ∀ q ∈ d.ls, ∀ p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)),
      p ∉ xIntro (Γ₁ ++ Γ₂))
    (hlsfresh : ∀ q ∈ d.ls, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (htvΓ : ∀ q ∈ d.ls, ∀ p ∈ Val.vars (tv q.1 q.2), p ∈ xVars (Γ₁ ++ Γ₂)) :
    ∃ (μ : Subst S α α) (xs : List (Sigma α)),
      (∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2) = Val.isubst (diag μ) (fun _ => q.2)) ∧
      (∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2) ∧
      (∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset) ∧ xs.Nodup ∧
      (∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ Γ₂)) ∧
      (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧ q ∉ xSolved (Γ₁ ++ Γ₂)) ∧
      (∀ p ∈ xs, ∀ r' ∈ (μ p.1 p.2).varFinset,
        ∃ q ∈ d.ls, r' ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset) ∧
      (∀ lv₂ : ∀ τ : S.Srt, α τ → Val S α ι τ,
        (∀ q ∈ d.ls, Val.isubst lv₂ (tv q.1 q.2) = Val.isubst lv₂ (fun _ => q.2)) →
          compFo μ lv₂ = lv₂) ∧
      (∀ i : ι, Mgu μ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α))) ∧
      ∀ i : ι, (∃ ν : Subst S α α, ∀ q ∈ d.ls, (q.2).subst ν = tv q.1 q.2 i) →
        ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2 := by
  classical
  set i₀ := Classical.arbitrary ι with hi₀
  have hu : ∃ θ : Subst S α α,
      UnifiesAll θ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i₀, q.2⟩ : Rule S α)) :=
    ⟨fun υ y => lv υ y i₀, fun e he => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
      exact (isubst_eq_iff i₀).mp (heq q hq)⟩
  by_cases hcm : ∃ ν : Subst S α α, ∀ q ∈ d.ls, (q.2).subst ν = tv q.1 q.2 i₀
  · -- the oriented unifier, whose images are variables of the `tᵢ`
    obtain ⟨ν, hν⟩ := hcm
    obtain ⟨σ, hm, hsuppσ, himgσ⟩ := exists_mgu_imgIn_mem
      (N := {z : Sigma α | ∃ q ∈ d.ls, z ∈ (tv q.1 q.2 i₀).varFinset}) hu
      (fun e he => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
        exact ⟨ν, hν q hq⟩)
      (fun e he z hz => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
        exact ⟨q, hq, hz⟩)
    have himgIn : σ.ImgIn (eqnVars (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i₀, q.2⟩ : Rule S α))) := by
      intro p hp z hz
      by_cases hfix : σ p.1 p.2 = Term.var p.2
      · rw [hfix, Term.varFinset_var, Finset.mem_singleton] at hz
        rw [hz]
        exact hp
      · obtain ⟨q, hq, hzq⟩ := himgσ p hfix z hz
        exact mem_eqnVars_iff.mpr ⟨_, List.mem_map.mpr ⟨q, hq, rfl⟩,
          Finset.mem_union_left _ hzq⟩
    obtain ⟨xs, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      unifier_data_context d i₀ σ hm hsuppσ himgIn hintro
    refine ⟨σ, xs, h1, h2, h3, h4, h5, h6, h7, h8, h9, fun i hcm' p hp => ?_⟩
    rw [Subsingleton.elim i i₀] at hcm'
    exact fix_xVars_of_oriented_of_matcher d i₀ hm hsuppσ himgσ
      (fun q hq z hz => ⟨q, hq, hz⟩) (fun z hz => by
        obtain ⟨q, hq, hzq⟩ := hz
        exact htvΓ q hq z (Set.mem_iUnion.mpr ⟨i₀, Finset.mem_coe.mpr hzq⟩))
      hlsfresh hcm' hp
  · -- no common matcher, and the premise is empty
    obtain ⟨μ, xs, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := exists_unifier_context d heq hintro
    refine ⟨μ, xs, h1, h2, h3, h4, h5, h6, h7, h8, h9, fun i hcm' => ?_⟩
    rw [Subsingleton.elim i i₀] at hcm'
    exact absurd hcm' hcm

end Unifier

/-! ### The same unifier, computed

Which most general unifier the rule records is left open above, and the search's completeness closes
it: the record list has to be the one §2.2's algorithm produces (finding 140), and for *these* two
rules so does the substitution, `hμfix` being met by no other (findings 130 and 142). So the
construction names the algorithm, through the bridge of `Compute/Unifier.lean`.
-/

section Computed

open Compute

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op] [Inhabited ι] [Subsingleton ι]

/-- **The unifier the two `Context` rules record is one layer 2 computes.** `exists_unify_eqs`'s
reading of `exists_unifier_context_fix`: the same list of side conditions, at the substitution and
the record list `unify` answers with on the *matching* problem — and `hμfix` with them. -/
theorem exists_unify_context_fix {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l : Term S α τ₀}
    (d : Decomp l) {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (heq : ∀ q ∈ d.ls, Val.isubst lv (tv q.1 q.2) = Val.isubst lv (fun _ => q.2))
    (hintro : ∀ q ∈ d.ls, ∀ p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)),
      p ∉ xIntro (Γ₁ ++ Γ₂))
    (hlsfresh : ∀ q ∈ d.ls, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (htvΓ : ∀ q ∈ d.ls, ∀ p ∈ Val.vars (tv q.1 q.2), p ∈ xVars (Γ₁ ++ Γ₂)) :
    ∃ (N : Nat) (σ : Assoc S α),
      (∀ n, N ≤ n → unify n
          (d.ls.map fun q => (⟨q.1, q.2, tv q.1 q.2 (default : ι)⟩ : Rule S α)) []
        = .success σ) ∧
      (∀ q ∈ d.ls, Val.isubst (diag (Assoc.toSubst σ)) (tv q.1 q.2)
        = Val.isubst (diag (Assoc.toSubst σ)) (fun _ => q.2)) ∧
      (∀ p : Sigma α, p ∉ Assoc.dom σ → Assoc.toSubst σ p.1 p.2 = Term.var p.2) ∧
      (∀ p ∈ Assoc.dom σ, ∃ q ∈ d.ls,
        p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset) ∧ (Assoc.dom σ).Nodup ∧
      (∀ p ∈ Assoc.dom σ, p ∉ xIntro (Γ₁ ++ Γ₂)) ∧
      (∀ p ∈ Assoc.dom σ, ∀ w ∈ (Assoc.toSubst σ p.1 p.2).varFinset,
        w ∉ Assoc.dom σ ∧ w ∉ xSolved (Γ₁ ++ Γ₂)) ∧
      (∀ p ∈ Assoc.dom σ, ∀ w ∈ (Assoc.toSubst σ p.1 p.2).varFinset,
        ∃ q ∈ d.ls, w ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset) ∧
      (∀ lv₂ : ∀ τ : S.Srt, α τ → Val S α ι τ,
        (∀ q ∈ d.ls, Val.isubst lv₂ (tv q.1 q.2) = Val.isubst lv₂ (fun _ => q.2)) →
          compFo (Assoc.toSubst σ) lv₂ = lv₂) ∧
      (∀ i : ι, Mgu (Assoc.toSubst σ)
        (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α))) ∧
      ∀ i : ι, (∃ ν : Subst S α α, ∀ q ∈ d.ls, (q.2).subst ν = tv q.1 q.2 i) →
        ∀ p ∈ xVars (Γ₁ ++ Γ₂), Assoc.toSubst σ p.1 p.2 = Term.var p.2 := by
  classical
  -- the pairs, with the hole's term on the left
  set es : List ((τ : S.Srt) × Val S α ι τ × Val S α ι τ) :=
    d.ls.map (fun q => ⟨q.1, (fun _ => q.2 : Val S α ι q.1), tv q.1 q.2⟩) with hesdef
  have hmemes : ∀ e ∈ es, ∃ q ∈ d.ls,
      e = (⟨q.1, (fun _ => q.2 : Val S α ι q.1), tv q.1 q.2⟩ :
        (τ : S.Srt) × Val S α ι τ × Val S α ι τ) := by
    intro e he
    rw [hesdef] at he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    exact ⟨q, hq, rfl⟩
  have hesmem : ∀ q ∈ d.ls, (⟨q.1, (fun _ => q.2 : Val S α ι q.1), tv q.1 q.2⟩ :
      (τ : S.Srt) × Val S α ι τ × Val S α ι τ) ∈ es := by
    intro q hq
    rw [hesdef]
    exact List.mem_map_of_mem hq
  -- the problem is the one the enumerator poses
  have hprob : (es.map fun e => (⟨e.1, e.2.1 (default : ι), e.2.2 (default : ι)⟩ : Rule S α))
      = d.ls.map fun q => (⟨q.1, q.2, tv q.1 q.2 (default : ι)⟩ : Rule S α) := by
    rw [hesdef, List.map_map]
    rfl
  -- the pairs' variables, read back at the holes
  have hvars : ∀ (e : (τ : S.Srt) × Val S α ι τ × Val S α ι τ) (p : Sigma α), e ∈ es →
      p ∈ Val.vars e.2.1 ∪ Val.vars e.2.2 →
      ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset := by
    intro e p he hp
    obtain ⟨q, hq, rfl⟩ := hmemes e he
    refine ⟨q, hq, ?_⟩
    rcases hp with hp | hp
    · exact Or.inr (by rw [vars_eq_varFinset (fun _ => q.2) (default : ι)] at hp; exact hp)
    · exact Or.inl hp
  obtain ⟨N, σ, hansE, hunif, hsupp, hxs, hnd, himg, himgvars, habs, hmgu⟩ :=
    exists_unify_of_isubst_eqs es (fun e he => by
      obtain ⟨q, hq, rfl⟩ := hmemes e he
      exact (heq q hq).symm)
  have hxs' : ∀ p ∈ Assoc.dom σ, ∃ q ∈ d.ls,
      p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset := by
    intro p hp
    obtain ⟨e, he, hpe⟩ := hxs p hp
    exact hvars e p he hpe
  have himgvars' : ∀ p ∈ Assoc.dom σ, ∀ w ∈ (Assoc.toSubst σ p.1 p.2).varFinset,
      ∃ q ∈ d.ls, w ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset := by
    intro p hp w hw
    obtain ⟨e, he, hwe⟩ := himgvars p hp w hw
    exact hvars e w he hwe
  have hmgu' : ∀ i : ι, Mgu (Assoc.toSubst σ)
      (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α)) := by
    intro i
    have h1 : (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α))
        = (es.map fun e => (⟨e.1, e.2.1 i, e.2.2 i⟩ : Rule S α)).map
          fun e => (⟨e.1, e.2.2, e.2.1⟩ : Rule S α) := by
      rw [hesdef, List.map_map, List.map_map]
      rfl
    rw [h1]
    exact (hmgu i).swap
  refine ⟨N, σ, fun n hn => by rw [← hprob]; exact hansE n hn,
    fun q hq => (hunif _ (hesmem q hq)).symm, hsupp, hxs', hnd,
    fun p hp => ?_, fun p hp w hw => ⟨himg p hp w hw, ?_⟩, himgvars',
    fun lv₂ h₂ => habs lv₂ (fun e he => by
      obtain ⟨q, hq, rfl⟩ := hmemes e he
      exact (h₂ q hq).symm), hmgu', fun i hm p hp => ?_⟩
  · obtain ⟨q, hq, hpq⟩ := hxs' p hp
    exact hintro q hq p hpq
  · obtain ⟨q, hq, hwq⟩ := himgvars' p hp w hw
    exact fun hc => hintro q hq w hwq (xSolved_subset_xIntro _ hc)
  · refine toSubst_eq_var_of_match es (hansE N le_rfl) (fun e he r hr => ?_)
      (fun e he r hr => ?_) ?_ p hp
    · obtain ⟨q, hq, rfl⟩ := hmemes e he
      rw [vars_eq_varFinset (fun _ => q.2) (default : ι)] at hr
      exact hlsfresh q hq r hr
    · obtain ⟨q, hq, rfl⟩ := hmemes e he
      exact htvΓ q hq r hr
    · obtain ⟨ν, hν⟩ := hm
      refine ⟨ν, fun e he => ?_⟩
      obtain ⟨q, hq, rfl⟩ := hmemes e he
      dsimp only
      rw [val_apply_eq (tv q.1 q.2) (default : ι) i]
      exact hν q hq

end Computed

section Inside

variable [DecidableEq (Sigma α)]

/-- **A recipe read through a public context over the replaced one's own holes is strictly inside
it.** This is the occurs-check at a sub-context of the redex, and it is also what says the step's
*new* recipes agree with the old ones at the variables such a context names: Lemma 4.18 moves a
recipe only where the replaced one sits inside it. -/
theorem isProperSubterm_rc_of_hole {υ : S.Srt} {f : S.Op} {hf : S.resSort f = υ}
    {Cs : (i : Fin (S.arity f)) → Term S α (S.argSort f i)} {rcp rc' : Subst S α α} {τ : S.Srt}
    {c : Term S α τ} (hcsub : ↑c.varFinset ⊆ (↑(Term.app f hf Cs).varFinset : Set (Sigma α)))
    {p : Sigma α} (hp : p ∈ (c.subst rcp).varFinset) :
    IsProperSubterm (rc' p.1 p.2) (((Term.app f hf Cs).subst rcp).subst rc') := by
  rw [Term.varFinset_subst, Finset.mem_biUnion] at hp
  obtain ⟨z, hz, hp⟩ := hp
  refine IsProperSubterm.of_subOrSelf
    (subOrSelf_of_mem_subterms (mem_subterms_of_mem_varFinset hp)) ?_
  have h1 : IsProperSubterm ((Term.var z.2 : Term S α z.1).subst rcp)
      ((Term.app f hf Cs).subst rcp) :=
    (isProperSubterm_var_of_mem_varFinset
      (Finset.mem_coe.mp (hcsub (Finset.mem_coe.mpr hz)))).subst rcp
  rw [Term.subst_var] at h1
  exact h1.subst rc'

end Inside

section Offered

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **A `Context-1` block mentions no variable the system resolves** — the condition
`exists_xSatBy_of_constraints_reduces` asks of the system whose facts the moved derivations are read
in. The block's own recipes are the matched rules', which Definition 4.1's condition on `σ` keeps
clear of what `σ` resolves, and its fresh second-order variables, which the system does not mention
at all; its constraints and normalisation conditions carry no recipe. -/
theorem solSo_not_mem_context₁ {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀}
    (d : Decomp l) {Ys : (q : Sigma (Hole S α)) → α q.1} {rp rp' : Subst S (Hole S α) α}
    (hsame : ∀ q ∈ d.ls ++ d.ys, rp' q.1 q.2 = rp q.1 q.2)
    (hYfresh : ∀ q ∈ d.ys ++ d.zs, rp q.1 q.2 = Term.var (Ys q))
    (hzcl : ∀ q ∈ d.zs, (rp' q.1 q.2).varFinset = ∅)
    (hleg : ∀ q ∈ d.ls, XRecipeOpen Γ₁ (rp q.1 q.2))
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hwf : XSysWF (Γ₁ ++ Γ₂)) (hsig : XSigmaOk (Γ₁ ++ Γ₂)) :
    ∀ it ∈ Γ₁ ++ d.block₁ Ys rp rp' r ++ Γ₂, ∀ q ∈ XItem.recipeVars it,
      ∀ M : Term S α q.1, XItem.solSo q.2 M ∉ Γ₁ ++ Γ₂ := by
  -- the variables the block's two recipes name: the old system's, and its own fresh ones
  have hctxvar : ∀ rr : Subst S (Hole S α) α, (∀ q ∈ d.ls, rr q.1 q.2 = rp q.1 q.2) →
      (∀ q ∈ d.ys ++ d.zs, ∀ p ∈ (rr q.1 q.2).varFinset, p = (⟨q.1, Ys q⟩ : Sigma α)) →
      ∀ p ∈ (d.ctx.subst rr).varFinset,
        p ∈ xPars (Γ₁ ++ Γ₂) ∪ xDed (Γ₁ ++ Γ₂) ∨
          ∃ q ∈ d.ys ++ d.zs, p = (⟨q.1, Ys q⟩ : Sigma α) := by
    intro rr h1 h2 p hp
    obtain ⟨q, hq, hpq⟩ := exists_holeIn_of_mem_varFinset d.ctx hp
    rcases List.mem_append.mp (d.mem_pars_of_holeIn hq) with h | h
    · rcases List.mem_append.mp h with h | h
      · rw [h1 q h] at hpq
        refine Or.inl ?_
        rcases (hleg q h).2 (Finset.mem_coe.mpr hpq) with hc | hc
        · exact Or.inl (by rw [xPars_append]; exact Or.inl hc)
        · exact Or.inr (by rw [xDed_append]; exact Or.inl hc)
      · exact Or.inr ⟨q, List.mem_append_left _ h, h2 q (List.mem_append_left _ h) p hpq⟩
    · exact Or.inr ⟨q, List.mem_append_right _ h, h2 q (List.mem_append_right _ h) p hpq⟩
  have hrp : ∀ q ∈ d.ys ++ d.zs, ∀ p ∈ (rp q.1 q.2).varFinset,
      p = (⟨q.1, Ys q⟩ : Sigma α) := by
    intro q hq p hp
    rw [hYfresh q hq, Term.varFinset_var, Finset.mem_singleton] at hp
    exact hp
  have hrp' : ∀ q ∈ d.ys ++ d.zs, ∀ p ∈ (rp' q.1 q.2).varFinset,
      p = (⟨q.1, Ys q⟩ : Sigma α) := by
    intro q hq p hp
    rcases List.mem_append.mp hq with h | h
    · rw [hsame q (List.mem_append_right _ h)] at hp
      exact hrp q (List.mem_append_left _ h) p hp
    · rw [hzcl q h] at hp
      exact absurd hp (Finset.notMem_empty p)
  -- a variable of either kind is unresolved: the old ones by Definition 4.1, the fresh ones by
  -- freshness
  have hold : ∀ p ∈ xPars (Γ₁ ++ Γ₂) ∪ xDed (Γ₁ ++ Γ₂), p ∉ xSolvedSo (Γ₁ ++ Γ₂) := by
    intro p hp
    rcases hp with hp | hp
    · exact hwf.not_mem_xSolvedSo hp
    · obtain ⟨it, hit, hdv⟩ := List.mem_map.mp hp
      exact hsig.deds it hit p hdv
  have hfreshY : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xSolvedSo (Γ₁ ++ Γ₂) := by
    intro q hq hc
    obtain ⟨it, hit, hdv⟩ := List.mem_map.mp hc
    refine hYnew q hq (mem_xVars_of_mem_xIntro (Set.mem_biUnion hit ?_))
    cases it with
    | solSo X M =>
      rw [XItem.solvedSo, Option.some.injEq] at hdv
      rw [← hdv]
      simp
    | _ => exact absurd hdv (by simp [XItem.solvedSo])
  intro it hit q hq M hsolSo
  have hsol : q ∈ xSolvedSo (Γ₁ ++ Γ₂) :=
    List.mem_map.mpr ⟨XItem.solSo q.2 M, hsolSo, rfl⟩
  rcases List.mem_append.mp hit with h | h
  · rcases List.mem_append.mp h with h | h
    · exact hsig.recipes it (List.mem_append_left _ h) q hq hsol
    · rw [Decomp.block₁] at h
      rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · obtain ⟨q', -, rfl⟩ := List.mem_map.mp h
          exact absurd hq (by simp [XItem.recipeVars])
        · obtain ⟨q', -, rfl⟩ := List.mem_map.mp h
          exact absurd hq (by simp [XItem.recipeVars])
      · rcases List.mem_cons.mp h with rfl | h
        · rw [XItem.recipeVars] at hq
          rcases hctxvar rp' (fun q' hq' => hsame q' (List.mem_append_left _ hq')) hrp' q hq with
            hc | ⟨q', hq', rfl⟩
          · exact hold q hc hsol
          · exact hfreshY q' hq' hsol
        · obtain rfl : it = XItem.eqn (d.binders Ys) (d.ctx.subst rp) (d.ctx.subst rp') := by
            simpa using h
          rw [XItem.recipeVars] at hq
          rcases hq with hq | hq
          · rcases hctxvar rp (fun _ _ => rfl) hrp q hq with hc | ⟨q', hq', rfl⟩
            · exact hold q hc hsol
            · exact hfreshY q' hq' hsol
          · rcases hctxvar rp' (fun q' hq' => hsame q' (List.mem_append_left _ hq')) hrp' q hq with
              hc | ⟨q', hq', rfl⟩
            · exact hold q hc hsol
            · exact hfreshY q' hq' hsol
  · exact hsig.recipes it (List.mem_append_right _ h) q hq hsol

/-- **A `Context-2` block mentions no variable the system resolves** either: its only recipes are
the ones the equation records, over the matched rules' and its own fresh variables. -/
theorem solSo_not_mem_context₂ {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l : Term S α τ₀}
    (d : Decomp l) {Ys : (q : Sigma (Hole S α)) → α q.1} {rp : Subst S (Hole S α) α}
    {ctx' : Term S (Hole S α) τ₀}
    (hctx'vars : ∀ q : Sigma (Hole S α), HoleIn q ctx' → q ∈ d.pars)
    (hYfresh : ∀ q ∈ d.ys ++ d.zs, rp q.1 q.2 = Term.var (Ys q))
    (hleg : ∀ q ∈ d.ls, XRecipeOpen Γ₁ (rp q.1 q.2))
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hwf : XSysWF (Γ₁ ++ Γ₂)) (hsig : XSigmaOk (Γ₁ ++ Γ₂)) :
    ∀ it ∈ Γ₁ ++ d.block₂ Ys rp ctx' ++ Γ₂, ∀ q ∈ XItem.recipeVars it,
      ∀ M : Term S α q.1, XItem.solSo q.2 M ∉ Γ₁ ++ Γ₂ := by
  have hctxvar : ∀ {τ : S.Srt} (D : Term S (Hole S α) τ),
      (∀ q : Sigma (Hole S α), HoleIn q D → q ∈ d.pars) →
      ∀ p ∈ (D.subst rp).varFinset,
        p ∈ xPars (Γ₁ ++ Γ₂) ∪ xDed (Γ₁ ++ Γ₂) ∨
          ∃ q ∈ d.ys ++ d.zs, p = (⟨q.1, Ys q⟩ : Sigma α) := by
    intro τ D hD p hp
    obtain ⟨q, hq, hpq⟩ := exists_holeIn_of_mem_varFinset D hp
    rcases List.mem_append.mp (hD q hq) with h | h
    · rcases List.mem_append.mp h with h | h
      · refine Or.inl ?_
        rcases (hleg q h).2 (Finset.mem_coe.mpr hpq) with hc | hc
        · exact Or.inl (by rw [xPars_append]; exact Or.inl hc)
        · exact Or.inr (by rw [xDed_append]; exact Or.inl hc)
      · rw [hYfresh q (List.mem_append_left _ h), Term.varFinset_var,
          Finset.mem_singleton] at hpq
        exact Or.inr ⟨q, List.mem_append_left _ h, hpq⟩
    · rw [hYfresh q (List.mem_append_right _ h), Term.varFinset_var,
        Finset.mem_singleton] at hpq
      exact Or.inr ⟨q, List.mem_append_right _ h, hpq⟩
  have hold : ∀ p ∈ xPars (Γ₁ ++ Γ₂) ∪ xDed (Γ₁ ++ Γ₂), p ∉ xSolvedSo (Γ₁ ++ Γ₂) := by
    intro p hp
    rcases hp with hp | hp
    · exact hwf.not_mem_xSolvedSo hp
    · obtain ⟨it, hit, hdv⟩ := List.mem_map.mp hp
      exact hsig.deds it hit p hdv
  have hfreshY : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xSolvedSo (Γ₁ ++ Γ₂) := by
    intro q hq hc
    obtain ⟨it, hit, hdv⟩ := List.mem_map.mp hc
    refine hYnew q hq (mem_xVars_of_mem_xIntro (Set.mem_biUnion hit ?_))
    cases it with
    | solSo X M =>
      rw [XItem.solvedSo, Option.some.injEq] at hdv
      rw [← hdv]
      simp
    | _ => exact absurd hdv (by simp [XItem.solvedSo])
  intro it hit q hq M hsolSo
  have hsol : q ∈ xSolvedSo (Γ₁ ++ Γ₂) :=
    List.mem_map.mpr ⟨XItem.solSo q.2 M, hsolSo, rfl⟩
  rcases List.mem_append.mp hit with h | h
  · rcases List.mem_append.mp h with h | h
    · exact hsig.recipes it (List.mem_append_left _ h) q hq hsol
    · rw [Decomp.block₂] at h
      rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · obtain ⟨q', -, rfl⟩ := List.mem_map.mp h
          exact absurd hq (by simp [XItem.recipeVars])
        · obtain ⟨q', -, rfl⟩ := List.mem_map.mp h
          exact absurd hq (by simp [XItem.recipeVars])
      · obtain rfl : it = XItem.eqn (d.binders Ys) (d.ctx.subst rp) (ctx'.subst rp) := by
          simpa using h
        rw [XItem.recipeVars] at hq
        rcases hq with hq | hq
        · rcases hctxvar d.ctx (fun q' hq' => d.mem_pars_of_holeIn hq') q hq with
            hc | ⟨q', hq', rfl⟩
          · exact hold q hc hsol
          · exact hfreshY q' hq' hsol
        · rcases hctxvar ctx' hctx'vars q hq with hc | ⟨q', hq', rfl⟩
          · exact hold q hc hsol
          · exact hfreshY q' hq' hsol
  · exact hsig.recipes it (List.mem_append_right _ h) q hq hsol

/-- **The occurs-check a `Context` step spends.** The recipe the step offers is a public context
over the decomposition's holes, and each variable's image sits *strictly inside* the recipe the step
replaces: at a hole holding one of the matched terms because that hole's recipe is one of the
replaced context's own, and at a variable hole because what the step gives the fresh variable there
is the public sub-context Lemma 4.6 left at that hole — a proper sub-context of the replaced one.
Read through `not_mem_subterms_and_subset_of_isProperSubterm` this is both of Lemma 4.18's
comparisons. The context is any public one over the holes, which covers `Context-1`'s reading of the
decomposition and `Context-2`'s reading of the right-hand side alike. -/
theorem isProperSubterm_rc_ctx {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {rr : Subst S (Hole S α) α}
    {υ : S.Srt} {f : S.Op} {hf : S.resSort f = υ}
    {Cs : (i : Fin (S.arity f)) → Term S α (S.argSort f i)} {rcp rc' : Subst S α α}
    {τ : S.Srt} {D : Term S (Hole S α) τ}
    (hDpars : ∀ q : Sigma (Hole S α), HoleIn q D → q ∈ d.pars)
    (hls : ∀ q ∈ d.ls, ∃ w : α q.1,
      (⟨q.1, w⟩ : Sigma α) ∈ (Term.app f hf Cs).varFinset ∧ rr q.1 q.2 = rcp q.1 w)
    (hyz : ∀ q ∈ d.ys ++ d.zs, ∀ p ∈ (rr q.1 q.2).varFinset,
      IsProperSubterm (rc' p.1 p.2) (((Term.app f hf Cs).subst rcp).subst rc')) :
    ∀ p ∈ (D.subst rr).varFinset,
      IsProperSubterm (rc' p.1 p.2) (((Term.app f hf Cs).subst rcp).subst rc') := by
  intro p hp
  obtain ⟨q, hq, hpq⟩ := exists_holeIn_of_mem_varFinset D hp
  rcases List.mem_append.mp (hDpars q hq) with h | h
  · rcases List.mem_append.mp h with h | h
    · -- a hole holding one of the matched terms: its recipe is one of the replaced context's own
      obtain ⟨w, hw, hrp⟩ := hls q h
      rw [hrp] at hpq
      refine IsProperSubterm.of_subOrSelf
        (subOrSelf_of_mem_subterms (mem_subterms_of_mem_varFinset hpq)) ?_
      have h1 : IsProperSubterm ((Term.var w : Term S α q.1).subst rcp)
          ((Term.app f hf Cs).subst rcp) :=
        (isProperSubterm_var_of_mem_varFinset (p := (⟨q.1, w⟩ : Sigma α)) hw).subst rcp
      rw [Term.subst_var] at h1
      exact h1.subst rc'
    · -- a variable hole: what the step offers there is a proper sub-context of the replaced one,
      -- whether it names it by a fresh variable or carries it outright (finding 80)
      exact hyz q (List.mem_append_left _ h) p hpq
  · exact hyz q (List.mem_append_right _ h) p hpq

/-- **What `Context-1` offers at the hole derives the reduct from the facts the step leaves.** The
offered recipe is the recipe of the rule the step adds and the reduct is that rule's own right-hand
side, so the derivation is the single fact the block inserts — under *any* assignment of recipes and
values, which is what the value solver quantifies over. This is finding 59 in one line: the recipe
`Context-1` offers derives the reduct only through the rule that step adds, and that is why the
rule's completeness has to be read in the system the step builds. -/
theorem xDed_offered_context₁ {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀}
    (d : Decomp l) (Ys : (q : Sigma (Hole S α)) → α q.1) (rcp rcp' : Subst S (Hole S α) α)
    (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    XDed (xFacts rc' lv' (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂))
      ((d.ctx.subst rcp').subst rc') (Val.isubst lv' (fun _ => r)) := by
  refine .fact (mem_xFacts_iff.mpr ⟨d.ctx.subst rcp', fun _ => r, rfl, rfl, ?_⟩)
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  rw [Decomp.block₁]
  exact List.mem_append_right _ (List.mem_cons_self ..)

end Offered

section Redex

variable [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] [∀ τ : S.Srt, Infinite (α τ)]
  {E R : Rules S α} {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The two `Context` rules' dichotomy, as the thesis states it.** `R` having the subterm
property, the rule's right-hand side is either a public context over the decomposition's holes —
case (1), where `Context-2` fires, nothing new being learnt — or a *proper* subterm of one of the
non-variable holes, or closed and normal: case (2), where `Context-1` fires and the step adds the
rule that derives it. -/
theorem decomp_rule_cases {R : Rules S α} (hsubp : SubtermProperty R) {τ₀ : S.Srt}
    {l r : Term S α τ₀} (hR : (⟨τ₀, l, r⟩ : Rule S α) ∈ R) (d : Decomp l) :
    (∃ ctx' : Term S (Hole S α) τ₀, PubTerm ctx' ∧ (ctx'.subst fun _ m => m) = r ∧
      ∀ q : Sigma (Hole S α), HoleIn q ctx' → q ∈ d.pars) ∨
    ((∃ q ∈ d.ls, (⟨τ₀, r⟩ : (ν : S.Srt) × Term S α ν) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : (ν : S.Srt) × Term S α ν) ≠ ⟨q.1, q.2⟩) ∨
      (r.varFinset = ∅ ∧ Normal R r)) := by
  rcases hsubp ⟨τ₀, l, r⟩ hR with hps | ⟨hground, hnorm⟩
  · rcases decomp_cases_of_mem_subterms d (mem_subterms_of_isProperSubterm hps) with hc | hc
    · exact Or.inl hc
    · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr ⟨varFinset_eq_empty_of_isGround hground, hnorm⟩)

/-- **The data the two `Context` rules are guessed from, read on the system.** `hfresh` is §4.1's
"quitte à renommer les variables de la règle" read where it is used — the same hypothesis
`exists_fresh_match` takes for case 3(c) — and `Decomp.varFinset_subset_of_mem_pars` carries it from
the rule to every hole of the decomposition, which is the freshness the two rules' premises ask of
the `lᵢ`, the `yⱼ` and the `z_k`. -/
theorem exists_context_data {Γ : XSystem S α ι} (i₀ : ι) {τ₀ : S.Srt} {X₀ x₀ : α τ₀}
    (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hfresh : ∀ (υ : S.Srt) (l₀ r₀ : Term S α υ) (σ₀ : Subst S α α),
      (⟨υ, l₀, r₀⟩ : Rule S α) ∈ R →
      ∃ (l r : Term S α υ) (σ : Subst S α α), (⟨υ, l, r⟩ : Rule S α) ∈ R ∧
        l.subst σ = l₀.subst σ₀ ∧ (∀ p ∈ l.varFinset, p ∉ xVars Γ) ∧
        ↑r.varFinset ⊆ (↑l.varFinset : Set (Sigma α)))
    (hrulesnv : ∀ (υ : S.Srt) (M : Term S α υ) (t : Val S α ι υ), XRule Γ M t →
      ∀ y : α υ, t ≠ fun _ => Term.var y)
    (hit : XItem.ded X₀ (fun _ => Term.var x₀) ∈ Γ) (hnn : ¬ Normal R (lv τ₀ x₀ i₀))
    (hmin : ∀ w ∈ xSt Γ i₀, IsProperSubterm (w.2.subst fun υ y => lv υ y i₀) (lv τ₀ x₀ i₀) →
      Normal R (w.2.subst fun υ y => lv υ y i₀))
    (hsame : ∀ w ∈ xSt Γ i₀, (∀ y : α w.1, w.2 ≠ Term.var y) →
      (⟨w.1, w.2.subst fun υ y => lv υ y i₀⟩ : STerm S α) = ⟨τ₀, lv τ₀ x₀ i₀⟩ →
      Normal R (w.2.subst fun υ y => lv υ y i₀)) :
    ∃ (C : Term S α τ₀) (rcp : Subst S α α) (vv : ∀ υ : S.Srt, α υ → Val S α ι υ)
      (υ₁ : S.Srt) (f : S.Op) (hf : S.resSort f = υ₁)
      (Cs : (i : Fin (S.arity f)) → Term S α (S.argSort f i))
      (l r : Term S α υ₁) (σ : Subst S α α) (d : Decomp l),
      PubTerm C ∧ (∀ p ∈ C.varFinset, p ∉ xVars Γ) ∧
        (C.subst rcp).subst rc = rc τ₀ X₀ ∧ Val.isubst lv (dsubst vv C) = lv τ₀ x₀ ∧
        (∀ p ∈ C.varFinset, XRule Γ (rcp p.1 p.2) (vv p.1 p.2)) ∧
        (∀ p ∈ C.varFinset, Normal R (Val.isubst lv (vv p.1 p.2) i₀)) ∧
        (⟨υ₁, Term.app f hf Cs⟩ : (ν : S.Srt) × Term S α ν) ∈ C.subterms ∧
        PubTerm (Term.app f hf Cs) ∧
        ¬ Normal R ((Term.app f hf Cs).subst fun υ y => Val.isubst lv (vv υ y) i₀) ∧
        (⟨υ₁, l, r⟩ : Rule S α) ∈ R ∧ d.Proper ∧
        l.subst σ = (Term.app f hf Cs).subst (fun υ y => Val.isubst lv (vv υ y) i₀) ∧
        (∀ p ∈ l.varFinset, p ∉ xVars Γ) ∧ ↑r.varFinset ⊆ (↑l.varFinset : Set (Sigma α)) ∧
        (∀ q ∈ d.ls, ∃ w : α q.1, (⟨q.1, w⟩ : Sigma α) ∈ (Term.app f hf Cs).varFinset ∧
          Val.isubst lv (vv q.1 w) i₀ = (q.2).subst σ) ∧
        (∀ q ∈ d.pars, Normal R ((q.2).subst σ)) ∧
        ∀ q : Sigma (Hole S α), HoleIn q d.ctx →
          ∃ c : Term S α q.1, PubTerm c ∧
            ↑c.varFinset ⊆ (↑(Term.app f hf Cs).varFinset : Set (Sigma α)) ∧
            (⟨q.1, c⟩ : (υ : S.Srt) × Term S α υ) ∈ (Term.app f hf Cs).subterms ∧
            c.subst (fun υ y => Val.isubst lv (vv υ y) i₀) = (q.2).subst σ ∧
            (q ∈ d.ls → ∃ w : α q.1, c = Term.var w) := by
  classical
  -- the constraint's derivation, read as a public context over the rules it uses
  obtain ⟨C, rcp, vv, hC, hCfresh, hCrec, hCval, hrules⟩ :=
    exists_pub_ctx_of_xDed hrc (xDed_of_xSatBy hsat hit) (xVars Γ) (xVars_finite Γ)
  -- the value side, read at the one index: `x₀λ = C₀[t₁,…,tₘ]λ`
  have hinst : C.subst (fun υ y => Val.isubst lv (vv υ y) i₀) = lv τ₀ x₀ i₀ := by
    have h1 : Val.isubst lv (dsubst vv C) i₀ = lv τ₀ x₀ i₀ := by
      rw [hCval]
      rfl
    rwa [Val.isubst, dsubst, Term.subst_subst] at h1
  -- the rules' values are reduced, by the minimality `x₀` was chosen with
  have hnormvv : ∀ p ∈ C.varFinset, Normal R (Val.isubst lv (vv p.1 p.2) i₀) := by
    intro p hp
    have hrule := hrules p hp
    -- the value is a term of the system
    have hst : (⟨p.1, (vv p.1 p.2) i₀⟩ : STerm S α) ∈ xSt Γ i₀ := by
      exact mem_xSt_of_mem_measVals hrule (by rw [XItem.measVals]; exact List.mem_singleton_self _)
        i₀
    have hnv : ∀ y : α p.1, (vv p.1 p.2) i₀ ≠ Term.var y := by
      intro y hy
      refine hrulesnv p.1 _ _ hrule y ?_
      rw [val_eq_diag (vv p.1 p.2) i₀, hy]
    -- and its instance is `x₀λ` itself or a proper subterm of it
    have hsub : (⟨p.1, Val.isubst lv (vv p.1 p.2) i₀⟩ : STerm S α)
        ∈ (lv τ₀ x₀ i₀).subterms := by
      rw [← hinst]
      exact mem_subterms_of_mem_varFinset hp
    rcases eq_or_isProperSubterm_of_mem_subterms hsub with heq | hlt
    · exact hsame _ hst hnv heq
    · exact hmin _ hst hlt
  -- the sub-context the reduction happens at, and Lemma 4.6's cut of the rule along it
  obtain ⟨υ₁, f, hf, Cs, hmemC, hCspub, hCsred, hCsargs⟩ :=
    exists_subctx_redex (ν := fun υ y => Val.isubst lv (vv υ y) i₀) hC hnormvv
      (by rw [hinst]; exact hnn)
  have hvars : ∀ p ∈ (Term.app f hf Cs).varFinset, p ∈ C.varFinset :=
    fun p hp => Term.varFinset_subset_of_mem_subterms hmemC hp
  obtain ⟨l, r, σ, d, hR, hproper, hmatch, hlfresh, hrvars, hls, hholes⟩ :=
    exists_decomp_of_rules_redex i₀ hCspub hRvar hfresh (fun p hp => hnormvv p (hvars p hp))
      hCsargs hCsred
  exact ⟨C, rcp, vv, υ₁, f, hf, Cs, l, r, σ, d, hC, hCfresh, hCrec, hCval, hrules, hnormvv,
    hmemC, hCspub, hCsred, hR, hproper, hmatch, hlfresh, hrvars,
    hls, fun q hq => d.normal_subst_of_mem_pars hproper hmatch hCsargs hq, hholes⟩

end Redex

end Procedure
