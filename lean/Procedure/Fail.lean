import Procedure.Resolve
import Procedure.Diagonal

/-!
# §4.4's `Fail`: the rule a solution forbids

`Fail` sends the system to `⊥`, so it has no assignment to carry and no measure to lower: the
thesis' `lem:comp_fail` says only that the rule **does not apply** to a system a solution satisfies.
Its proof is the one place where the two halves of §4.4's machinery meet head on. The constraint
`X ⊩ f(t₁,…,tₙ)` has a derivation under the assignment (that is what satisfaction says) and `f` is
not public, so the derivation cannot end with an application: it reads a fact, which is an
environment rule `M ⊩ t` with `Xλ = Mλ` and `t₀λ = tλ`
(`Procedure/Witness.lean`'s `exists_xRule_of_not_pub`). Then

* `Xλ = Mλ` and the well-formedness of `λ` bound `M`'s parameters by `ar(X)`, and total
  stratification turns that bound into *positional* legality — `Procedure/TotStrat.lean`'s
  `subset_vars_of_totStrat`, the thesis' "par bonne formation de `λ`, et comme `M` est totalement
  stratifié";
* the same bound and Proposition 4.19's invariant put the constraints that cover `t`'s variables
  before the position too (`subset_xCovered_of_xRuleOk`);
* and `t₀λ = tλ` makes `t₀` and `t` unifiable, which with one index is a unifier of *terms*
  (`Procedure/Diagonal.lean`'s `exists_unifier_of_isubst_eq`).

`Fail`'s premise denies exactly that conjunction, so the rule does not apply.

## What the encoding asks for on top

`Fail`'s premise, being the negation of `Project`'s applicability, also carries `Project`'s
*bookkeeping*: the unifier must leave the variables the system has already resolved alone (`FoOk`)
and must not move a variable the system **introduces**. Those conditions are about first- versus
second-order variables, which this encoding writes with one type (`Marking.lean` is the discussion),
and the thesis, having two, never states them. So they come in as one hypothesis here — `hsep`, that
no variable of the values is a variable the system introduces — and it is what a *strict* marking
gives: `VKind.both`, the name a chapter-3 constraint `X ⊩ x` uses on both sides, is exactly what
`hsep` rules out (finding 53 of `PLAN-CH4.md`).
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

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

/-! ## Lemma `lem:comp_fail` -/

section Fail

variable [Kinds S] [DecidableEq (Sigma α)] [Nonempty ι] [Subsingleton ι] {E R : Rules S α}
  {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **`Project`'s data, from an environment rule that meets a constraint.** Everything `Project`
asks for beyond the step's own shape follows from the rule and the two readings the derivation
hands over — `Xλ = Mλ` and `tλ = t₀λ`:

* `Xλ = Mλ` and the well-formedness of `λ` bound `M`'s parameters by `ar(X)`, and total
  stratification turns that bound into *positional* legality;
* the same bound and Proposition 4.19's invariant put the constraints that cover `t`'s variables
  before the position too;
* `t₀λ = tλ` makes the two values unifiable, and with one index that is a unifier of terms, whose
  support and images `hsep` keeps away from the variables the system introduces.

`Fail` denies this conjunction and the dispatch of §4.5 supplies it, so both read the lemma: the
value is left arbitrary, since nothing here looks at the constraint's head. -/
theorem exists_project_data {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {t₀ t : Val S α ι τ}
    {M : Term S α τ} (hwf : XSysWF (Γ₁ ++ XItem.ded X t₀ :: Γ₂))
    (hstrat : XStrat (Γ₁ ++ XItem.ded X t₀ :: Γ₂))
    (htot : XTotStratSys (Γ₁ ++ XItem.ded X t₀ :: Γ₂)) (hrc : RcOk rc (Γ₁ ++ XItem.ded X t₀ :: Γ₂))
    (hsat : XSatBy E R false rc lv (Γ₁ ++ XItem.ded X t₀ :: Γ₂))
    (hsep : ∀ p ∈ xValVars (Γ₁ ++ XItem.ded X t₀ :: Γ₂), p ∉ xIntro (Γ₁ ++ XItem.ded X t₀ :: Γ₂))
    (hrule : XRule (Γ₁ ++ XItem.ded X t₀ :: Γ₂) M t) (hXrc : rc τ X = M.subst rc)
    (heq : Val.isubst lv t = Val.isubst lv t₀) :
    XRecipeOpen Γ₁ M ∧ (⟨τ, X⟩ : Sigma α) ∉ M.varFinset ∧ Val.vars t ⊆ xCovered Γ₁ ∧
      ∃ (μ : Subst S α α) (xs : List (Sigma α)),
        Val.isubst (diag μ) t = Val.isubst (diag μ) t₀ ∧
        FoOk μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ∧
        (∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2) ∧
        (∀ p ∈ xs, p ∈ Val.vars t ∪ Val.vars t₀) ∧ xs.Nodup ∧
        (∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ XItem.ded X t₀ :: Γ₂)) ∧
        (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset,
          q ∉ xs ∧ q ∉ xSolved (Γ₁ ++ XItem.ded X t₀ :: Γ₂)) ∧
        (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ Val.vars t ∪ Val.vars t₀) ∧
        compFo μ lv = lv := by
  have hit : XItem.ded X t₀ ∈ Γ₁ ++ XItem.ded X t₀ :: Γ₂ :=
    List.mem_append_right _ (List.mem_cons_self ..)
  -- `Xλ = Mλ` bounds the parameters `M` needs by the constraint's arity
  have hXrec : XRecipe Γ₁ (rc τ X) := (hsat.ok_of_eq rfl).1
  have hmaxpar : maxpar (Γ₁ ++ XItem.ded X t₀ :: Γ₂) M ≤ nPars Γ₁ := by
    have h1 : maxpar (Γ₁ ++ XItem.ded X t₀ :: Γ₂) (rc τ X) ≤ nPars Γ₁ :=
      (subset_xPars_iff_maxpar_le (fun p hp => by
        rw [xPars_append]
        exact Or.inl (hXrec.2 hp))).mp hXrec.2
    rw [hXrc] at h1
    have h2 := maxpar_le_maxpar_subst (Γ := Γ₁ ++ XItem.ded X t₀ :: Γ₂) hrc M
    omega
  -- so the recipe is legal at the constraint's position, `M` being totally stratified
  have hleg : XRecipeOpen Γ₁ M :=
    ⟨(hwf.xRecipeOpen_of_xRule hrule).1,
      subset_vars_of_totStrat (hwf.xRecipeOpen_of_xRule hrule).2
        (xTotStrat_of_xRule htot hrule) hmaxpar⟩
  -- the constraint's own variable is not one of the recipe's
  have hXM : (⟨τ, X⟩ : Sigma α) ∉ M.varFinset := by
    intro hc
    rcases hleg.2 hc with hpar | hded
    · exact hwf.not_mem_xDed (by rw [xPars_append]; exact Or.inl hpar)
        (List.mem_map.mpr ⟨_, hit, rfl⟩)
    · exact (not_mem_xDed_of_dedVar (it := XItem.ded X t₀) hwf rfl).1 hded
  -- and Proposition 4.19's invariant puts the constraints that cover `t` before the position
  have hcovt : Val.vars t ⊆ xCovered Γ₁ :=
    subset_xCovered_of_xRuleOk hwf (xRuleOk_of_xRule hstrat hrule) hleg.2 hmaxpar
  -- `t₀λ = tλ` makes the two values unifiable, and with one index that is a unifier of terms
  obtain ⟨μ, xs, hunif, hsupp, hxs, hnd, himg, hvars, hlv⟩ := exists_unifier_of_isubst_eq heq
  -- the bookkeeping: what the unifier moves is a variable of the values, which `hsep` frees
  have hval : ∀ p ∈ Val.vars t ∪ Val.vars t₀,
      p ∈ xValVars (Γ₁ ++ XItem.ded X t₀ :: Γ₂) := by
    rintro p (hp | hp)
    · rcases hrule with ⟨w, -, hmem⟩ | hmem
      · exact Set.mem_biUnion hmem hp
      · exact Set.mem_biUnion hmem hp
    · exact Set.mem_biUnion hit hp
  have hfresh : ∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ XItem.ded X t₀ :: Γ₂) :=
    fun p hp => hsep p (hval p (hxs p hp))
  have hfo : FoOk μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) := by
    intro p hp
    rw [xSolved_substSo] at hp
    refine hsupp p fun hc => hfresh p hc ?_
    exact xSolved_replace_subset_xIntro (t := t₀) hp
  exact ⟨hleg, hXM, hcovt, μ, xs, hunif, hfo, hsupp, hxs, hnd, hfresh,
    fun p hp q hq => ⟨himg p hp q hq, fun hc => hsep q (hval q (hvars p hp q hq))
      (xSolved_subset_xIntro _ hc)⟩, hvars, hlv⟩

/-- **The thesis' `Fail` lemma**: the rule does not apply to a system a solution satisfies. The
solution is the whole content — the constraint whose head is not public is met by an environment
rule, and `Fail`'s premise says no rule meets it — and `hsep` is the encoding's price, §4.1's
separation of the kinds of variable at the variables a unifier may move. -/
theorem comp_fail {Γ : XSystem S α ι} (hwf : XSysWF Γ) (hstrat : XStrat Γ)
    (htot : XTotStratSys Γ) (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ) : ¬ XStep Γ none := by
  intro hstep
  cases hstep with
  | @fail Γ₁ Γ₂ τ X f hf hnpub ts hnorule =>
    have hit : XItem.ded X (fun j => Term.app f hf fun i => ts i j)
        ∈ Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂ :=
      List.mem_append_right _ (List.mem_cons_self ..)
    -- the derivation reads an environment rule, its head not being public
    obtain ⟨M, t, hrule, hXrc, heq⟩ := exists_xRule_of_not_pub hrc hsat hnpub hit
    -- and the rule carries `Project`'s data, which `Fail`'s premise denies
    obtain ⟨hleg, hXM, hcovt, μ, xs, hunif, hfo, hsupp, hxs, hnd, hfresh, himg, hvars, -⟩ :=
      exists_project_data hwf hstrat htot hrc hsat hsep hrule hXrc heq
    exact hnorule M t hrule hleg hXM hcovt μ xs hfo hsupp hxs hnd hfresh himg hvars hunif

/-- **A satisfied system is pre-resolved or steps** — and never to `⊥`. Lemma 4.8 says a system is
pre-resolved exactly when no pre-resolution rule applies, so a system that is not pre-resolved
admits *some* rule; `comp_fail` rules out the one that fails. This is the form the progression
lemmas open with: along a derivation from a satisfiable system the pre-resolution phase always has a
rule to run, and `Fail` is not it. -/
theorem exists_xStep_of_not_preResolved [∀ τ : S.Srt, Infinite (α τ)] {Γ : XSystem S α ι}
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (htot : XTotStratSys Γ) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ)
    (hres : ¬ XPreResolved Γ) : ∃ Γ' : XSystem S α ι, XStep Γ (some Γ') := by
  obtain ⟨r, hstep⟩ : ∃ r, XStep Γ r := by
    by_contra hc
    exact hres ((xPreResolved_iff hwf).mpr fun r hr => hc ⟨r, hr⟩)
  cases r with
  | none => exact absurd hstep (comp_fail hwf hstrat htot hrc hsat hsep)
  | some Γ' => exact ⟨Γ', hstep⟩

end Fail

end Procedure
