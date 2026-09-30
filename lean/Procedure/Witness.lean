import Procedure.Main
import Procedure.Covering
import Procedure.Deduc

/-!
# §4.4's witnesses: a derivation read as a context over the system's own recipes

Three of §4.4's ten lemmas build their `λ'` rather than inherit it: `Coalesce`, `Narrowing` and
`Discard`. All three start from the same reading of the hypothesis `θ, λ ⊨ Σ`: the constraints of
`𝒞` are a system of second-order equations
```
X₁ =? C₁[M₁,…,M_m]   …   X_n =? C_n[M₁,…,M_m]
```
where the `Cᵢ` are *public contexts* and the `Mⱼ` are the recipes of the environment rules the
deduction of each constraint used. That system is what Lemma 4.18 (`Procedure/SoUnif.lean`) asks
for, and it is nothing but the derivation `λ(Xᵢ) ⊩_{Φλ} sᵢλ` read off as a term: `XDed`'s `app` case
is the context, its `fact` case the rules.

This file makes that reading precise in the form the three lemmas need — with the uses of **one**
designated environment rule left open, as a variable `X₀` the system does not mention. Filling the
hole with the rule's own recipe gives the derivation back; filling it with any recipe that deduces
the same value from the *other* rules gives a derivation over the system without that rule, for any
assignment of recipes — which is what `Discard` does, and what makes the thesis' `U₀{X₀ ↦ M}` and
`U₀{X₀ ↦ N}` two readings of one context.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## What a fact of a system is -/

section Facts

variable {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ : XSystem S α ι}

/-- **The facts a system offers are its parameters and its environment rules**, read under the
assignment. -/
theorem mem_xFacts_iff {τ : S.Srt} {P : Term S α τ} {v : Val S α ι τ} :
    (⟨τ, P, v⟩ : XFact S α ι) ∈ xFacts rc lv Γ ↔
      (∃ (w : α τ) (t : Val S α ι τ), P = .var w ∧ v = Val.isubst lv t ∧ XItem.pub w t ∈ Γ) ∨
        ∃ (M : Term S α τ) (t : Val S α ι τ), P = M.subst rc ∧ v = Val.isubst lv t ∧
          XItem.know M t ∈ Γ := by
  constructor
  · intro h
    obtain ⟨it, hit, hfact⟩ := List.mem_map.mp h
    cases it with
    | @pub τ' w u =>
      have hf : some (⟨τ', (Term.var w, Val.isubst lv u)⟩ : XFact S α ι) = some ⟨τ, (P, v)⟩ := hfact
      simp only [Option.some.injEq, Sigma.mk.injEq] at hf
      obtain ⟨rfl, h2⟩ := hf
      obtain ⟨hP, hu⟩ := Prod.ext_iff.mp (eq_of_heq h2)
      exact Or.inl ⟨w, u, hP.symm, hu.symm, hit⟩
    | @know τ' N u =>
      have hf : some (⟨τ', (N.subst rc, Val.isubst lv u)⟩ : XFact S α ι) = some ⟨τ, (P, v)⟩ := hfact
      simp only [Option.some.injEq, Sigma.mk.injEq] at hf
      obtain ⟨rfl, h2⟩ := hf
      obtain ⟨hP, hu⟩ := Prod.ext_iff.mp (eq_of_heq h2)
      exact Or.inr ⟨N, u, hP.symm, hu.symm, hit⟩
    | _ => exact absurd hfact (by simp [XItem.fact])
  · rintro (⟨w, t, rfl, rfl, hit⟩ | ⟨M, t, rfl, rfl, hit⟩)
    · exact List.mem_map.mpr ⟨_, hit, rfl⟩
    · exact List.mem_map.mpr ⟨_, hit, rfl⟩

/-- **And with the constraints as well**, which is `⊩_{Φ,𝒞}`. -/
theorem mem_xFactsC_iff {τ : S.Srt} {P : Term S α τ} {v : Val S α ι τ} :
    (⟨τ, P, v⟩ : XFact S α ι) ∈ xFactsC rc lv Γ ↔
      (⟨τ, P, v⟩ : XFact S α ι) ∈ xFacts rc lv Γ ∨
        ∃ (X : α τ) (s : Val S α ι τ), P = rc τ X ∧ v = Val.isubst lv s ∧ XItem.ded X s ∈ Γ := by
  constructor
  · intro h
    obtain ⟨it, hit, hfact⟩ := List.mem_map.mp h
    cases it with
    | @ded τ' X u =>
      have hf : some (⟨τ', (rc τ' X, Val.isubst lv u)⟩ : XFact S α ι) = some ⟨τ, (P, v)⟩ := hfact
      simp only [Option.some.injEq, Sigma.mk.injEq] at hf
      obtain ⟨rfl, h2⟩ := hf
      have hP : rc τ' X = P := congrArg Prod.fst (eq_of_heq h2)
      have hv : Val.isubst lv u = v := congrArg Prod.snd (eq_of_heq h2)
      exact Or.inr ⟨X, u, hP.symm, hv.symm, hit⟩
    | @pub τ' w u => exact Or.inl (List.mem_map.mpr ⟨_, hit, hfact⟩)
    | @know τ' M u => exact Or.inl (List.mem_map.mpr ⟨_, hit, hfact⟩)
    | _ => exact absurd hfact (by simp [XItem.factC, XItem.fact])
  · rintro (h | ⟨X, s, rfl, rfl, hit⟩)
    · exact xFacts_subset_xFactsC rc lv Γ h
    · exact List.mem_map.mpr ⟨_, hit, rfl⟩

end Facts

/-! ## Reading a derivation under the assignment -/

section Inst

variable [Kinds S] {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ : XSystem S α ι}

/-- **A derivation read on the system as written instantiates**: `⊩_{Φ,𝒞}` becomes `⊩_{Φλ,𝒞λ}`. -/
theorem XDed.inst_of_syn (hrc : RcOk rc Γ) :
    ∀ {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}, XDed (xFactsSyn Γ) M t →
      XDed (xFactsC rc lv Γ) (M.subst rc) (Val.isubst lv t) := by
  intro τ M t h
  induction h with
  | @fact τ' M' t' hmem =>
    rcases mem_xFactsSyn_iff.mp hmem with ⟨w, rfl, hit⟩ | hit | ⟨X, rfl, hit⟩
    · rw [Term.subst_var, hrc ⟨τ', w⟩ (List.mem_map.mpr ⟨_, hit, rfl⟩)]
      exact .fact (xFacts_subset_xFactsC rc lv Γ
        (mem_xFacts_iff.mpr (Or.inl ⟨w, t', rfl, rfl, hit⟩)))
    · exact .fact (xFacts_subset_xFactsC rc lv Γ
        (mem_xFacts_iff.mpr (Or.inr ⟨M', t', rfl, rfl, hit⟩)))
    · rw [Term.subst_var]
      exact .fact (mem_xFactsC_iff.mpr (Or.inr ⟨X, t', rfl, rfl, hit⟩))
  | @app τ' f hf hpub Ms ts _ ih =>
    rw [Term.subst_app]
    have hval : Val.isubst lv (fun j => Term.app f hf fun i => ts i j)
        = fun j => Term.app f hf fun i => Val.isubst lv (ts i) j := by
      funext j
      rw [Val.isubst, Term.subst_app]
      rfl
    rw [hval]
    exact .app hf hpub _ _ ih

/-- **When every constraint's recipe deduces its own value from the rules alone, `⊩_{Φλ,𝒞λ}` is
`⊩_{Φλ}`**: each use of a constraint is replaced by that constraint's derivation. -/
theorem XDed.of_factsC (hc : ∀ (τ : S.Srt) (X : α τ) (s : Val S α ι τ), XItem.ded X s ∈ Γ →
      XDed (xFacts rc lv Γ) (rc τ X) (Val.isubst lv s)) :
    ∀ {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}, XDed (xFactsC rc lv Γ) M t →
      XDed (xFacts rc lv Γ) M t := by
  intro τ M t h
  induction h with
  | @fact τ' M' t' hmem =>
    rcases mem_xFactsC_iff.mp hmem with h | ⟨X, s, rfl, rfl, hit⟩
    · exact .fact h
    · exact hc _ X s hit
  | app hf hpub Ms ts _ ih => exact .app hf hpub _ _ ih

end Inst

/-! ## A recipe the designated variable does not occur in -/

section OneSubst

variable [DecidableEq (Sigma α)]

/-- Replacing a variable a term does not mention changes nothing. -/
theorem subst_oneSubst_of_not_mem {τ₀ : S.Srt} {x : α τ₀} {M₀ : Term S α τ₀} {τ : S.Srt}
    {M : Term S α τ} (h : (⟨τ₀, x⟩ : Sigma α) ∉ M.varFinset) : M.subst (oneSubst x M₀) = M := by
  have h1 : M.subst (oneSubst x M₀) = M.subst Term.idSubst :=
    Term.subst_congr fun p hp => oneSubst_of_ne x M₀ p.2 fun hc => h (hc ▸ hp)
  rw [h1, Term.subst_id]

end OneSubst

/-- **An environment rule publishes no parameter**, so removing one leaves the parameters. -/
theorem xPars_eq_of_know (Γ₁ Γ₂ : XSystem S α ι) {τ₀ : S.Srt} (M₀ : Term S α τ₀)
    (t₀ : Val S α ι τ₀) : xPars (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) = xPars (Γ₁ ++ Γ₂) := by
  have h1 : (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂ : XSystem S α ι) = Γ₁ ++ [XItem.know M₀ t₀] ++ Γ₂ := by
    simp
  rw [h1, xPars_append, xPars_append, xPars_append,
    xPars_eq_empty (Γ := [XItem.know M₀ t₀]) fun it hit => by rw [List.mem_singleton.mp hit]; rfl,
    Set.union_empty]

/-- **And it introduces no constraint variable.** -/
theorem xDed_eq_of_know (Γ₁ Γ₂ : XSystem S α ι) {τ₀ : S.Srt} (M₀ : Term S α τ₀)
    (t₀ : Val S α ι τ₀) : xDed (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) = xDed (Γ₁ ++ Γ₂) := by
  have h1 : (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂ : XSystem S α ι) = Γ₁ ++ [XItem.know M₀ t₀] ++ Γ₂ := by
    simp
  have h2 : xDed ([XItem.know M₀ t₀] : XSystem S α ι) = ∅ := by
    ext q
    simp [xDed, XItem.dedVar]
  rw [h1, xDed_append, xDed_append, xDed_append, h2, Set.union_empty]

/-! ## The context a derivation is -/

section Ctx

variable [Kinds S] [DecidableEq (Sigma α)] {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **A derivation, read as a public context over the system's own recipes, with the uses of one
environment rule left open.** `C` is that context: filling its hole `X₀` with the rule's recipe
`M₀` and reading the whole under `λ` gives the derivation's own recipe back, and filling it with any
recipe that deduces the rule's value from the system *without* it gives a derivation there — under
any assignment, which is the point, the three lemmas that use this changing the assignment. -/
theorem exists_ctx_of_xDed {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {M₀ : Term S α τ₀}
    {t₀ : Val S α ι τ₀} {X₀ : α τ₀} (hwf : XSysWF (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂))
    (hstrat : XStrat (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂))
    (hrc : RcOk rc (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂))
    (hX₀ : (⟨τ₀, X₀⟩ : Sigma α) ∉ xVars (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂)) :
    ∀ {τ : S.Srt} {P : Term S α τ} {v : Val S α ι τ},
      XDed (xFacts rc lv (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂)) P v →
      ∃ C : Term S α τ, (C.subst (oneSubst X₀ M₀)).subst rc = P ∧
        (∀ y : α τ, C = Term.var y →
          (⟨τ, y⟩ : Sigma α) = ⟨τ₀, X₀⟩ ∨ (⟨τ, y⟩ : Sigma α) ∈ xPars (Γ₁ ++ Γ₂)) ∧
        RecipeIn (xPars (Γ₁ ++ Γ₂) ∪ xDed (Γ₁ ++ Γ₂) ∪ {(⟨τ₀, X₀⟩ : Sigma α)}) C ∧
        ∀ (rc' : Subst S α α) (N : Term S α τ₀), RcOk rc' (Γ₁ ++ Γ₂) →
          ((⟨τ₀, X₀⟩ : Sigma α) ∈ C.varFinset →
            XDed (xFacts rc' lv (Γ₁ ++ Γ₂)) (N.subst rc') (Val.isubst lv t₀)) →
          XDed (xFacts rc' lv (Γ₁ ++ Γ₂)) ((C.subst (oneSubst X₀ N)).subst rc') v := by
  have hpars : xPars (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) = xPars (Γ₁ ++ Γ₂) :=
    xPars_eq_of_know Γ₁ Γ₂ M₀ t₀
  have hdedeq : xDed (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) = xDed (Γ₁ ++ Γ₂) :=
    xDed_eq_of_know Γ₁ Γ₂ M₀ t₀
  intro τ P v h
  induction h with
  | @fact τ' P' v' hmem =>
    rcases mem_xFacts_iff.mp hmem with ⟨w, t, rfl, rfl, hit⟩ | ⟨M, t, rfl, rfl, hit⟩
    · -- a parameter: the context is the parameter itself, which every well-formed assignment fixes
      have hw : (⟨τ', w⟩ : Sigma α) ∈ xPars (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) :=
        List.mem_map.mpr ⟨_, hit, rfl⟩
      have hne : (⟨τ', w⟩ : Sigma α) ≠ ⟨τ₀, X₀⟩ := fun hc =>
        hX₀ (hc ▸ mem_xVars_of_mem_xIntro
          (Set.mem_biUnion hit (XItem.mem_intro_of_bound rfl)))
      have hit' : XItem.pub w t ∈ Γ₁ ++ Γ₂ := by
        rcases List.mem_append.mp hit with hj | hj
        · exact List.mem_append_left _ hj
        · exact List.mem_append_right _ ((List.mem_cons.mp hj).resolve_left (by simp))
      refine ⟨Term.var w, ?_, fun y hy => ?_, ⟨pubTerm_var w, fun q hq => ?_⟩,
        fun rc' N hrc' _ => ?_⟩
      · rw [Term.subst_var, oneSubst_of_ne X₀ M₀ w hne, Term.subst_var, hrc _ hw]
      · obtain rfl : w = y := by simpa using hy
        exact Or.inr (hpars ▸ hw)
      · obtain rfl : q = ⟨τ', w⟩ := by simpa using hq
        exact Or.inl (Or.inl (hpars ▸ hw))
      · rw [Term.subst_var, oneSubst_of_ne X₀ N w hne, Term.subst_var,
          hrc' _ (List.mem_map.mpr ⟨_, hit', rfl⟩)]
        exact .fact (mem_xFacts_iff.mpr (Or.inl ⟨w, t, rfl, rfl, hit'⟩))
    · -- an environment rule: the designated one leaves the hole, the others their own recipe
      by_cases hdisc : (XItem.know M t : XItem S α ι) = XItem.know M₀ t₀
      · -- the designated rule: the context is the hole, and the two values agree
        have hfact : XItem.fact rc lv (XItem.know M t) = XItem.fact rc lv (XItem.know M₀ t₀) :=
          congrArg _ hdisc
        simp only [XItem.fact, Option.some.injEq, Sigma.mk.injEq] at hfact
        obtain ⟨rfl, hpair⟩ := hfact
        have hP : M.subst rc = M₀.subst rc := congrArg Prod.fst (eq_of_heq hpair)
        have hv : Val.isubst lv t = Val.isubst lv t₀ := congrArg Prod.snd (eq_of_heq hpair)
        refine ⟨Term.var X₀, ?_, fun y hy => ?_, ⟨pubTerm_var X₀, fun q hq => ?_⟩,
          fun rc' N _ hN => ?_⟩
        · rw [Term.subst_var, oneSubst_self]
          exact hP.symm
        · obtain rfl : X₀ = y := by simpa using hy
          exact Or.inl rfl
        · obtain rfl : q = ⟨_, X₀⟩ := by simpa using hq
          exact Or.inr rfl
        · rw [Term.subst_var, oneSubst_self, hv]
          exact hN (by simp)
      · obtain ⟨Δ₁, Δ₂, hdec⟩ := List.append_of_mem hit
        obtain ⟨-, -, hrecipes⟩ := hwf.at_pos hdec
        have hit' : XItem.know M t ∈ Γ₁ ++ Γ₂ := by
          rcases List.mem_append.mp hit with hj | hj
          · exact List.mem_append_left _ hj
          · exact List.mem_append_right _ ((List.mem_cons.mp hj).resolve_left hdisc)
        have hM : M.subst (oneSubst X₀ M₀) = M := subst_oneSubst_of_not_mem fun hc =>
          hX₀ (mem_xVars_of_mem_recipeVars hit (by rw [XItem.recipeVars]; exact hc))
        have hMN : ∀ N : Term S α τ₀, M.subst (oneSubst X₀ N) = M := fun N =>
          subst_oneSubst_of_not_mem fun hc =>
            hX₀ (mem_xVars_of_mem_recipeVars hit (by rw [XItem.recipeVars]; exact hc))
        refine ⟨M, by rw [hM], fun y hy => ?_, ⟨hrecipes.1, fun q hq => ?_⟩,
          fun rc' N _ _ => ?_⟩
        · refine Or.inr (hpars ▸ ?_)
          have hstratM : XRuleOk (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) M t := hstrat _ hit
          exact hstratM.1 y hy
        · rcases hrecipes.2 hq with hq' | hq'
          · refine Or.inl (Or.inl (hpars ▸ ?_))
            rw [hdec, xPars_append]
            exact Or.inl hq'
          · refine Or.inl (Or.inr (hdedeq ▸ ?_))
            rw [hdec, xDed_append]
            exact Or.inl hq'
        · rw [hMN N]
          exact .fact (mem_xFacts_iff.mpr (Or.inr ⟨M, t, rfl, rfl, hit'⟩))
  | @app τ' f hf hpub Ms ts _ ih =>
    choose Cs hCs hCsv hCsr hCs' using ih
    refine ⟨.app f hf Cs, ?_, fun y hy => absurd hy (by simp), ⟨?_, fun q hq => ?_⟩,
      fun rc' N hrc' hN => ?_⟩
    · rw [Term.subst_app, Term.subst_app]
      exact congrArg _ (funext fun i => hCs i)
    · intro g hg
      rcases hg.app_inv with rfl | ⟨i, hi⟩
      · exact hpub
      · exact (hCsr i).1 g hi
    · rw [Term.varFinset_app, Finset.coe_biUnion] at hq
      obtain ⟨i, -, hq⟩ := Set.mem_iUnion₂.mp hq
      exact (hCsr i).2 hq
    · rw [Term.subst_app, Term.subst_app]
      refine .app hf hpub _ _ fun i => hCs' i rc' N hrc' fun hi => hN ?_
      rw [Term.varFinset_app, Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ i, hi⟩

end Ctx

end Procedure
