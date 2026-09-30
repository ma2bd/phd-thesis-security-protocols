import Procedure.Witness
import Procedure.SoUnif
import Procedure.Survive

/-!
# §4.4's `Discard`: the assignment rebuilt

`Discard` replaces an environment rule `M₀ ⊩ t₀` by the equation `N ≐ M₀` between its recipe and a
more general one that deduces the same value without it. The assignment cannot stay: a constraint's
recipe may have used the rule, and the rule is gone. The thesis rebuilds it with Lemma 4.18 — read
the constraints as a system of second-order equations `Xᵢ =? Cᵢ[M₁,…,M_m,M₀]`, where the `Cᵢ` are
the public contexts the derivations are, and replace `M₀` by `N` in the right-hand sides.

This file carries that out. `Procedure/Witness.lean` supplies the contexts, with the uses of the
discarded rule left open at a fresh variable `X₀`; this file builds the system, checks Lemma 4.18's
two hypotheses, and reads its conclusions back as `θ, λ' ⊨ Σ'`.

Everything here is the **strong** semantics (`weak = false`): §4.4 is written on `⊨`, and the
weak one — which allows a constraint to be met up to `=ᴱ` — would make the collapse of `⊩_{Φλ,𝒞λ}`
into `⊩_{Φλ}` an `=ᴱ`-approximation instead of an equality.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## What a constraint contributes -/

/-- The variables the constraints introduce, as a list. -/
def xDedList (Γ : XSystem S α ι) : List (Sigma α) := Γ.filterMap XItem.dedVar

theorem mem_xDedList {Γ : XSystem S α ι} {p : Sigma α} : p ∈ xDedList Γ ↔ p ∈ xDed Γ := by
  rw [xDedList, List.mem_filterMap]
  exact ⟨fun ⟨it, hit, hd⟩ => List.mem_map.mpr ⟨it, hit, hd⟩,
    fun h => by obtain ⟨it, hit, hd⟩ := List.mem_map.mp h; exact ⟨it, hit, hd⟩⟩

section Utils

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {weak : Bool}
  {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **A well-formed system has one constraint per variable.** -/
theorem eq_of_ded_mem {Γ : XSystem S α ι} (hwf : XSysWF Γ) {τ : S.Srt} {x : α τ}
    {s₀ s₁ : Val S α ι τ} (h₀ : XItem.ded x s₀ ∈ Γ) (h₁ : XItem.ded x s₁ ∈ Γ) : s₀ = s₁ := by
  obtain ⟨Δ₁, Δ₂, rfl⟩ := List.append_of_mem h₀
  obtain ⟨hA, hB⟩ := not_mem_xDed_of_dedVar (it := XItem.ded x s₀) hwf rfl
  rcases List.mem_append.mp h₁ with hj | hj
  · have h2 : (⟨τ, x⟩ : Sigma α) ∈ xDed Δ₁ := List.mem_map.mpr ⟨_, hj, rfl⟩
    exact absurd h2 hA
  · rcases List.mem_cons.mp hj with heq | hj
    · exact (by simpa using heq : s₁ = s₀).symm
    · have h2 : (⟨τ, x⟩ : Sigma α) ∈ xDed Δ₂ := List.mem_map.mpr ⟨_, hj, rfl⟩
      exact absurd h2 hB

/-- **Every constraint's condition, read in the whole system.** -/
theorem xDed_of_xSatBy {Γ : XSystem S α ι} (hsat : XSatBy E R false rc lv Γ) {τ : S.Srt} {x : α τ}
    {s : Val S α ι τ} (hit : XItem.ded x s ∈ Γ) :
    XDed (xFacts rc lv Γ) (rc τ x) (Val.isubst lv s) := by
  obtain ⟨Δ₁, Δ₂, hdec⟩ := List.append_of_mem hit
  exact (hsat.ok_of_eq hdec).2

/-- **A well-formed system records each variable once.** -/
theorem eq_of_solSo_mem {Γ : XSystem S α ι} (hwf : XSysWF Γ) {τ : S.Srt} {x : α τ}
    {M₁ M₂ : Term S α τ} (h₁ : XItem.solSo x M₁ ∈ Γ) (h₂ : XItem.solSo x M₂ ∈ Γ) : M₁ = M₂ := by
  have heq := eq_of_bound_eq hwf h₁ h₂ (p := (⟨τ, x⟩ : Sigma α)) rfl rfl
  simpa using heq

/-- **And a variable it constrains is not one it has resolved.** -/
theorem not_solSo_of_ded_mem {Γ : XSystem S α ι} (hwf : XSysWF Γ) {τ : S.Srt} {x : α τ}
    {s : Val S α ι τ} {M : Term S α τ} (hd : XItem.ded x s ∈ Γ) : XItem.solSo x M ∉ Γ := by
  intro hc
  have heq := eq_of_bound_eq hwf hd hc (p := (⟨τ, x⟩ : Sigma α)) rfl rfl
  exact absurd heq (by simp)

/-- **Nor one it publishes.** -/
theorem not_solSo_of_pub_mem {Γ : XSystem S α ι} (hwf : XSysWF Γ) {τ : S.Srt} {w : α τ}
    {t : Val S α ι τ} {M : Term S α τ} (hp : XItem.pub w t ∈ Γ) : XItem.solSo w M ∉ Γ := by
  intro hc
  have heq := eq_of_bound_eq hwf hp hc (p := (⟨τ, w⟩ : Sigma α)) rfl rfl
  exact absurd heq (by simp)

/-- **A well-formed system introduces each variable once**: two of its items that introduce the
same variable are the same item. This is the `intro` reading of `eq_of_bound_eq`, which the
equations need — they introduce the variables they bind without binding them. -/
theorem eq_of_intro_mem {Γ : XSystem S α ι} (hwf : XSysWF Γ) {it jt : XItem S α ι} {p : Sigma α}
    (hit : it ∈ Γ) (hjt : jt ∈ Γ) (hi : p ∈ XItem.intro it) (hj : p ∈ XItem.intro jt) :
    it = jt := by
  obtain ⟨Δ₁, Δ₂, hdec⟩ := List.append_of_mem hit
  obtain ⟨h1, h2⟩ := not_mem_xIntro_of_intro (hdec ▸ hwf) hi
  rcases List.mem_append.mp (hdec ▸ hjt) with hj' | hj'
  · exact absurd (mem_xIntro_of_mem hj' hj) h1
  · rcases List.mem_cons.mp hj' with heq | hj'
    · exact heq.symm
    · exact absurd (mem_xIntro_of_mem hj' hj) h2

/-- **A parameter is not a variable the system has resolved.** -/
theorem not_solSo_of_mem_xPars {Γ : XSystem S α ι} (hwf : XSysWF Γ) {τ : S.Srt} {x : α τ}
    (hq : (⟨τ, x⟩ : Sigma α) ∈ xPars Γ) {M : Term S α τ} : XItem.solSo x M ∉ Γ := by
  intro hM
  obtain ⟨it, hit, hpar⟩ := List.mem_map.mp hq
  have hb : XItem.bound it = some (⟨τ, x⟩ : Sigma α) := by
    cases it <;> simp_all [XItem.par, XItem.bound]
  have heq := eq_of_bound_eq hwf hit hM hb (p := (⟨τ, x⟩ : Sigma α)) rfl
  rw [heq] at hpar
  exact absurd hpar (by simp [XItem.par])

/-- **Nor is a variable it constrains.** -/
theorem not_solSo_of_mem_xDed {Γ : XSystem S α ι} (hwf : XSysWF Γ) {τ : S.Srt} {x : α τ}
    (hq : (⟨τ, x⟩ : Sigma α) ∈ xDed Γ) {M : Term S α τ} : XItem.solSo x M ∉ Γ := by
  obtain ⟨it, hit, hd⟩ := List.mem_map.mp hq
  obtain ⟨s, rfl⟩ := exists_val_of_dedVar hd
  exact not_solSo_of_ded_mem hwf hit

/-- **And no recipe of a well-formed system mentions a variable the system has resolved**: a
recipe reads the parameters and the constraints of its own prefix, and an equation's own binders. -/
theorem not_solSo_of_mem_recipeVars {Γ : XSystem S α ι} (hwf : XSysWF Γ) {it : XItem S α ι}
    (hit : it ∈ Γ) {τ : S.Srt} {x : α τ} (hx : (⟨τ, x⟩ : Sigma α) ∈ XItem.recipeVars it)
    {M : Term S α τ} : XItem.solSo x M ∉ Γ := by
  obtain ⟨A, B, hdec⟩ := List.append_of_mem hit
  obtain ⟨-, -, hr⟩ := hwf.at_pos hdec
  have hmonoP : xPars A ⊆ xPars Γ := by
    rw [hdec, xPars_append]
    exact Set.subset_union_left
  have hmonoD : xDed A ⊆ xDed Γ := by
    rw [hdec, xDed_append]
    exact Set.subset_union_left
  have hcase : ∀ q : Sigma α, q ∈ xPars A ∪ xDed A → ∀ P : Term S α q.1,
      XItem.solSo q.2 P ∉ Γ := by
    intro q hq P
    rcases hq with hq | hq
    · exact not_solSo_of_mem_xPars hwf (hmonoP hq)
    · exact not_solSo_of_mem_xDed hwf (hmonoD hq)
  cases it with
  | know M' t => exact hcase _ (hr.2 hx) M
  | solSo Y M' => exact hcase _ (hr.2 hx) M
  | eqn Zs M' N' =>
    rcases hx with hx | hx
    · rcases hr.1.2 hx with h | h
      · exact hcase _ h M
      · intro hM
        exact absurd (eq_of_intro_mem hwf hit hM h
          (XItem.mem_intro_of_bound (p := (⟨τ, x⟩ : Sigma α)) rfl)) (by simp)
    · rcases hr.2.2 hx with h | h
      · exact hcase _ h M
      · intro hM
        exact absurd (eq_of_intro_mem hwf hit hM h
          (XItem.mem_intro_of_bound (p := (⟨τ, x⟩ : Sigma α)) rfl)) (by simp)
  | _ => exact absurd hx (by simp [XItem.recipeVars])

/-- **An assignment that satisfies a system is legal at every constraint variable**: the thesis'
`maxpar(Xλ) ≤ ar(X)`, which is what says `λ` is well formed. -/
theorem maxpar_le_dedLevel_of_xSatBy {Γ : XSystem S α ι} (hwf : XSysWF Γ)
    (hsat : XSatBy E R weak rc lv Γ) {p : Sigma α} (hp : p ∈ xDed Γ) :
    maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p := by
  obtain ⟨τ, x⟩ := p
  obtain ⟨it, hit, hd⟩ := List.mem_map.mp hp
  obtain ⟨s, rfl⟩ := exists_val_of_dedVar hd
  obtain ⟨Δ₁, Δ₂, hdec⟩ := List.append_of_mem hit
  obtain ⟨hleg, -⟩ := hsat.ok_of_eq hdec
  have hXA : (⟨τ, x⟩ : Sigma α) ∉ xDed Δ₁ := (not_mem_xDed_of_dedVar (hdec ▸ hwf) rfl).1
  have hsub : ↑(rc τ x).varFinset ⊆ xPars Δ₁ := hleg.2
  rw [hdec, dedLevel_append_ded hXA]
  refine (subset_xPars_iff_maxpar_le (hsub.trans ?_)).mp hsub
  rw [xPars_append]
  exact Set.subset_union_left

/-- **And its recipes are closed**: every variable they mention is a parameter. -/
theorem varFinset_subset_xPars_of_xSatBy {Γ : XSystem S α ι} (hsat : XSatBy E R weak rc lv Γ)
    {p : Sigma α} (hp : p ∈ xDed Γ) : ↑(rc p.1 p.2).varFinset ⊆ xPars Γ := by
  obtain ⟨τ, x⟩ := p
  obtain ⟨it, hit, hd⟩ := List.mem_map.mp hp
  obtain ⟨s, rfl⟩ := exists_val_of_dedVar hd
  obtain ⟨Δ₁, Δ₂, hdec⟩ := List.append_of_mem hit
  obtain ⟨hleg, -⟩ := hsat.ok_of_eq hdec
  refine hleg.2.trans ?_
  rw [hdec, xPars_append]
  exact Set.subset_union_left

/-- **So they ask for no constraint's arity**: the thesis' `maxar(Xλ) = 0`. -/
theorem maxar_eq_zero_of_xSatBy {Γ : XSystem S α ι} (hwf : XSysWF Γ)
    (hsat : XSatBy E R weak rc lv Γ) {p : Sigma α} (hp : p ∈ xDed Γ) :
    maxar Γ (rc p.1 p.2) = 0 := by
  refine Nat.le_zero.mp (Finset.sup_le fun q hq => ?_)
  exact le_of_eq (dedLevel_eq_zero_of_not_mem
    (hwf.not_mem_xDed (varFinset_subset_xPars_of_xSatBy hsat hp (Finset.mem_coe.mpr hq))))

end Utils

/-! ## The system of equations the constraints are -/

section SoSys

/-- A substitution instance is a variable only where the term already was one. -/
theorem eq_var_of_subst_eq_var {σ : Subst S α α} {τ : S.Srt} {M : Term S α τ} {y : α τ}
    (h : M.subst σ = Term.var y) : ∃ z : α τ, M = Term.var z ∧ σ τ z = Term.var y := by
  cases M with
  | var z => exact ⟨z, rfl, h⟩
  | app f hf ts =>
    rw [Term.subst_app] at h
    exact absurd h (by simp)

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α}
  {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The constraints of a system, read as a system of second-order equations**, with the uses of
one environment rule left open at a variable `X₀` fresh for the system. The assignment solves it;
no right-hand side is a variable the system constrains, because the rules' recipes are not
second-order variables (`XStrat`); each right-hand side is a public term over the parameters, the
constraint variables and the hole; and filling the hole with any recipe that deduces the rule's
value from the other rules gives each constraint's condition back, under whichever assignment
solves the system so filled. -/
theorem exists_soSys_discard {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {M₀ : Term S α τ₀}
    {t₀ : Val S α ι τ₀} {X₀ : α τ₀}
    (hwf : XSysWF (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂))
    (hstrat : XStrat (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂))
    (hrc : RcOk rc (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂))
    (hX₀ : (⟨τ₀, X₀⟩ : Sigma α) ∉ xVars (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂))
    (hsat : XSatBy E R false rc lv (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂)) :
    ∃ U₀ : SoSys S α, U₀.vars = xDedList (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) ∧
      (U₀.substRhs (oneSubst X₀ M₀)).Solves rc ∧
      (∀ p ∈ U₀.vars, ∀ y : α p.1,
        (U₀.substRhs (oneSubst X₀ M₀)).rhs p.1 p.2 = Term.var y →
          (⟨p.1, y⟩ : Sigma α) ∉ U₀.vars) ∧
      (∀ p ∈ U₀.vars, RecipeIn (xPars (Γ₁ ++ Γ₂) ∪ xDed (Γ₁ ++ Γ₂) ∪ {(⟨τ₀, X₀⟩ : Sigma α)})
        (U₀.rhs p.1 p.2)) ∧
      ∀ (τ : S.Srt) (x : α τ) (s : Val S α ι τ),
        XItem.ded x s ∈ (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) →
        ∀ (rc' : Subst S α α) (N : Term S α τ₀), RcOk rc' (Γ₁ ++ Γ₂) →
          ((⟨τ₀, X₀⟩ : Sigma α) ∈ (U₀.rhs τ x).varFinset →
            XDed (xFacts rc' lv (Γ₁ ++ Γ₂)) (N.subst rc') (Val.isubst lv t₀)) →
          XDed (xFacts rc' lv (Γ₁ ++ Γ₂))
            (((U₀.rhs τ x).subst (oneSubst X₀ N)).subst rc') (Val.isubst lv s) := by
  classical
  have hpars : xPars (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) = xPars (Γ₁ ++ Γ₂) :=
    xPars_eq_of_par_none rfl Γ₁ Γ₂
  have hparsub : ∀ q : Sigma α, q ∈ xPars (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) →
      q ∈ xVars (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) := fun q hq =>
    mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xPars_subset_xBound _ hq))
  -- one context per constraint variable, chosen from that constraint's derivation
  have key : ∀ (τ : S.Srt) (x : α τ), ∃ C : Term S α τ,
      (⟨τ, x⟩ : Sigma α) ∈ xDed (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) →
        (C.subst (oneSubst X₀ M₀)).subst rc = rc τ x ∧
        (∀ y : α τ, C = Term.var y →
          (⟨τ, y⟩ : Sigma α) = ⟨τ₀, X₀⟩ ∨ (⟨τ, y⟩ : Sigma α) ∈ xPars (Γ₁ ++ Γ₂)) ∧
        RecipeIn (xPars (Γ₁ ++ Γ₂) ∪ xDed (Γ₁ ++ Γ₂) ∪ {(⟨τ₀, X₀⟩ : Sigma α)}) C ∧
        ∀ s : Val S α ι τ, XItem.ded x s ∈ (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) →
          ∀ (rc' : Subst S α α) (N : Term S α τ₀), RcOk rc' (Γ₁ ++ Γ₂) →
            ((⟨τ₀, X₀⟩ : Sigma α) ∈ C.varFinset →
              XDed (xFacts rc' lv (Γ₁ ++ Γ₂)) (N.subst rc') (Val.isubst lv t₀)) →
            XDed (xFacts rc' lv (Γ₁ ++ Γ₂)) ((C.subst (oneSubst X₀ N)).subst rc')
              (Val.isubst lv s) := by
    intro τ x
    by_cases hx : (⟨τ, x⟩ : Sigma α) ∈ xDed (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂)
    · obtain ⟨it, hit, hd⟩ := List.mem_map.mp hx
      obtain ⟨s, rfl⟩ := exists_val_of_dedVar hd
      obtain ⟨C, hC1, hC2, hC3, hC4⟩ :=
        exists_ctx_of_xDed hwf hstrat hrc hX₀ (xDed_of_xSatBy hsat hit)
      refine ⟨C, fun _ => ⟨hC1, hC2, hC3, fun s' hs' rc' N hrc' hN => ?_⟩⟩
      obtain rfl : s' = s := eq_of_ded_mem hwf hs' hit
      exact hC4 rc' N hrc' hN
    · exact ⟨Term.var x, fun hc => absurd hc hx⟩
  choose Crhs hCrhs using key
  refine ⟨⟨xDedList (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂), Crhs⟩, rfl, fun p hp => ?_, ?_,
    fun p hp => (hCrhs p.1 p.2 (mem_xDedList.mp hp)).2.2.1, ?_⟩
  · exact (hCrhs p.1 p.2 (mem_xDedList.mp hp)).1.symm
  · -- no right-hand side is a variable the system constrains
    rintro ⟨τ, x⟩ hp y hrhs
    obtain ⟨h1, h2, -⟩ := hCrhs τ x (mem_xDedList.mp hp)
    obtain ⟨z, hz, hσ⟩ := eq_var_of_subst_eq_var hrhs
    have hnotded : ∀ q : Sigma α, q ∈ xPars (Γ₁ ++ Γ₂) → q ∉ xDedList
        (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) := fun q hq hc =>
      hwf.not_mem_xDed (hpars ▸ hq) (mem_xDedList.mp hc)
    rcases h2 z hz with heq | hzpar
    · -- the hole: the right-hand side is the discarded rule's recipe, a parameter if a variable
      obtain rfl : τ = τ₀ := congrArg Sigma.fst heq
      have hzX : z = X₀ := by simpa using heq
      rw [hzX, oneSubst_self] at hσ
      have hstrat₀ : XRuleOk (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) M₀ t₀ :=
        hstrat _ (List.mem_append_right _ (List.mem_cons_self ..))
      exact hnotded ⟨_, y⟩ (hpars ▸ hstrat₀.1 y hσ)
    · -- a parameter: it is not the fresh variable, so the right-hand side is that parameter
      have hne : (⟨τ, z⟩ : Sigma α) ≠ ⟨τ₀, X₀⟩ := fun hc => hX₀ (hc ▸ hparsub _ (hpars ▸ hzpar))
      rw [oneSubst_of_ne X₀ M₀ z hne] at hσ
      have hzy : z = y := by simpa using hσ
      exact hnotded ⟨τ, y⟩ (hzy ▸ hzpar)
  · intro τ x s hit rc' N hrc' hN
    exact (hCrhs τ x (List.mem_map.mpr ⟨_, hit, rfl⟩)).2.2.2 s hit rc' N hrc' hN

end SoSys

/-! ## Transferring satisfaction to the new system

The two systems a `Discard` step relates have the same items but for one, and that one publishes
nothing, so a run can be transferred item by item: what reads the assignment is the constraints —
whose conditions have to be given, the frame having lost a rule — and the records, which the new
assignment must read as equations too. Everything else reads only the values.
-/

section Transfer

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α}
  {rc rc' : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **A run transferred to another system under another assignment.** -/
theorem xRunsFrom_transfer {Γ Γ' : XSystem S α ι}
    (hded : ∀ (τ : S.Srt) (X : α τ) (s : Val S α ι τ) (pre tail : XSystem S α ι),
      Γ' = pre ++ tail → XDed (xFacts rc lv Γ) (rc τ X) (Val.isubst lv s) →
      ↑(rc τ X).varFinset ⊆ xPars pre → XItemOk E R false rc' lv Γ' pre (XItem.ded X s))
    (hsolSo : ∀ (τ : S.Srt) (X : α τ) (M : Term S α τ), rc τ X = M.subst rc →
      rc' τ X = M.subst rc') :
    ∀ {Δ pre pre' : XSystem S α ι}, xPars pre = xPars pre' → Γ' = pre' ++ Δ →
      XRunsFrom E R false rc lv Γ pre Δ → XRunsFrom E R false rc' lv Γ' pre' Δ := by
  intro Δ
  induction Δ with
  | nil => intro _ _ _ _ _; exact trivial
  | cons it rest ih =>
    intro pre pre' hpars hsplit h
    refine ⟨?_, ih (pre := pre ++ [it]) (pre' := pre' ++ [it]) (by simp [hpars]) ?_ h.2⟩
    · cases it with
      | ded X s => exact hded _ X s pre' _ hsplit h.1.2 (hpars ▸ h.1.1.2)
      | solSo X M => exact hsolSo _ X M h.1
      | pub w t => exact trivial
      | know M t => exact trivial
      | eqn Zs M M' => exact trivial
      | eq u v => exact h.1
      | neq u v => exact h.1
      | norm t => exact h.1
      | solFo x t => exact h.1
    · rw [hsplit, List.append_assoc]
      rfl

end Transfer

end Procedure
