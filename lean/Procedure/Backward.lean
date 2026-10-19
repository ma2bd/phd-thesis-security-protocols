import Procedure.Inclusion
import Procedure.Pending

/-!
# The backward half at the criterion's own test

`prop:syst_resolus`(2)'s backward half (`sol_of_canonical_sol`, `Procedure/Inclusion.lean`) is
stated at the hypotheses the thesis' proof spends: that the equations of `Ψ`, **instantiated by the
solution's own `λ`**, hold in `Σ'`'s canonical frame `Φ'λ₀'`, which is what `lem:context_equations`
needs to turn `Xθ ⋈_Ψλ Xλ` into `(Xθ)[Φ'λ₀'] =ᴱ (Xλ)[Φ'λ₀']`. The criterion's clause (2) tests the
equations instantiated by the **canonical** `λ₀` — that is what makes it decidable — and the two
readings differ at every unresolved variable: `Ψ = {w₃ ⋈ h(X)}`, `Σ' ∋ w₃ ▷ h(x)` with `X ▷? x`, and
`Xλ = w₁`, `w₁ ▷ a` give `h(c) ≠ᴱ h(a)` in the canonical frame while the canonical instance
passes (`PLAN-CH4.md`, finding 165). So the half as the thesis proves it, and as it was assembled,
cannot be read off the test.

What the test does give, by replacement and substitution alone, is the equations under `λ` in the
frame of **`λ` read as a solution of `Σ'`** (`csRead W Γ' rc`): replacing each canonical constant by
the recipe `λ` gives its variable, and evaluating the parameters, turns `(Mλ₀)[Φ'λ₀']` into
`(Mλ)[Φ'λ_λ]` (`conv_eqn_csRead`). In that frame the link is immediate (`conv_dsubst_of_xLinked`),
and the half is two transports along the existing induction: `λ` read at `Σ'` solves it, its link
being reflexive and the replacement `κ` read in its own frame (`sol_csRead_of_canonical`); and `θ`
read at `Σ'` solves it, the frames of the two readings being `=ᴱ` at every prefix by the link
(`sol_csRead_of_test`). No replacement touches `θ`, and nothing is asked of `λ`'s symbols.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## The computation of the `ded` step, read at the recipe's own variables -/

section Restricted

variable [DecidableEq (Sigma α)] {E : Rules S α}

/-- **The replacement is undone, then read under the other solution** —
`conv_replaceConsts_subst_replaceConsts` with the invariant asked at the recipe's own variables
only, which is where the induction has it: the prefix's frame agrees with the whole system's there
and nowhere else. -/
theorem conv_replaceConsts_subst_replaceConsts_vars
    {g ρ₂ : ∀ f : S.Op, Option (Term S α (S.resSort f))}
    {lv' lv₀' : ∀ υ : S.Srt, α υ → Val S α ι υ} {rc : Subst S α α} (i : ι)
    (hdom : ∀ f : S.Op, ρ₂ f = none → g f = none)
    (harity : ∀ f : S.Op, Replaced ρ₂ f → S.arity f = 0)
    (hcst : ∀ (f : S.Op) (M : Term S α (S.resSort f)), ρ₂ f = some M →
      g f = some ((M.subst rc).subst fun υ z => lv' υ z i)) :
    ∀ {τ : S.Srt} (A : Term S α τ),
      (∀ p ∈ A.varFinset, Conv E (replaceConsts g (lv₀' p.1 p.2 i)) (lv' p.1 p.2 i)) →
      (∀ p ∈ A.varFinset, rc p.1 p.2 = Term.var p.2) →
      Conv E (replaceConsts g (A.subst fun υ z => lv₀' υ z i))
        (((replaceConsts ρ₂ A).subst rc).subst fun υ z => lv' υ z i)
  | _, .var w, hpar, hA => by
    rw [Term.subst_var, replaceConsts_var, Term.subst_var, hA ⟨_, w⟩ (by simp), Term.subst_var]
    exact hpar ⟨_, w⟩ (by simp)
  | _, .app f hf ts, hpar, hA => by
    cases hρ : ρ₂ f with
    | none =>
      rw [Term.subst_app, replaceConsts_app_none (hdom f hρ), replaceConsts_app_none hρ,
        Term.subst_app, Term.subst_app]
      refine conv_congr fun k => ?_
      refine conv_replaceConsts_subst_replaceConsts_vars i hdom harity hcst (ts k)
        (fun p hp => hpar p ?_) (fun p hp => hA p ?_) <;>
      · rw [Term.varFinset_app]
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hp⟩
    | some M =>
      have h0 : S.arity f = 0 := harity f (by rw [Replaced, hρ]; simp)
      have hvar : (Term.app f hf ts).varFinset = ∅ := by
        rw [Term.varFinset_app]
        refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
        obtain ⟨k, -, -⟩ := Finset.mem_biUnion.mp hp
        exact (Fin.cast h0 k).elim0
      subst hf
      rw [Term.subst_eq_self_of_eq_var_empty hvar,
        replaceConsts_app_some (hcst f M hρ) rfl, replaceConsts_app_some hρ rfl]
      exact Relation.EqvGen.refl _

end Restricted

/-- **The trivial replacement does nothing.** -/
theorem replaceConsts_none {τ : S.Srt} (t : Term S α τ) :
    replaceConsts (fun _ => none) t = t := by
  induction t with
  | var x => rfl
  | app f hf ts ih =>
    rw [replaceConsts_app_none rfl]
    exact congrArg _ (funext fun i => ih i)

/-! ## The canonical recipes are over the parameters -/

section CanonVars

variable [DecidableEq (Sigma α)]

/-- **The canonical assignment's recipes mention parameters only**, the records' recipes being
substituted as they are read. -/
theorem varFinset_canonFrom_rc {V : Set (Sigma α)} :
    ∀ (Δ : XSystem S α ι) {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ},
      (∀ (τ : S.Srt) (X : α τ), ↑(rc τ X).varFinset ⊆ V) →
        ∀ (τ : S.Srt) (X : α τ), ↑((canonFrom rc lv Δ).1 τ X).varFinset ⊆ V := by
  intro Δ
  induction Δ using List.reverseRecOn with
  | nil => intro rc lv h τ X; exact h τ X
  | append_singleton Δ it ih =>
    intro rc lv h τ X
    rw [canonFrom_append]
    cases it with
    | solSo Z M =>
      by_cases hZ : (⟨τ, X⟩ : Sigma α) = ⟨_, Z⟩
      · obtain ⟨rfl, hz⟩ := Sigma.mk.injEq .. ▸ hZ
        cases eq_of_heq hz
        rw [canonStep_solSo_fst, updT_self]
        intro p hp
        rw [Finset.mem_coe, Term.varFinset_subst, Finset.mem_biUnion] at hp
        obtain ⟨q, -, hq⟩ := hp
        exact ih h q.1 q.2 (Finset.mem_coe.mpr hq)
      · rw [canonStep_rc_of_ne fun p hp => by
          rw [XItem.solvedSo, Option.some.injEq] at hp
          exact fun hc => hZ (by rw [← hc, hp])]
        exact ih h τ X
    | _ => rw [canonStep_rc_of_ne (by simp [XItem.solvedSo])]; exact ih h τ X

variable [Kinds S]

/-- **And so are §4.1.1's.** -/
theorem varFinset_canonFrom_freshConsts_rc {E : Rules S α} {Γ : XSystem S α ι}
    (hc : FreshConsts E Γ) (τ : S.Srt) (X : α τ) :
    ↑((canonFrom hc.rc₀ hc.lv₀ Γ).1 τ X).varFinset ⊆ xPars Γ := by
  refine varFinset_canonFrom_rc Γ (fun υ Y p hp => ?_) τ X
  by_cases hY : (⟨υ, Y⟩ : Sigma α) ∈ xPars Γ
  · rw [hc.rc₀_of_mem hY, Finset.mem_coe, Term.varFinset_var, Finset.mem_singleton] at hp
    exact hp ▸ hY
  · rw [hc.rc₀_of_not_mem hY, Finset.mem_coe, varFinset_constTerm] at hp
    exact absurd hp (Finset.notMem_empty _)

end CanonVars

/-! ## The transport, at the other system -/

section Aux

variable [DecidableEq (Sigma α)]

/-- A constraint's variable is not a parameter of a well-formed system. -/
theorem not_mem_csPars_of_ded {Γ₁ Γ₂ : CSystem S α ι} {υ : S.Srt} {z : α υ}
    (hwf : SysWF (Γ₁ ++ Item.ded z :: Γ₂)) :
    (⟨υ, z⟩ : Sigma α) ∉ csPars (Γ₁ ++ Item.ded z :: Γ₂) :=
  hwf.csDed_not_csPars _ (List.mem_map.mpr ⟨Item.ded z,
    List.mem_append_right _ (List.mem_cons_self ..), rfl⟩)

/-- **A recipe over the parameters and the fresh binders evaluates in the frame as it does under
its first-order solution**: the frame is that solution at the parameters, and both leave a binder
alone. -/
theorem xEval_ofCSystem_of_vars {Γ' : CSystem S α ι} {θ : Subst S α α} (hwf' : SysWF Γ')
    {τ : S.Srt} {M : Term S α τ}
    (hM : ∀ p ∈ M.varFinset, p ∈ csPars Γ' ∨ p ∉ csBound Γ') :
    xEval (ofCSystem Γ') (fo θ Γ') M = dsubst (fo θ Γ') M := by
  funext i
  refine subst_congr_of_vars fun υ y hy => ?_
  rcases hM ⟨υ, y⟩ hy with h | h
  · exact congrFun (xFrame_ofCSystem hwf' h) i
  · have h1 : xFrame (ofCSystem Γ') (fo θ Γ') υ y = fun _ => .var y :=
      xFrame_eq_var (by
        rw [xFrameDom_ofCSystem, xPars_ofCSystem]
        exact fun hc => h (csPars_subset_csBound _ hc))
    have h2 : fo θ Γ' υ y = fun _ => .var y := by
      have := fo_append_of_not_mem (θ := θ) (Γ := []) h
      rwa [List.nil_append, fo_nil] at this
    rw [congrFun h1 i, congrFun h2 i]

/-- **The frame of a prefix agrees with the whole system's** at a recipe whose variables are
parameters of the prefix or names the system binds nowhere — `dsubst_fo_prefix` without the
recipe's publicity, which the frame never reads. -/
theorem dsubst_fo_prefix_vars {θ : Subst S α α} {Γ₁ Γ₂ : CSystem S α ι} (hwf : SysWF (Γ₁ ++ Γ₂))
    {τ : S.Srt} {M : Term S α τ}
    (hM : ∀ p ∈ M.varFinset, p ∈ csPars Γ₁ ∨ p ∉ csBound (Γ₁ ++ Γ₂)) (i : ι) :
    dsubst (fo θ (Γ₁ ++ Γ₂)) M i = dsubst (fo θ Γ₁) M i :=
  subst_congr_of_vars fun ν y hy => by
    refine congrFun (fo_append_of_not_mem (θ := θ) ?_) i
    rcases hM ⟨ν, y⟩ hy with h | h
    · exact not_mem_csBound_of_sysWF hwf _ (csPars_subset_csBound Γ₁ h)
    · exact fun hc => h (by rw [csBound_append]; exact Or.inr hc)

/-- **`conv_dsubst_of_xLinked_prefix` at recipes read by their variables**: a solution's `θ` and
its `λ` evaluate alike in the prefix's frame, when the frame validates the equations and the two
recipes mention parameters of the prefix or names the system binds nowhere. -/
theorem conv_dsubst_of_xLinked_prefix_vars {E : Rules S α} {Γ : XSystem S α ι}
    {rc θ θ₀' : Subst S α α} {V : Set (Sigma α)} {Γ₁ Γ₂ : CSystem S α ι}
    (hwf' : SysWF (Γ₁ ++ Γ₂))
    (hfresh : ∀ Zs ∈ xBinders (xSubstSo rc Γ),
      FrameFresh (ofCSystem (Γ₁ ++ Γ₂)) (fo θ₀' (Γ₁ ++ Γ₂)) Zs)
    (hvalid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (M N : Term S α υ),
      XItem.eqn Zs M N ∈ xSubstSo rc Γ →
        Val.Eqv E (xEval (ofCSystem (Γ₁ ++ Γ₂)) (fo θ₀' (Γ₁ ++ Γ₂)) M)
          (xEval (ofCSystem (Γ₁ ++ Γ₂)) (fo θ₀' (Γ₁ ++ Γ₂)) N))
    (hlinked : XLinked V θ rc Γ) {p : Sigma α} (hp : p ∈ V)
    (hθ : ∀ q ∈ (θ p.1 p.2).varFinset, q ∈ csPars Γ₁ ∨ q ∉ csBound (Γ₁ ++ Γ₂))
    (hrc : ∀ q ∈ (rc p.1 p.2).varFinset, q ∈ csPars Γ₁ ∨ q ∉ csBound (Γ₁ ++ Γ₂)) (i : ι) :
    Conv E ((θ p.1 p.2).subst fun ν y => fo θ₀' Γ₁ ν y i)
      ((rc p.1 p.2).subst fun ν y => fo θ₀' Γ₁ ν y i) := by
  have hmono : csPars Γ₁ ⊆ csPars (Γ₁ ++ Γ₂) := by
    rw [csPars_append]; exact Set.subset_union_left
  have h := conv_xEval_of_xLinked (E := E) (Δ := ofCSystem (Γ₁ ++ Γ₂))
    (lv := fo θ₀' (Γ₁ ++ Γ₂)) (by rw [xFrameDom_ofCSystem]) hfresh hvalid hlinked hp i
  rw [xEval_ofCSystem_of_vars hwf' (fun q hq => (hθ q hq).imp_left fun h => hmono h),
    xEval_ofCSystem_of_vars hwf' (fun q hq => (hrc q hq).imp_left fun h => hmono h),
    dsubst_fo_prefix_vars hwf' hθ, dsubst_fo_prefix_vars hwf' hrc] at h
  exact h

variable [Kinds S]

/-- The variables of an equation's recipes are second-order variables of a well-formed system
whose kinds are separated. -/
theorem mem_xSoVars_of_eqn {Γ : XSystem S α ι} (hwf : XSysWF Γ)
    (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ)
    {Zs : List (Sigma α)} {τ : S.Srt} {M N : Term S α τ}
    (hit : (XItem.eqn Zs M N : XItem S α ι) ∈ Γ) {p : Sigma α}
    (hp : p ∈ M.varFinset ∨ p ∈ N.varFinset) : p ∈ xSoVars Γ := by
  have hrec : p ∈ XItem.recipeVars (XItem.eqn Zs M N : XItem S α ι) :=
    hp.imp (fun h => Finset.mem_coe.mpr h) fun h => Finset.mem_coe.mpr h
  refine ⟨Or.inr (Or.inr ⟨_, hit, hrec⟩), fun hv => hsep p hv ?_⟩
  by_cases hpZ : p ∈ Zs
  · exact mem_xIntro_of_mem hit hpZ
  · have hfree : p ∈ eqnFree Zs M N := ⟨hrec, hpZ⟩
    rcases eqnFree_subset_xKeep hwf hit hfree with h | h
    · exact xBound_subset_xIntro Γ (xPars_subset_xBound Γ h)
    · exact xBound_subset_xIntro Γ (xDed_subset_xBound Γ h)

end Aux

section Eqs

variable [Kinds S] [DecidableEq (Sigma α)] {E : Rules S α} {Γ' : CSystem S α ι}

/-- **The equalities of a system hold under a substitution**: what a solution asks of its `eq`
items, and all the transport below reads of the one it starts from. -/
def EqsOk (E : Rules S α) (Γ : CSystem S α ι) (θ : Subst S α α) : Prop :=
  ∀ (Γ₁ Γ₂ : CSystem S α ι) (υ : S.Srt) (u v : Val S α ι υ), Γ = Γ₁ ++ Item.eq u v :: Γ₂ →
    Val.Eqv E (Val.isubst (fo θ Γ₁) u) (Val.isubst (fo θ Γ₁) v)

theorem EqsOk.of_sol {θ : Subst S α α} (h : Sol E Γ' θ) : EqsOk E Γ' θ := by
  intro Γ₁ Γ₂ υ u v hdec
  have hsol := Sol_of_append (Γ := Γ₁ ++ [Item.eq u v]) (Δ := Γ₂)
    (by rw [List.append_assoc, List.singleton_append, ← hdec]; exact h)
  exact (Sol_snoc.mp hsol).2

variable [∀ υ : S.Srt, Infinite (α υ)]

/-- **A positive system's solutions survive a replacement of free constants** —
`sol_of_conv_replaceConsts_of_positive` reading only the equalities of the solution it starts
from, since those are all it uses: the recipes' legality is `θ`'s own. -/
theorem sol_of_eqs_of_positive
    {g : ∀ f : S.Op, Option (Term S α (S.resSort f))} {θ θ₀ : Subst S α α}
    (hfree : ∀ f, Replaced g f → FreeSem E f) :
    ∀ Γ : CSystem S α ι, PositiveSys Γ → EqsOk E Γ θ₀ →
      (∀ (Γ₁ Γ₂ : CSystem S α ι) (υ : S.Srt) (z : α υ), Γ = Γ₁ ++ Item.ded z :: Γ₂ →
        Recipe Γ₁ (θ υ z)) →
      (∀ Γ₁ Γ₂ : CSystem S α ι, Γ = Γ₁ ++ Γ₂ → ∀ (υ : S.Srt) (z : α υ) (i : ι),
        Conv E (fo θ Γ₁ υ z i) (replaceConsts g (fo θ₀ Γ₁ υ z i))) →
      (∀ (υ : S.Srt) (u v : Val S α ι υ), Item.eq u v ∈ Γ → ∀ i : ι,
        ¬ OccursAny (Replaced g) (u i) ∧ ¬ OccursAny (Replaced g) (v i)) →
      Sol E Γ θ := by
  intro Γ
  induction Γ using List.reverseRecOn with
  | nil => intro _ _ _ _ _; simp
  | append_singleton Γ it ih =>
    intro hpos heqs hrec heqv hocc
    have hval : ∀ {υ : S.Srt} (u : Val S α ι υ) (i : ι), ¬ OccursAny (Replaced g) (u i) →
        Conv E (Val.isubst (fo θ Γ) u i)
          (replaceConsts g (Val.isubst (fo θ₀ Γ) u i)) := by
      intro υ u i hu
      change Conv E ((u i).subst fun ν z => fo θ Γ ν z i)
        (replaceConsts g ((u i).subst fun ν z => fo θ₀ Γ ν z i))
      rw [replaceConsts_subst hu]
      exact conv_subst_congr fun q _ => heqv Γ [it] rfl q.1 q.2 i
    refine Sol_snoc.mpr ⟨ih (fun jt hjt => hpos jt (List.mem_append_left _ hjt))
      (fun Γ₁ Γ₂ υ u v hdec => heqs Γ₁ (Γ₂ ++ [it]) υ u v (by rw [hdec]; simp))
      (fun Γ₁ Γ₂ υ z hdec => hrec Γ₁ (Γ₂ ++ [it]) υ z (by rw [hdec]; simp))
      (fun Γ₁ Γ₂ hdec => heqv Γ₁ (Γ₂ ++ [it]) (by rw [hdec]; simp))
      (fun υ u v hmem => hocc υ u v (List.mem_append_left _ hmem)), ?_⟩
    cases it with
    | pub w t => exact trivial
    | ded z => exact hrec Γ [] _ z rfl
    | eq u v =>
      intro i
      obtain ⟨hu, hv⟩ :=
        hocc _ u v (List.mem_append_right _ (List.mem_cons_self ..)) i
      refine Relation.EqvGen.trans _ _ _ (hval u i hu) ?_
      refine Relation.EqvGen.trans _ _ _ (conv_replaceConsts hfree (heqs Γ [] _ u v rfl i)) ?_
      exact Relation.EqvGen.symm _ _ (hval v i hv)
    | neq u v =>
      exact absurd rfl (hpos _ (List.mem_append_right _ (List.mem_cons_self ..)) _ u v)

end Eqs

section Transport

variable [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι]
  {E R : Rules S α} {weak : Bool} {Γ : XSystem S α ι} {Γ' : CSystem S α ι}
  {rc : Subst S α α} {lv : ∀ υ : S.Srt, α υ → Val S α ι υ} {W : ∀ υ : S.Srt, α υ → α υ}

/-- **The frame of `λ` read at `Σ'` is the canonical frame under `κ`, read in `λ`'s own frame.**
This is the backward half's induction run at `λ` itself: the `ded` step is the computation
`conv_replaceConsts_subst_replaceConsts_vars` and nothing else, the link being reflexive. The
assignment's recipes are read at the matching constraints of `Σ'` with the parameters they need
available there and no other name `Σ'` binds — the thesis' arity condition on `λ`, which is all the
frame asks. -/
theorem conv_fo_csRead_kappa (hc : FreshConsts E Γ) (hwf : XSysWF Γ)
    (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ) (hsat : XSatBy E R weak rc lv Γ)
    (hrcOk : RcOk rc Γ) (hwf' : SysWF Γ')
    (hsol₀ : Sol E Γ' (csRead W Γ' (canonFrom hc.rc₀ hc.lv₀ Γ).1))
    (hoccpub : ∀ (υ : S.Srt) (w : α υ) (t : Val S α ι υ), Item.pub w t ∈ Γ' → ∀ i : ι,
      ¬ OccursAny (Replaced hc.backSo) (t i))
    (hrcAt : ∀ (Γ₁ Γ₂ : CSystem S α ι) (υ : S.Srt) (z : α υ),
      Γ' = Γ₁ ++ Item.ded z :: Γ₂ →
        ∀ p ∈ (rc υ (W υ z)).varFinset, p ∈ csPars Γ₁ ∨ p ∉ csBound Γ')
    (hW : ∀ (Γ₁ Γ₂ : CSystem S α ι) (υ : S.Srt) (z : α υ),
      Γ' = Γ₁ ++ Item.ded z :: Γ₂ → (⟨υ, W υ z⟩ : Sigma α) ∈ xSoVars Γ) (i : ι) :
    ∀ Γ₁ Γ₂ : CSystem S α ι, Γ' = Γ₁ ++ Γ₂ → ∀ (υ : S.Srt) (y : α υ),
      Conv E (fo (csRead W Γ' rc) Γ₁ υ y i)
        (replaceConsts (kappa hc rc (fo (csRead W Γ' rc) Γ') i)
          (fo (csRead W Γ' (canonFrom hc.rc₀ hc.lv₀ Γ).1) Γ₁ υ y i)) := by
  intro Γ₁ Γ₂ hdec υ y
  refine conv_fo_replaceConsts Γ₁ (fun υ' w t hmem j hocc => ?_) ?_ υ y i
  · obtain ⟨f, hf, ho⟩ := hocc
    exact hoccpub υ' w t (by rw [hdec]; exact List.mem_append_left _ hmem) j
      ⟨f, (replaced_kappa_iff hc rc _ i).mp hf, ho⟩
  intro Δ₁ Δ₂ υ' z hdec' hC i'
  obtain rfl : i = i' := Subsingleton.elim i i'
  have hdecΓ' : Γ' = Δ₁ ++ Item.ded z :: (Δ₂ ++ Γ₂) := by rw [hdec, hdec']; simp
  have hwfΔ : SysWF (Δ₁ ++ (Item.ded z :: (Δ₂ ++ Γ₂))) := hdecΓ' ▸ hwf'
  have hz : (⟨υ', z⟩ : Sigma α) ∉ csPars Γ' := by
    rw [hdecΓ']
    exact not_mem_csPars_of_ded hwfΔ
  rw [csRead_of_not_mem hz, csRead_of_not_mem hz]
  -- the canonical recipe is legal at the prefix, the canonical read being a solution
  have hrec₀ : Recipe Δ₁ ((canonFrom hc.rc₀ hc.lv₀ Γ).1 υ' (W υ' z)) := by
    have hsol := Sol_of_append (Γ := Δ₁ ++ [Item.ded z]) (Δ := Δ₂ ++ Γ₂)
      (by rw [List.append_assoc, List.singleton_append, ← hdecΓ']; exact hsol₀)
    have h := (Sol_snoc.mp hsol).2
    rwa [ItemOk, csRead_of_not_mem hz] at h
  -- the invariant at a parameter of the recipe, which the prefix has
  have hpar : ∀ p ∈ ((canonFrom hc.rc₀ hc.lv₀ Γ).1 υ' (W υ' z)).varFinset,
      Conv E (replaceConsts (kappa hc rc (fo (csRead W Γ' rc) Γ') i)
        (fo (csRead W Γ' (canonFrom hc.rc₀ hc.lv₀ Γ).1) Δ₁ p.1 p.2 i))
        (fo (csRead W Γ' rc) Γ' p.1 p.2 i) := by
    intro p hp
    have hpΔ : p ∈ csPars Δ₁ := hrec₀.2 (Finset.mem_coe.mpr hp)
    have hfull : fo (csRead W Γ' rc) Γ' p.1 p.2 = fo (csRead W Γ' rc) Δ₁ p.1 p.2 := by
      rw [hdecΓ']
      exact fo_append_of_not_mem (not_mem_csBound_of_sysWF hwfΔ p (csPars_subset_csBound Δ₁ hpΔ))
    rw [congrFun hfull i]
    exact Relation.EqvGen.symm _ _ (hC p.1 p.2 i)
  have hcomp := conv_replaceConsts_subst_replaceConsts_vars (E := E) i
    (fun f hf => kappa_none hc rc _ i hf) (fun f hf => hc.backSo_arity f hf)
    (fun f M hf => kappa_some hc rc _ i hf) ((canonFrom hc.rc₀ hc.lv₀ Γ).1 υ' (W υ' z))
    hpar (fun p hp => hrcOk p (varFinset_canonFrom_freshConsts_rc hc _ _ hp))
  rw [subst_replaceConsts_canonFrom_of_xSatBy hc hwf hsep hsat υ' (W υ' z)
    (hW Δ₁ (Δ₂ ++ Γ₂) υ' z hdecΓ')] at hcomp
  have hpre : ((rc υ' (W υ' z)).subst fun ν y => fo (csRead W Γ' rc) Γ' ν y i)
      = dsubst (fo (csRead W Γ' rc) Δ₁) (rc υ' (W υ' z)) i := by
    have hvars := hrcAt Δ₁ (Δ₂ ++ Γ₂) υ' z hdecΓ'
    rw [hdecΓ'] at hvars ⊢
    exact dsubst_fo_prefix_vars hwfΔ hvars i
  rw [hpre] at hcomp
  exact Relation.EqvGen.symm _ _ hcomp

variable [∀ υ : S.Srt, Infinite (α υ)]

/-- **The equalities of `Σ'` hold under `λ` read at `Σ'`** once they hold under the canonical read:
each value is the canonical one under `κ`, and `=ᴱ` survives the replacement. -/
theorem eqs_csRead_of_canonical (hc : FreshConsts E Γ) (i₀ : ι) (hwf : XSysWF Γ)
    (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ) (hsat : XSatBy E R weak rc lv Γ)
    (hrcOk : RcOk rc Γ) (hwf' : SysWF Γ')
    (hsol₀ : Sol E Γ' (csRead W Γ' (canonFrom hc.rc₀ hc.lv₀ Γ).1))
    (hoccpub : ∀ (υ : S.Srt) (w : α υ) (t : Val S α ι υ), Item.pub w t ∈ Γ' → ∀ i : ι,
      ¬ OccursAny (Replaced hc.backSo) (t i))
    (hocceq : ∀ (υ : S.Srt) (u v : Val S α ι υ), Item.eq u v ∈ Γ' → ∀ i : ι,
      ¬ OccursAny (Replaced hc.backSo) (u i) ∧ ¬ OccursAny (Replaced hc.backSo) (v i))
    (hrcAt : ∀ (Γ₁ Γ₂ : CSystem S α ι) (υ : S.Srt) (z : α υ),
      Γ' = Γ₁ ++ Item.ded z :: Γ₂ →
        ∀ p ∈ (rc υ (W υ z)).varFinset, p ∈ csPars Γ₁ ∨ p ∉ csBound Γ')
    (hW : ∀ (Γ₁ Γ₂ : CSystem S α ι) (υ : S.Srt) (z : α υ),
      Γ' = Γ₁ ++ Item.ded z :: Γ₂ → (⟨υ, W υ z⟩ : Sigma α) ∈ xSoVars Γ) :
    EqsOk E Γ' (csRead W Γ' rc) := by
  intro Γ₁ Γ₂ υ u v hdec i
  obtain rfl : i₀ = i := Subsingleton.elim i₀ i
  have hinv := conv_fo_csRead_kappa hc hwf hsep hsat hrcOk hwf' hsol₀ hoccpub hrcAt hW i₀ Γ₁
    (Item.eq u v :: Γ₂) hdec
  have hmem : Item.eq u v ∈ Γ' := by
    rw [hdec]; exact List.mem_append_right _ (List.mem_cons_self ..)
  have hval : ∀ (w : Val S α ι υ), ¬ OccursAny (Replaced hc.backSo) (w i₀) →
      Conv E (Val.isubst (fo (csRead W Γ' rc) Γ₁) w i₀)
        (replaceConsts (kappa hc rc (fo (csRead W Γ' rc) Γ') i₀)
          (Val.isubst (fo (csRead W Γ' (canonFrom hc.rc₀ hc.lv₀ Γ).1) Γ₁) w i₀)) := by
    intro w hw
    have hw' : ¬ OccursAny (Replaced (kappa hc rc (fo (csRead W Γ' rc) Γ') i₀)) (w i₀) :=
      fun ⟨g, hg, ho⟩ => hw ⟨g, (replaced_kappa_iff hc rc _ i₀).mp hg, ho⟩
    change Conv E ((w i₀).subst fun ν z => fo (csRead W Γ' rc) Γ₁ ν z i₀)
      (replaceConsts _ ((w i₀).subst fun ν z => fo (csRead W Γ' _) Γ₁ ν z i₀))
    rw [replaceConsts_subst hw']
    exact conv_subst_congr fun q _ => hinv q.1 q.2
  obtain ⟨hu, hv⟩ := hocceq υ u v hmem i₀
  refine Relation.EqvGen.trans _ _ _ (hval u hu) ?_
  refine Relation.EqvGen.trans _ _ _ (conv_replaceConsts (fun f hf => kappa_free hc rc _ i₀ hf)
    ((EqsOk.of_sol hsol₀) Γ₁ Γ₂ υ u v hdec i₀)) ?_
  exact Relation.EqvGen.symm _ _ (hval v hv)

/-- **The equations under `λ` hold in the frame of `λ` read at `Σ'`**, from the canonical
instances holding in the canonical frame: the replacement `κ` and the computation above. -/
theorem conv_eqn_csRead (hc : FreshConsts E Γ) (i₀ : ι) (hwf : XSysWF Γ)
    (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ) (hsat : XSatBy E R weak rc lv Γ)
    (hrcOk : RcOk rc Γ) (hwf' : SysWF Γ')
    (hsol₀ : Sol E Γ' (csRead W Γ' (canonFrom hc.rc₀ hc.lv₀ Γ).1))
    (hoccpub : ∀ (υ : S.Srt) (w : α υ) (t : Val S α ι υ), Item.pub w t ∈ Γ' → ∀ i : ι,
      ¬ OccursAny (Replaced hc.backSo) (t i))
    (hrcAt : ∀ (Γ₁ Γ₂ : CSystem S α ι) (υ : S.Srt) (z : α υ),
      Γ' = Γ₁ ++ Item.ded z :: Γ₂ →
        ∀ p ∈ (rc υ (W υ z)).varFinset, p ∈ csPars Γ₁ ∨ p ∉ csBound Γ')
    (hW : ∀ (Γ₁ Γ₂ : CSystem S α ι) (υ : S.Srt) (z : α υ),
      Γ' = Γ₁ ++ Item.ded z :: Γ₂ → (⟨υ, W υ z⟩ : Sigma α) ∈ xSoVars Γ)
    {Zs : List (Sigma α)} {τ : S.Srt} {M N : Term S α τ} (hit : XItem.eqn Zs M N ∈ Γ)
    (hvalid₀ : Val.Eqv E
      (dsubst (fo (csRead W Γ' (canonFrom hc.rc₀ hc.lv₀ Γ).1) Γ')
        (M.subst (canonFrom hc.rc₀ hc.lv₀ Γ).1))
      (dsubst (fo (csRead W Γ' (canonFrom hc.rc₀ hc.lv₀ Γ).1) Γ')
        (N.subst (canonFrom hc.rc₀ hc.lv₀ Γ).1))) :
    Val.Eqv E (dsubst (fo (csRead W Γ' rc) Γ') (M.subst rc))
      (dsubst (fo (csRead W Γ' rc) Γ') (N.subst rc)) := by
  intro i
  obtain rfl : i₀ = i := Subsingleton.elim i₀ i
  have hinv := conv_fo_csRead_kappa hc hwf hsep hsat hrcOk hwf' hsol₀ hoccpub hrcAt hW i₀ Γ' []
    (List.append_nil _).symm
  -- each side: the canonical instance under `κ` is the `λ`-instance
  have hside : ∀ A : Term S α τ, (∀ p ∈ A.varFinset, p ∈ xSoVars Γ) →
      (∀ f, Occurs f A → xOccursOp f Γ) →
      Conv E (replaceConsts (kappa hc rc (fo (csRead W Γ' rc) Γ') i₀)
          (dsubst (fo (csRead W Γ' (canonFrom hc.rc₀ hc.lv₀ Γ).1) Γ')
            (A.subst (canonFrom hc.rc₀ hc.lv₀ Γ).1) i₀))
        (dsubst (fo (csRead W Γ' rc) Γ') (A.subst rc) i₀) := by
    intro A hA hocc
    have h := conv_replaceConsts_subst_replaceConsts_vars (E := E) i₀
      (fun f hf => kappa_none hc rc _ i₀ hf) (fun f hf => hc.backSo_arity f hf)
      (fun f M hf => kappa_some hc rc _ i₀ hf) (A.subst (canonFrom hc.rc₀ hc.lv₀ Γ).1)
      (fun p _ => Relation.EqvGen.symm _ _ (hinv p.1 p.2)) (fun p hp => ?_)
    · have hA' : ¬ OccursAny (Replaced hc.backSo) A := fun ⟨f, hf, ho⟩ =>
        hc.backSo_notIn f hf (hocc f ho)
      have hR : (replaceConsts hc.backSo (A.subst (canonFrom hc.rc₀ hc.lv₀ Γ).1)).subst rc
          = A.subst rc := by
        rw [replaceConsts_subst hA', Term.subst_subst]
        exact Term.subst_congr fun q hq =>
          subst_replaceConsts_canonFrom_of_xSatBy hc hwf hsep hsat q.1 q.2 (hA q hq)
      rw [hR] at h
      exact h
    · rw [Term.varFinset_subst, Finset.mem_biUnion] at hp
      obtain ⟨q, -, hq⟩ := hp
      exact hrcOk p (varFinset_canonFrom_freshConsts_rc hc _ _ (Finset.mem_coe.mpr hq))
  have hM := hside M (fun p hp => mem_xSoVars_of_eqn hwf hsep hit (Or.inl hp))
    (fun f ho => ⟨_, hit, Or.inl ho⟩)
  have hN := hside N (fun p hp => mem_xSoVars_of_eqn hwf hsep hit (Or.inr hp))
    (fun f ho => ⟨_, hit, Or.inr ho⟩)
  refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hM) ?_
  refine Relation.EqvGen.trans _ _ _ ?_ hN
  exact conv_replaceConsts (fun f hf => kappa_free hc rc _ i₀ hf) (hvalid₀ i₀)

/-- **¬(2) ⇒ ¬(1), at the criterion's own test.** The leaf's canonical read solves `Σ'`, and the
canonical instances of the leaf's equations hold in its canonical frame; then every `θ` linked to
an assignment solving the leaf solves `Σ'`, read at `Σ'`. The hypotheses beyond the test are the
thesis' own: the constants fresh for `Σ'`, `θ`'s recipes legal at `Σ'`'s constraints and `λ`'s
needing there only parameters the constraint has (the arities matching), the equations' binders
fresh for `Σ'`, and `λ`'s recipes mentioning no name `Σ'` binds beyond its parameters. -/
theorem sol_csRead_of_test {θ : Subst S α α} {V : Set (Sigma α)}
    (hc : FreshConsts E Γ) (i₀ : ι) (hwf : XSysWF Γ)
    (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ) (hsat : XSatBy E R weak rc lv Γ)
    (hrcOk : RcOk rc Γ)
    (hrcvars : ∀ p ∈ xDed Γ, ∀ q ∈ (rc p.1 p.2).varFinset, q ∈ csPars Γ' ∨ q ∉ csBound Γ')
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → SoAvoids rc Zs)
    (hlinked : XLinked V θ rc Γ)
    (hwf' : SysWF Γ') (hpos : PositiveSys Γ') (hpars : xPars Γ ⊆ csPars Γ')
    (hbind : ∀ Zs ∈ xBinders Γ, ∀ z ∈ Zs, z ∉ csBound Γ')
    (hfresh : ∀ Zs ∈ xBinders (xSubstSo rc Γ),
      FrameFresh (ofCSystem Γ') (fo (csRead W Γ' rc) Γ') Zs)
    (hsol₀ : Sol E Γ' (csRead W Γ' (canonFrom hc.rc₀ hc.lv₀ Γ).1))
    (hvalid₀ : ∀ (Zs : List (Sigma α)) (τ : S.Srt) (M N : Term S α τ),
      XItem.eqn Zs M N ∈ Γ → Val.Eqv E
        (dsubst (fo (csRead W Γ' (canonFrom hc.rc₀ hc.lv₀ Γ).1) Γ')
          (M.subst (canonFrom hc.rc₀ hc.lv₀ Γ).1))
        (dsubst (fo (csRead W Γ' (canonFrom hc.rc₀ hc.lv₀ Γ).1) Γ')
          (N.subst (canonFrom hc.rc₀ hc.lv₀ Γ).1)))
    (hoccpub : ∀ (υ : S.Srt) (w : α υ) (t : Val S α ι υ), Item.pub w t ∈ Γ' → ∀ i : ι,
      ¬ OccursAny (Replaced hc.backSo) (t i))
    (hocceq : ∀ (υ : S.Srt) (u v : Val S α ι υ), Item.eq u v ∈ Γ' → ∀ i : ι,
      ¬ OccursAny (Replaced hc.backSo) (u i) ∧ ¬ OccursAny (Replaced hc.backSo) (v i))
    (hrcAt : ∀ (Γ₁ Γ₂ : CSystem S α ι) (υ : S.Srt) (z : α υ),
      Γ' = Γ₁ ++ Item.ded z :: Γ₂ →
        ∀ p ∈ (rc υ (W υ z)).varFinset, p ∈ csPars Γ₁ ∨ p ∉ csBound Γ')
    (hrecθ : ∀ (Γ₁ Γ₂ : CSystem S α ι) (υ : S.Srt) (z : α υ),
      Γ' = Γ₁ ++ Item.ded z :: Γ₂ → Recipe Γ₁ (θ υ (W υ z)))
    (hW : ∀ (Γ₁ Γ₂ : CSystem S α ι) (υ : S.Srt) (z : α υ),
      Γ' = Γ₁ ++ Item.ded z :: Γ₂ →
        (⟨υ, W υ z⟩ : Sigma α) ∈ xSoVars Γ ∧ (⟨υ, W υ z⟩ : Sigma α) ∈ V) :
    Sol E Γ' (csRead W Γ' θ) := by
  have heqsrc : EqsOk E Γ' (csRead W Γ' rc) :=
    eqs_csRead_of_canonical hc i₀ hwf hsep hsat hrcOk hwf' hsol₀ hoccpub hocceq hrcAt
      fun Γ₁ Γ₂ υ z hdec => (hW Γ₁ Γ₂ υ z hdec).1
  -- the equations under `λ`, in the frame of `λ` read at `Σ'`
  have hvalid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (M N : Term S α υ),
      XItem.eqn Zs M N ∈ xSubstSo rc Γ →
        Val.Eqv E (xEval (ofCSystem Γ') (fo (csRead W Γ' rc) Γ') M)
          (xEval (ofCSystem Γ') (fo (csRead W Γ' rc) Γ') N) := by
    intro Zs υ M N hmem
    obtain ⟨M₀, N₀, hit, rfl, rfl⟩ := exists_eqn_of_mem_xSubstSo hmem
    have hvars : ∀ A : Term S α υ, A = M₀ ∨ A = N₀ →
        ∀ p ∈ (A.subst rc).varFinset, p ∈ csPars Γ' ∨ p ∉ csBound Γ' := by
      intro A hA p hp
      rw [Term.varFinset_subst, Finset.mem_biUnion] at hp
      obtain ⟨q, hq, hpq⟩ := hp
      by_cases hqZ : q ∈ Zs
      · rw [(havoid Zs υ M₀ N₀ hit).1 q hqZ, Term.varFinset_var, Finset.mem_singleton] at hpq
        subst hpq
        exact Or.inr (hbind Zs ⟨υ, M₀, N₀, hit⟩ q hqZ)
      · have hfree : q ∈ eqnFree Zs M₀ N₀ := ⟨by
          rcases hA with rfl | rfl
          · exact Or.inl (Finset.mem_coe.mpr hq)
          · exact Or.inr (Finset.mem_coe.mpr hq), hqZ⟩
        rcases eqnFree_subset_xKeep hwf hit hfree with hqp | hqd
        · rw [hrcOk q hqp, Term.varFinset_var, Finset.mem_singleton] at hpq
          subst hpq
          exact Or.inl (hpars hqp)
        · exact hrcvars q hqd p hpq
    rw [xEval_ofCSystem_of_vars hwf' (hvars M₀ (Or.inl rfl)),
      xEval_ofCSystem_of_vars hwf' (hvars N₀ (Or.inr rfl))]
    exact conv_eqn_csRead hc i₀ hwf hsep hsat hrcOk hwf' hsol₀ hoccpub hrcAt
      (fun Γ₁ Γ₂ υ' z hdec => (hW Γ₁ Γ₂ υ' z hdec).1) hit (hvalid₀ Zs υ M₀ N₀ hit)
  -- the two readings' frames agree, by the link read in `λ`'s frame
  refine sol_of_eqs_of_positive (g := fun _ => none)
    (fun _ hf => absurd hf (by simp [Replaced])) Γ' hpos heqsrc (fun Γ₁ Γ₂ υ z hdec => ?_)
    (fun Γ₁ Γ₂ hdec υ z i => ?_) (fun _ _ _ _ _ => ⟨fun ⟨_, hf, _⟩ => by simp [Replaced] at hf,
      fun ⟨_, hf, _⟩ => by simp [Replaced] at hf⟩)
  · rw [csRead_of_not_mem (by rw [hdec]; exact not_mem_csPars_of_ded (hdec ▸ hwf'))]
    exact hrecθ Γ₁ Γ₂ υ z hdec
  · refine conv_fo_replaceConsts (g := fun _ => none) Γ₁
      (fun _ _ _ _ _ ⟨_, hf, _⟩ => by simp [Replaced] at hf) ?_ υ z i
    intro Δ₁ Δ₂ υ' z' hdec' hC i'
    have hdecΓ' : Γ' = Δ₁ ++ Item.ded z' :: (Δ₂ ++ Γ₂) := by rw [hdec, hdec']; simp
    have hwfΔ : SysWF (Δ₁ ++ (Item.ded z' :: (Δ₂ ++ Γ₂))) := hdecΓ' ▸ hwf'
    have hz : (⟨υ', z'⟩ : Sigma α) ∉ csPars Γ' := by
      rw [hdecΓ']
      exact not_mem_csPars_of_ded hwfΔ
    rw [replaceConsts_none, csRead_of_not_mem hz, csRead_of_not_mem hz]
    have hC' : ∀ (ν : S.Srt) (y : α ν), Conv E (fo (csRead W Γ' θ) Δ₁ ν y i')
        (fo (csRead W Γ' rc) Δ₁ ν y i') := fun ν y => by
      have := hC ν y i'
      rwa [replaceConsts_none] at this
    refine Relation.EqvGen.trans _
      ((θ υ' (W υ' z')).subst fun ν y => fo (csRead W Γ' rc) Δ₁ ν y i') _
      (conv_subst_congr fun p _ => hC' p.1 p.2) ?_
    have hθv : ∀ q ∈ (θ υ' (W υ' z')).varFinset,
        q ∈ csPars Δ₁ ∨ q ∉ csBound (Δ₁ ++ (Item.ded z' :: (Δ₂ ++ Γ₂))) :=
      fun q hq => Or.inl ((hrecθ Δ₁ (Δ₂ ++ Γ₂) υ' z' hdecΓ').2 (Finset.mem_coe.mpr hq))
    have hrcv : ∀ q ∈ (rc υ' (W υ' z')).varFinset,
        q ∈ csPars Δ₁ ∨ q ∉ csBound (Δ₁ ++ (Item.ded z' :: (Δ₂ ++ Γ₂))) := by
      have := hrcAt Δ₁ (Δ₂ ++ Γ₂) υ' z' hdecΓ'
      rwa [hdecΓ'] at this
    exact conv_dsubst_of_xLinked_prefix_vars (E := E) (Γ₁ := Δ₁)
      (Γ₂ := Item.ded z' :: (Δ₂ ++ Γ₂)) hwfΔ (by rw [← hdecΓ']; exact hfresh)
      (by rw [← hdecΓ']; exact hvalid) hlinked (hW Δ₁ (Δ₂ ++ Γ₂) υ' z' hdecΓ').2 hθv hrcv i'

/-- **§4.6's clause (2) at the chapter's level: non-inclusion forces the alternative.** The
backward half read contrapositively. If some `θ` linked to an assignment solving the leaf does
**not** solve `Σ'`, then the test the half spends cannot have held: either the leaf's canonical
read fails to solve `Σ'` — the clause's condition (a) — or one of the leaf's equations fails under
the canonical substitution in that frame, which is its condition (b). Every hypothesis beyond
those two is the half's own, so this says exactly that the clause's alternative is not an extra
assumption but what a failure of inclusion leaves: the thesis reads the witness off a derivation,
and this is the step where the derivation's leaf is turned into one. -/
theorem not_sol_or_exists_eqn_fail {θ : Subst S α α} {V : Set (Sigma α)}
    (hc : FreshConsts E Γ) (i₀ : ι) (hwf : XSysWF Γ)
    (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ) (hsat : XSatBy E R weak rc lv Γ)
    (hrcOk : RcOk rc Γ)
    (hrcvars : ∀ p ∈ xDed Γ, ∀ q ∈ (rc p.1 p.2).varFinset, q ∈ csPars Γ' ∨ q ∉ csBound Γ')
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → SoAvoids rc Zs)
    (hlinked : XLinked V θ rc Γ)
    (hwf' : SysWF Γ') (hpos : PositiveSys Γ') (hpars : xPars Γ ⊆ csPars Γ')
    (hbind : ∀ Zs ∈ xBinders Γ, ∀ z ∈ Zs, z ∉ csBound Γ')
    (hfresh : ∀ Zs ∈ xBinders (xSubstSo rc Γ),
      FrameFresh (ofCSystem Γ') (fo (csRead W Γ' rc) Γ') Zs)
    (hoccpub : ∀ (υ : S.Srt) (w : α υ) (t : Val S α ι υ), Item.pub w t ∈ Γ' → ∀ i : ι,
      ¬ OccursAny (Replaced hc.backSo) (t i))
    (hocceq : ∀ (υ : S.Srt) (u v : Val S α ι υ), Item.eq u v ∈ Γ' → ∀ i : ι,
      ¬ OccursAny (Replaced hc.backSo) (u i) ∧ ¬ OccursAny (Replaced hc.backSo) (v i))
    (hrcAt : ∀ (Γ₁ Γ₂ : CSystem S α ι) (υ : S.Srt) (z : α υ),
      Γ' = Γ₁ ++ Item.ded z :: Γ₂ →
        ∀ p ∈ (rc υ (W υ z)).varFinset, p ∈ csPars Γ₁ ∨ p ∉ csBound Γ')
    (hrecθ : ∀ (Γ₁ Γ₂ : CSystem S α ι) (υ : S.Srt) (z : α υ),
      Γ' = Γ₁ ++ Item.ded z :: Γ₂ → Recipe Γ₁ (θ υ (W υ z)))
    (hW : ∀ (Γ₁ Γ₂ : CSystem S α ι) (υ : S.Srt) (z : α υ),
      Γ' = Γ₁ ++ Item.ded z :: Γ₂ →
        (⟨υ, W υ z⟩ : Sigma α) ∈ xSoVars Γ ∧ (⟨υ, W υ z⟩ : Sigma α) ∈ V)
    (hnot : ¬ Sol E Γ' (csRead W Γ' θ)) :
    ¬ Sol E Γ' (csRead W Γ' (canonFrom hc.rc₀ hc.lv₀ Γ).1) ∨
      ∃ (Zs : List (Sigma α)) (υ : S.Srt) (M N : Term S α υ),
        (XItem.eqn Zs M N : XItem S α ι) ∈ Γ ∧
        ¬ Val.Eqv E
          (dsubst (fo (csRead W Γ' (canonFrom hc.rc₀ hc.lv₀ Γ).1) Γ')
            (M.subst (canonFrom hc.rc₀ hc.lv₀ Γ).1))
          (dsubst (fo (csRead W Γ' (canonFrom hc.rc₀ hc.lv₀ Γ).1) Γ')
            (N.subst (canonFrom hc.rc₀ hc.lv₀ Γ).1)) := by
  by_contra hcon
  rw [not_or, not_not] at hcon
  obtain ⟨hsol₀, hno⟩ := hcon
  refine hnot (sol_csRead_of_test hc i₀ hwf hsep hsat hrcOk hrcvars havoid hlinked hwf' hpos
    hpars hbind hfresh hsol₀ ?_ hoccpub hocceq hrcAt hrecθ hW)
  intro Zs υ M N hmem
  by_contra hfail
  exact hno ⟨Zs, υ, M, N, hmem, hfail⟩

/-- **§4.6's second clause at a derivation.** Put the two halves together: §4.1.1's construction at
the leaf gives the witness — a weak solution of the initial system, its dag at most that of the
system the derivation reaches plus one vertex per variable read, its symbols the system's or the
rules' or public constants — and the hinge gives the clause's **alternative** at that same witness,
either failing to solve `Σ'` or carrying an equation of the leaf that fails in its frame. Nothing
here is the tool's: the derivation is any standard one from the encoding, the signature and the
theory are arbitrary, and the conditions beyond the chapter's on `ℛ` are the ones
`prop:syst_resolus`(2) itself asks of the test and of the pair. -/
theorem small_sol_alternative_of_derivation [Nonempty S.Srt] [Finite ι] [Nonempty ι]
    {R' : Rules S α} {W : ∀ υ : S.Srt, α υ → α υ} {Γ₀ Γ' : CSystem S α ι} {Λ : XSystem S α ι}
    {rc : Subst S α α} {lv : ∀ υ : S.Srt, α υ → Val S α ι υ} {θ : Subst S α α}
    {V : Set (Sigma α)}
    (hclo : R' ⊆ renClosure R) (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs)
    (hRfree : ∀ p ∈ R, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem E f)
    (hW : WFresh W Γ₀) (hwf₀ : SysWF Γ₀)
    (hder : XStdStar R' (ofCSystemW W Γ₀) Λ) (hres : XResolved E R' Λ)
    (hc : FreshConsts E Λ) (i₀ : ι) (hwf : XSysWF Λ)
    (hsep : ∀ p ∈ xValVars Λ, p ∉ xIntro Λ) (hsat : XSatBy E R' weak rc lv Λ)
    (hrcOk : RcOk rc Λ)
    (hrcvars : ∀ p ∈ xDed Λ, ∀ q ∈ (rc p.1 p.2).varFinset, q ∈ csPars Γ' ∨ q ∉ csBound Γ')
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Λ → SoAvoids rc Zs)
    (hlinked : XLinked V θ rc Λ)
    (hwf' : SysWF Γ') (hpos : PositiveSys Γ') (hpars : xPars Λ ⊆ csPars Γ')
    (hbind : ∀ Zs ∈ xBinders Λ, ∀ z ∈ Zs, z ∉ csBound Γ')
    (hfresh : ∀ Zs ∈ xBinders (xSubstSo rc Λ),
      FrameFresh (ofCSystem Γ') (fo (csRead W Γ' rc) Γ') Zs)
    (hoccpub : ∀ (υ : S.Srt) (w : α υ) (t : Val S α ι υ), Item.pub w t ∈ Γ' → ∀ i : ι,
      ¬ OccursAny (Replaced hc.backSo) (t i))
    (hocceq : ∀ (υ : S.Srt) (u v : Val S α ι υ), Item.eq u v ∈ Γ' → ∀ i : ι,
      ¬ OccursAny (Replaced hc.backSo) (u i) ∧ ¬ OccursAny (Replaced hc.backSo) (v i))
    (hrcAt : ∀ (Γ₁ Γ₂ : CSystem S α ι) (υ : S.Srt) (z : α υ),
      Γ' = Γ₁ ++ Item.ded z :: Γ₂ →
        ∀ p ∈ (rc υ (W υ z)).varFinset, p ∈ csPars Γ₁ ∨ p ∉ csBound Γ')
    (hrecθ : ∀ (Γ₁ Γ₂ : CSystem S α ι) (υ : S.Srt) (z : α υ),
      Γ' = Γ₁ ++ Item.ded z :: Γ₂ → Recipe Γ₁ (θ υ (W υ z)))
    (hWdom : ∀ (Γ₁ Γ₂ : CSystem S α ι) (υ : S.Srt) (z : α υ),
      Γ' = Γ₁ ++ Item.ded z :: Γ₂ →
        (⟨υ, W υ z⟩ : Sigma α) ∈ xSoVars Λ ∧ (⟨υ, W υ z⟩ : Sigma α) ∈ V)
    (hnot : ¬ Sol E Γ' (csRead W Γ' θ)) :
    XSatBy E R' true (csRead W Γ₀ (canonFrom hc.rc₀ hc.lv₀ Λ).1)
        (canonFrom hc.rc₀ hc.lv₀ Λ).2 (ofCSystem Γ₀) ∧
      (∀ U : Set (Sigma α), U.Finite → ∀ i : ι,
        (xLvSt (canonFrom hc.rc₀ hc.lv₀ Λ).2 U i).ncard ≤ (xStSys Λ i).ncard + U.ncard) ∧
      (∀ f : S.Op,
        (∃ (υ : S.Srt) (x : α υ) (i : ι), Occurs f ((canonFrom hc.rc₀ hc.lv₀ Λ).2 υ x i)) →
        xValOccursOp f (ofCSystem Γ₀) ∨
        (∃ rule ∈ R, Occurs f rule.lhs ∨ Occurs f rule.rhs) ∨
        (Kinds.Pub f ∧ S.arity f = 0)) ∧
      (¬ Sol E Γ' (csRead W Γ' (canonFrom hc.rc₀ hc.lv₀ Λ).1) ∨
        ∃ (Zs : List (Sigma α)) (υ : S.Srt) (M N : Term S α υ),
          (XItem.eqn Zs M N : XItem S α ι) ∈ Λ ∧
          ¬ Val.Eqv E
            (dsubst (fo (csRead W Γ' (canonFrom hc.rc₀ hc.lv₀ Λ).1) Γ')
              (M.subst (canonFrom hc.rc₀ hc.lv₀ Λ).1))
            (dsubst (fo (csRead W Γ' (canonFrom hc.rc₀ hc.lv₀ Λ).1) Γ')
              (N.subst (canonFrom hc.rc₀ hc.lv₀ Λ).1))) := by
  obtain ⟨-, hsatness, hsym, hbound⟩ :=
    xSatBy_csRead_canonFrom_of_derivation hclo hRE hRfree hW hwf₀ hder hres hc
  exact ⟨hsatness, hbound, hsym,
    not_sol_or_exists_eqn_fail hc i₀ hwf hsep hsat hrcOk hrcvars havoid hlinked hwf' hpos hpars
      hbind hfresh hoccpub hocceq hrcAt hrecθ hWdom hnot⟩

end Transport

end Procedure
