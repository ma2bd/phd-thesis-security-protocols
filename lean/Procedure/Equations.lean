import Procedure.Extended

/-!
# The equations and the frame (§4.1.1)

Two lemmas of §4.1.1 on the congruence `≐_Ψ` the equations of a system generate and on the
interpretation `M[Φλ]` of a recipe in a frame:

* **`lem:subst_equations`** (`XEqv.substSo`): `≐_Ψ` survives a substitution, `M₁ ≐_Ψ M₂` implying
  `M₁λ ≐_{Ψλ} M₂λ`. This is what the rules that resolve a second-order variable will need of the
  equations, as `XSatBy_substSo` is what they need of the assignment.
* **`lem:context_equations`** (`xEval_eqv`): if every equation of `Ψ` is valid in the frame —
  `M[Φ] =_E N[Φ]` — then `≐_Ψ`-equal recipes evaluate to `=ᴱ`-equal values. This is what turns the
  second-order equalities the procedure collects into first-order ones, and it is the heart of the
  soundness invariant of `prop:correction`.

Both rest on one computation (`subst_subst_comm`): a substitution supported in an equation's bound
variables `β` commutes with one that leaves `β` alone. The thesis has this for free — "quitte à
renommer les variables de `β`", and its `[Φ]` substitutes *parameters*, which are not variables at
all. Here it has to be stated, because this encoding has one kind of variable where the thesis has
three (first-order variables, second-order variables and parameters). That is what `SoAvoids` and
`FrameFresh` say, and they are the price of the arity-free encoding on this one point.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## The frame as a substitution

`[Φλ]` of §4.1.1: the substitution sending each parameter to the value its `pub` item gives it.
Outside the parameters it is the identity — the thesis' parameters are constants, so `M[Φλ]`
touches nothing else. -/

section Frame

variable [DecidableEq (Sigma α)] {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- `[Φλ]`. -/
noncomputable def xFrame (Γ : XSystem S α ι) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    ∀ τ : S.Srt, α τ → Val S α ι τ :=
  Γ.foldr (fun it ρ => match it with
    | .pub w t => updSubst ρ w (Val.isubst lv t)
    | _ => ρ) (dsubstVars S α ι)

@[simp] theorem xFrame_nil : xFrame ([] : XSystem S α ι) lv = dsubstVars S α ι := rfl

@[simp] theorem xFrame_cons_pub {τ : S.Srt} (w : α τ) (t : Val S α ι τ) (Γ : XSystem S α ι) :
    xFrame (XItem.pub w t :: Γ) lv = updSubst (xFrame Γ lv) w (Val.isubst lv t) := rfl

/-- Only the `pub` items matter: nothing else publishes a parameter. -/
theorem xFrame_cons_of_par_none {it : XItem S α ι} (h : XItem.par it = none)
    (Γ : XSystem S α ι) : xFrame (it :: Γ) lv = xFrame Γ lv := by
  cases it with
  | pub w t => exact absurd h (by simp [XItem.par])
  | _ => rfl

/-- `M[Φλ]`: the value a recipe computes in the frame. -/
noncomputable def xEval (Γ : XSystem S α ι) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) {τ : S.Srt}
    (M : Term S α τ) : Val S α ι τ := dsubst (xFrame Γ lv) M

/-- The frame in one component, as a substitution on terms. -/
noncomputable def xFrameAt (Γ : XSystem S α ι) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (i : ι) :
    Subst S α α := fun υ y => xFrame Γ lv υ y i

theorem xEval_apply (Γ : XSystem S α ι) {τ : S.Srt} (M : Term S α τ) (i : ι) :
    xEval Γ lv M i = M.subst (xFrameAt Γ lv i) := rfl

/-- The frame leaves a variable that is not a parameter alone. -/
theorem xFrame_eq_var {Γ : XSystem S α ι} {υ : S.Srt} {y : α υ}
    (h : (⟨υ, y⟩ : Sigma α) ∉ xPars Γ) : xFrame Γ lv υ y = fun _ => .var y := by
  induction Γ with
  | nil => rfl
  | cons it Γ ih =>
    have h' : (⟨υ, y⟩ : Sigma α) ∉ xPars Γ := fun hc => h (by
      rw [xPars_cons]
      exact Or.inr hc)
    cases it with
    | @pub τ' w t =>
      have hne : (⟨υ, y⟩ : Sigma α) ≠ ⟨τ', w⟩ := fun hc => h (by
        rw [xPars_cons, xPars_pub]
        exact Or.inl hc)
      rw [xFrame_cons_pub, updSubst_of_ne _ _ _ _ hne]
      exact ih h'
    | _ => rw [xFrame_cons_of_par_none rfl]; exact ih h'

/-- A variable of a frame value is either the variable itself, the frame having left it alone, or
a variable of one of the values the frame publishes. -/
theorem xFrame_mem_varFinset {Γ : XSystem S α ι} {υ : S.Srt} {y : α υ} {i : ι} {p : Sigma α}
    (h : p ∈ (xFrame Γ lv υ y i).varFinset) :
    p = ⟨υ, y⟩ ∨ ∃ (τ : S.Srt) (w : α τ) (t : Val S α ι τ),
      XItem.pub w t ∈ Γ ∧ p ∈ (Val.isubst lv t i).varFinset := by
  induction Γ with
  | nil => exact Or.inl (by simpa [dsubstVars] using h)
  | cons it Γ ih =>
    cases it with
    | @pub τ' w t =>
      rw [xFrame_cons_pub] at h
      by_cases hy : (⟨υ, y⟩ : Sigma α) = ⟨τ', w⟩
      · injection hy with h1 h2
        subst h1
        have h3 : y = w := eq_of_heq h2
        subst h3
        rw [updSubst_self] at h
        exact Or.inr ⟨_, _, t, List.mem_cons_self .., h⟩
      · rw [updSubst_of_ne _ _ _ _ hy] at h
        rcases ih h with h1 | ⟨τ'', w', t', hmem, hp⟩
        exacts [Or.inl h1, Or.inr ⟨τ'', w', t', List.mem_cons_of_mem _ hmem, hp⟩]
    | _ =>
      rw [xFrame_cons_of_par_none rfl] at h
      rcases ih h with h1 | ⟨τ'', w', t', hmem, hp⟩
      exacts [Or.inl h1, Or.inr ⟨τ'', w', t', List.mem_cons_of_mem _ hmem, hp⟩]

end Frame

/-! ## The bound variables of the equations -/

/-- The lists of bound variables the equations of a system use. -/
def xBinders (Γ : XSystem S α ι) : Set (List (Sigma α)) :=
  {Zs | ∃ (τ : S.Srt) (M N : Term S α τ), XItem.eqn Zs M N ∈ Γ}

/-- A substitution avoiding a list of bound variables: it fixes them, and does not introduce
them. This is the thesis' "quitte à renommer les variables de `β`". -/
def SoAvoids [DecidableEq (Sigma α)] (ρ : Subst S α α) (Zs : List (Sigma α)) : Prop :=
  (∀ p ∈ Zs, ρ p.1 p.2 = .var p.2) ∧
    ∀ (υ : S.Srt) (y : α υ), (⟨υ, y⟩ : Sigma α) ∉ Zs → ∀ p ∈ (ρ υ y).varFinset, p ∉ Zs

/-- The bound variables of an equation are fresh for a frame: none of them is a parameter — so the
frame leaves them alone — and none occurs in the values the frame publishes. The thesis has this
from its typing discipline, the bound variables of `Ψ` being second-order and the values of `Φ`
first-order. -/
structure FrameFresh [DecidableEq (Sigma α)] (Γ : XSystem S α ι)
    (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (Zs : List (Sigma α)) : Prop where
  /-- They are not parameters. -/
  not_par : ∀ p ∈ Zs, p ∉ xPars Γ
  /-- And they do not occur in the values the frame publishes. -/
  not_val : ∀ (τ : S.Srt) (w : α τ) (t : Val S α ι τ), XItem.pub w t ∈ Γ →
    ∀ (i : ι), ∀ p ∈ (Val.isubst lv t i).varFinset, p ∉ Zs

/-! ## The computation both lemmas rest on -/

/-- **A substitution supported in `Zs` commutes with one that leaves `Zs` alone.** -/
theorem subst_subst_comm [DecidableEq (Sigma α)] {σ ρ : Subst S α α} {Zs : List (Sigma α)}
    (hσ : ∀ p : Sigma α, p ∉ Zs → σ p.1 p.2 = .var p.2)
    (hρ : ∀ p : Sigma α, p ∈ Zs → ρ p.1 p.2 = .var p.2)
    (hav : ∀ (υ : S.Srt) (y : α υ), (⟨υ, y⟩ : Sigma α) ∉ Zs → ∀ p ∈ (ρ υ y).varFinset, p ∉ Zs)
    {τ : S.Srt} (M : Term S α τ) :
    (M.subst σ).subst ρ = (M.subst ρ).subst fun υ y =>
      if (⟨υ, y⟩ : Sigma α) ∈ Zs then (σ υ y).subst ρ else .var y := by
  have hsub : (fun (υ : S.Srt) (y : α υ) => (σ υ y).subst ρ)
      = fun (υ : S.Srt) (y : α υ) => (ρ υ y).subst fun υ' y' =>
          if (⟨υ', y'⟩ : Sigma α) ∈ Zs then (σ υ' y').subst ρ else .var y' := by
    funext υ y
    by_cases hy : (⟨υ, y⟩ : Sigma α) ∈ Zs
    · rw [hρ ⟨υ, y⟩ hy, Term.subst_var]
      simp only [hy, ite_true]
    · rw [hσ ⟨υ, y⟩ hy, Term.subst_var]
      refine (subst_eq_self_of_varFinset fun p hp => ?_).symm
      simp [hav υ y hy p hp]
  rw [Term.subst_subst, Term.subst_subst, hsub]

/-! ## `lem:subst_equations` -/

/-- **`lem:subst_equations`**: the congruence the equations generate survives a substitution. -/
theorem XEqv.substSo [DecidableEq (Sigma α)] {Γ : XSystem S α ι} {ρ : Subst S α α}
    (hav : ∀ Zs ∈ xBinders Γ, SoAvoids ρ Zs) {τ : S.Srt} {M N : Term S α τ} (h : XEqv Γ M N) :
    XEqv (xSubstSo ρ Γ) (M.subst ρ) (N.subst ρ) := by
  induction h with
  | @step Zs υ M₀ N₀ hit σ hσ =>
    obtain ⟨h1, h2⟩ := hav Zs ⟨υ, M₀, N₀, hit⟩
    have hσ' : ∀ p : Sigma α, p ∉ Zs → σ p.1 p.2 = .var p.2 := fun p hp => hσ p.1 p.2 hp
    rw [subst_subst_comm hσ' h1 h2 M₀, subst_subst_comm hσ' h1 h2 N₀]
    exact .step (List.mem_map.mpr ⟨_, hit, rfl⟩) _ fun υ' y' hy' => by simp [hy']
  | refl M => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | app hf Ms Ns _ ih =>
    simp only [Term.subst_app]
    exact .app hf _ _ ih

/-! ## `lem:context_equations` -/

section Context

variable [DecidableEq (Sigma α)] {E : Rules S α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **`lem:context_equations`**: equations valid in the frame turn `≐_Ψ` into `=ᴱ`. -/
theorem xEval_eqv {Γ Δ : XSystem S α ι} (hfresh : ∀ Zs ∈ xBinders Δ, FrameFresh Γ lv Zs)
    (hvalid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (M N : Term S α υ), XItem.eqn Zs M N ∈ Δ →
      Val.Eqv E (xEval Γ lv M) (xEval Γ lv N))
    {τ : S.Srt} {M N : Term S α τ} (h : XEqv Δ M N) :
    Val.Eqv E (xEval Γ lv M) (xEval Γ lv N) := by
  induction h with
  | @step Zs υ M₀ N₀ hit σ hσ =>
    have hfr := hfresh Zs ⟨υ, M₀, N₀, hit⟩
    have hσ' : ∀ p : Sigma α, p ∉ Zs → σ p.1 p.2 = .var p.2 := fun p hp => hσ p.1 p.2 hp
    intro i
    have hρ : ∀ p : Sigma α, p ∈ Zs → xFrameAt Γ lv i p.1 p.2 = .var p.2 := fun p hp => by
      have := xFrame_eq_var (lv := lv) (hfr.not_par p hp)
      exact congrFun this i
    have hav : ∀ (υ' : S.Srt) (y : α υ'), (⟨υ', y⟩ : Sigma α) ∉ Zs →
        ∀ p ∈ (xFrameAt Γ lv i υ' y).varFinset, p ∉ Zs := by
      intro υ' y hy p hp
      rcases xFrame_mem_varFinset (lv := lv) hp with rfl | ⟨τ', w, t, hmem, hpt⟩
      · exact hy
      · exact hfr.not_val τ' w t hmem i p hpt
    rw [xEval_apply, xEval_apply, subst_subst_comm hσ' hρ hav M₀,
      subst_subst_comm hσ' hρ hav N₀]
    exact conv_subst (hvalid Zs υ M₀ N₀ hit i) _
  | refl M => exact Val.Eqv.refl _
  | symm _ ih => exact Val.Eqv.symm ih
  | trans _ _ ih₁ ih₂ => exact Val.Eqv.trans ih₁ ih₂
  | app hf Ms Ns _ ih => exact fun i => conv_congr fun k => ih k i

end Context

end Procedure
