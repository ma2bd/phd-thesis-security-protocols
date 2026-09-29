import Procedure.Arity
import Procedure.Strat

/-!
# §4.3.3's Proposition 4.19, in the sharp form

`Procedure/Strat.lean` proves Proposition 4.19 in the *positional* reading `XSysWF`: every item
mentions only first-order variables a constraint **earlier in the list** covers. That is what §4.1's
applications need, and it is what chapter 3's regularity condition becomes. The thesis states the
invariant in the pre-order instead: every variable of an environment rule `M ⊩ t` is covered by a
constraint `X ⊩ t'` with **`X ⪯ M`**. For an initial system the two agree — there every recipe *is*
a parameter, so `maxpar(M)` is the position of the item itself — but for a rule `Context-1` derives
they are genuinely different statements, and the sharp one is what §4.3.5 and §4.4 use (see finding
33 of `PLAN-CH4.md`).

This file builds the sharp invariant `XStrat` and proves it preserved along every rule. The tools
are the arity layer of `Procedure/Arity.lean` and the machinery `Procedure/Strat.lean` already has
for rebuilding a system around one item.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## The invariant -/

section Def

variable [DecidableEq (Sigma α)]

/-- `Γ` covers `x` at `p`: some deduction constraint of `Γ`, with variable `p`, asks for a value
mentioning `x`. -/
def XCovers (Γ : XSystem S α ι) (p x : Sigma α) : Prop :=
  ∃ it ∈ Γ, XItem.dedVar it = some p ∧ x ∈ XItem.covered it

/-- **Definition 4.6's condition on one environment rule `M ⊩ t`, in its sharp form**: `M` is not a
second-order variable, and every first-order variable of `t` is covered by a constraint whose
variable `X` satisfies `X ⪯ M` — spelled out, as the thesis spells it out, as `X ∈ var(M)` or
`ar(X) < maxpar(M)`. For a second-order variable the third clause of `⪯` is free, and
`xPrec_of_xRuleOk` reads the condition back as `X ⪯ M`. -/
def XRuleOk (Γ : XSystem S α ι) {τ : S.Srt} (M : Term S α τ) (t : Val S α ι τ) : Prop :=
  (∀ y : α τ, M = Term.var y → (⟨τ, y⟩ : Sigma α) ∈ xPars Γ) ∧
    ∀ x ∈ Val.vars t, ∃ p, XCovers Γ p x ∧
      (p ∈ M.varFinset ∨ dedLevel Γ p < maxpar Γ M)

/-- The condition read on an item: the environment rules are the `pub` and `know` items, the recipe
of a `pub` item being the parameter it publishes. -/
def XItem.StratOk (Γ : XSystem S α ι) : XItem S α ι → Prop
  | .pub (τ := τ) w t => XRuleOk Γ (Term.var w : Term S α τ) t
  | .know M t => XRuleOk Γ M t
  | _ => True

/-- **Proposition 4.19's invariant, sharp**: every environment rule of the system satisfies
Definition 4.6's condition. -/
def XStrat (Γ : XSystem S α ι) : Prop := ∀ it ∈ Γ, XItem.StratOk Γ it

theorem xCovers_of_mem {Γ : XSystem S α ι} {it : XItem S α ι} (hit : it ∈ Γ) {p x : Sigma α}
    (hd : XItem.dedVar it = some p) (hx : x ∈ XItem.covered it) : XCovers Γ p x :=
  ⟨it, hit, hd, hx⟩

/-- A constraint of the system covers the variables it asks for. -/
theorem xCovers_of_mem_ded {Γ : XSystem S α ι} {τ : S.Srt} {X : α τ} {t : Val S α ι τ}
    (hit : XItem.ded X t ∈ Γ) {x : Sigma α} (hx : x ∈ Val.vars t) :
    XCovers Γ (⟨τ, X⟩ : Sigma α) x :=
  xCovers_of_mem hit rfl hx

theorem XCovers.mono {Γ Δ : XSystem S α ι} (h : Γ ⊆ Δ) {p x : Sigma α} (hc : XCovers Γ p x) :
    XCovers Δ p x := by
  obtain ⟨it, hit, hd, hx⟩ := hc
  exact ⟨it, h hit, hd, hx⟩

/-- A covering variable is one the system introduces. -/
theorem mem_xDed_of_xCovers {Γ : XSystem S α ι} {p x : Sigma α} (h : XCovers Γ p x) :
    p ∈ xDed Γ := by
  obtain ⟨it, hit, hd, -⟩ := h
  exact List.mem_map.mpr ⟨it, hit, hd⟩

/-- **The condition read as the pre-order.** A covering variable is not a parameter of a well-formed
system, so the clause `maxpar(X) ≤ maxpar(M)` of Definition 4.7 is free. -/
theorem xPrec_of_xRuleOk [Kinds S] {Γ : XSystem S α ι} (hwf : XSysWF Γ) {τ : S.Srt}
    {M : Term S α τ} {t : Val S α ι τ} (h : XRuleOk Γ M t) {x : Sigma α}
    (hx : x ∈ Val.vars t) :
    ∃ p, XCovers Γ p x ∧ XPrec Γ (Term.var p.2) M := by
  obtain ⟨p, hcov, hp⟩ := h.2 x hx
  refine ⟨p, hcov, ?_⟩
  have hnp : p ∉ xPars Γ := fun hc => hwf.not_mem_xDed hc (mem_xDed_of_xCovers hcov)
  have h0 : parLevel Γ p = 0 := by
    by_contra hc
    exact hnp ((parLevel_pos_iff Γ p).mp (by omega))
  refine ⟨?_, fun q hq => ?_⟩
  · rw [maxpar_var, h0]
    exact Nat.zero_le _
  · rw [Term.varFinset_var, Finset.mem_singleton] at hq
    subst hq
    exact hp

/-- **The condition travels to a system that covers as much and whose levels have not moved.** -/
theorem xRuleOk_mono {Γ Γ' : XSystem S α ι} {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}
    (h : XRuleOk Γ M t) (hpars : xPars Γ ⊆ xPars Γ')
    (hcov : ∀ p x : Sigma α, XCovers Γ p x → XCovers Γ' p x)
    (hded : ∀ p ∈ xDed Γ, dedLevel Γ' p ≤ dedLevel Γ p)
    (hmax : maxpar Γ M ≤ maxpar Γ' M) : XRuleOk Γ' M t := by
  refine ⟨fun y hy => hpars (h.1 y hy), fun x hx => ?_⟩
  obtain ⟨p, hcp, hp⟩ := h.2 x hx
  refine ⟨p, hcov p x hcp, ?_⟩
  rcases hp with hp | hp
  · exact Or.inl hp
  · have h1 := hded p (mem_xDed_of_xCovers hcp)
    exact Or.inr (by omega)

end Def

/-! ## The levels are read off two selectors

`parLevel?` looks only at what each item publishes and `dedLevel?` only at that and at the variable
each item introduces. So a rule that rebuilds the list item by item, keeping those two selectors —
substituting the values, the recipes, or narrowing them — leaves every level, and with it `maxpar`,
`maxar` and the pre-order, exactly as it was. -/

section Transfer

/-- A map that keeps what each item publishes and introduces. -/
theorem forall₂_map_of_selectors {f : XItem S α ι → XItem S α ι}
    (hpar : ∀ it : XItem S α ι, XItem.par (f it) = XItem.par it)
    (hded : ∀ it : XItem S α ι, XItem.dedVar (f it) = XItem.dedVar it) (Γ : XSystem S α ι) :
    List.Forall₂ (fun it jt => XItem.par it = XItem.par jt ∧
      XItem.dedVar it = XItem.dedVar jt) (Γ.map f) Γ :=
  List.forall₂_map_left_iff.mpr (List.forall₂_same.mpr fun it _ => ⟨hpar it, hded it⟩)

variable [DecidableEq (Sigma α)]

theorem parLevel?_forall₂ : ∀ {Γ Δ : XSystem S α ι},
    List.Forall₂ (fun it jt => XItem.par it = XItem.par jt) Γ Δ →
    ∀ p : Sigma α, parLevel? Γ p = parLevel? Δ p
  | [], [], _, _ => rfl
  | it :: Γ, jt :: Δ, h, p => by
    obtain ⟨hpar, hrest⟩ := List.forall₂_cons.mp h
    rw [parLevel?, parLevel?, hpar]
    cases XItem.par jt with
    | none => exact parLevel?_forall₂ hrest p
    | some q => by_cases hq : q = p <;> simp [hq, parLevel?_forall₂ hrest p]

theorem dedLevel?_forall₂ : ∀ {Γ Δ : XSystem S α ι},
    List.Forall₂ (fun it jt => XItem.par it = XItem.par jt ∧
      XItem.dedVar it = XItem.dedVar jt) Γ Δ →
    ∀ p : Sigma α, dedLevel? Γ p = dedLevel? Δ p
  | [], [], _, _ => rfl
  | it :: Γ, jt :: Δ, h, p => by
    obtain ⟨⟨hpar, hded⟩, hrest⟩ := List.forall₂_cons.mp h
    rw [dedLevel?, dedLevel?, hpar, hded]
    by_cases hq : XItem.dedVar jt = some p
    · simp [hq]
    · cases XItem.par jt with
      | none => simp [hq, dedLevel?_forall₂ hrest p]
      | some q => simp [hq, dedLevel?_forall₂ hrest p]

theorem parLevel_forall₂ {Γ Δ : XSystem S α ι}
    (h : List.Forall₂ (fun it jt => XItem.par it = XItem.par jt) Γ Δ) (p : Sigma α) :
    parLevel Γ p = parLevel Δ p := by
  rw [parLevel, parLevel, parLevel?_forall₂ h p]

theorem dedLevel_forall₂ {Γ Δ : XSystem S α ι}
    (h : List.Forall₂ (fun it jt => XItem.par it = XItem.par jt ∧
      XItem.dedVar it = XItem.dedVar jt) Γ Δ) (p : Sigma α) :
    dedLevel Γ p = dedLevel Δ p := by
  rw [dedLevel, dedLevel, dedLevel?_forall₂ h p]

theorem maxpar_forall₂ {Γ Δ : XSystem S α ι}
    (h : List.Forall₂ (fun it jt => XItem.par it = XItem.par jt) Γ Δ) {τ : S.Srt}
    (M : Term S α τ) : maxpar Γ M = maxpar Δ M :=
  Finset.sup_congr rfl fun p _ => parLevel_forall₂ h p

/-- So the pre-order is the same relation on both systems. -/
theorem xPrec_forall₂ {Γ Δ : XSystem S α ι}
    (h : List.Forall₂ (fun it jt => XItem.par it = XItem.par jt ∧
      XItem.dedVar it = XItem.dedVar jt) Γ Δ) {τ τ' : S.Srt} {M : Term S α τ}
    {N : Term S α τ'} : XPrec Γ M N ↔ XPrec Δ M N := by
  have hpar := List.Forall₂.imp (fun _ _ hit => hit.1) h
  rw [XPrec, XPrec, maxpar_forall₂ hpar M, maxpar_forall₂ hpar N]
  refine and_congr_right fun _ => forall_congr' fun p => forall_congr' fun _ => ?_
  rw [dedLevel_forall₂ h p]

end Transfer

/-! ## Substituting the values

The rules that unify substitute the values. That changes no recipe and no level, and it sends the
variables a constraint covered to the variables of their images — which is exactly how the thesis
reads the condition through `μ`. -/

section SubstFo

/-- The levels of a system whose values have been substituted are the old ones. -/
theorem forall₂_substFo (μ : Subst S α α) (Γ : XSystem S α ι) :
    List.Forall₂ (fun it jt => XItem.par it = XItem.par jt ∧
      XItem.dedVar it = XItem.dedVar jt) (xSubstFo μ Γ) Γ :=
  forall₂_map_of_selectors (XItem.par_substFo μ) (XItem.dedVar_substFo μ) Γ

variable [DecidableEq (Sigma α)] {μ : Subst S α α}

theorem XItem.covered_substFo (μ : Subst S α α) (it : XItem S α ι) :
    XItem.covered (XItem.substFo μ it) = imgVars μ (XItem.covered it) := by
  cases it with
  | ded X t => exact Val.vars_isubst_diag μ t
  | _ => simp only [XItem.substFo, XItem.covered, imgVars, Set.biUnion_empty]

/-- Covering survives: a variable of an image comes from a variable the constraint covered. -/
theorem xCovers_substFo {Γ : XSystem S α ι} {p x : Sigma α} (h : XCovers Γ p x) {z : Sigma α}
    (hz : z ∈ (μ x.1 x.2).varFinset) : XCovers (xSubstFo μ Γ) p z := by
  obtain ⟨it, hit, hd, hx⟩ := h
  refine ⟨XItem.substFo μ it, List.mem_map.mpr ⟨it, hit, rfl⟩, ?_, ?_⟩
  · rw [XItem.dedVar_substFo]
    exact hd
  · rw [XItem.covered_substFo]
    exact Set.mem_iUnion₂.mpr ⟨x, hx, hz⟩

/-- **Definition 4.6's condition survives a substitution of the values.** -/
theorem xRuleOk_substFo {Γ : XSystem S α ι} {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}
    (h : XRuleOk Γ M t) (μ : Subst S α α) :
    XRuleOk (xSubstFo μ Γ) M (Val.isubst (diag μ) t) := by
  refine ⟨fun y hy => ?_, fun x hx => ?_⟩
  · rw [xPars_substFo]
    exact h.1 y hy
  · rw [Val.vars_isubst_diag] at hx
    obtain ⟨y, hy, hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨p, hcov, hprec⟩ := h.2 y hy
    refine ⟨p, xCovers_substFo hcov hx, ?_⟩
    rw [dedLevel_forall₂ (forall₂_substFo μ Γ) p,
      maxpar_forall₂ (List.Forall₂.imp (fun _ _ hit => hit.1) (forall₂_substFo μ Γ)) M]
    exact hprec

/-- **Substituting the values keeps a system stratified.** -/
theorem XStrat.substFo {Γ : XSystem S α ι} (h : XStrat Γ) (μ : Subst S α α) :
    XStrat (xSubstFo μ Γ) := by
  intro jt hjt
  obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hjt
  cases it with
  | pub w t => exact xRuleOk_substFo (h _ hit) μ
  | know M t => exact xRuleOk_substFo (h _ hit) μ
  | _ => trivial

end SubstFo

/-! ## Inserting items that publish nothing

Every rule but the ones that publish a parameter rebuilds the list out of items that publish none:
a `solSo` record in place of a resolved constraint, the fresh constraints `Imitate` chooses, the
blocks the `Context` rules insert, the records of `σ`. A level counts the `pub` items up to a
position, so such a rebuild leaves every level alone — which is what lets the sharp condition travel
from one system to the next. -/

section Insert

variable [DecidableEq (Sigma α)]

theorem parLevel?_insert {it : XItem S α ι} (hpar : XItem.par it = none) :
    ∀ (Γ₁ Γ₂ : XSystem S α ι) (p : Sigma α),
      parLevel? (Γ₁ ++ it :: Γ₂) p = parLevel? (Γ₁ ++ Γ₂) p
  | [], Γ₂, p => by rw [List.nil_append, List.nil_append, parLevel?_cons_of_par_none hpar]
  | jt :: rest, Γ₂, p => by
    rw [List.cons_append, List.cons_append, parLevel?, parLevel?]
    cases XItem.par jt with
    | none => exact parLevel?_insert hpar rest Γ₂ p
    | some q => by_cases hq : q = p <;> simp [hq, parLevel?_insert hpar rest Γ₂ p]

theorem dedLevel?_insert {it : XItem S α ι} (hpar : XItem.par it = none) {p : Sigma α}
    (hded : XItem.dedVar it ≠ some p) :
    ∀ Γ₁ Γ₂ : XSystem S α ι, dedLevel? (Γ₁ ++ it :: Γ₂) p = dedLevel? (Γ₁ ++ Γ₂) p
  | [], Γ₂ => by rw [List.nil_append, List.nil_append, dedLevel?_cons_of_none hded hpar]
  | jt :: rest, Γ₂ => by
    rw [List.cons_append, List.cons_append, dedLevel?, dedLevel?]
    by_cases hq : XItem.dedVar jt = some p
    · simp [hq]
    · cases XItem.par jt with
      | none => simp [hq, dedLevel?_insert hpar hded rest Γ₂]
      | some q => simp [hq, dedLevel?_insert hpar hded rest Γ₂]

theorem parLevel?_insert_block : ∀ {Δ : XSystem S α ι}, (∀ jt ∈ Δ, XItem.par jt = none) →
    ∀ (Γ₁ Γ₂ : XSystem S α ι) (p : Sigma α),
      parLevel? (Γ₁ ++ Δ ++ Γ₂) p = parLevel? (Γ₁ ++ Γ₂) p
  | [], _, Γ₁, Γ₂, p => by rw [List.append_nil]
  | jt :: rest, h, Γ₁, Γ₂, p => by
    rw [show Γ₁ ++ (jt :: rest) ++ Γ₂ = Γ₁ ++ jt :: (rest ++ Γ₂) by simp,
      parLevel?_insert (h jt (List.mem_cons_self ..)) Γ₁ (rest ++ Γ₂) p,
      show Γ₁ ++ (rest ++ Γ₂) = Γ₁ ++ rest ++ Γ₂ by simp]
    exact parLevel?_insert_block (fun kt hkt => h kt (List.mem_cons_of_mem _ hkt)) Γ₁ Γ₂ p

theorem dedLevel?_insert_block {p : Sigma α} : ∀ {Δ : XSystem S α ι},
    (∀ jt ∈ Δ, XItem.par jt = none ∧ XItem.dedVar jt ≠ some p) →
    ∀ Γ₁ Γ₂ : XSystem S α ι, dedLevel? (Γ₁ ++ Δ ++ Γ₂) p = dedLevel? (Γ₁ ++ Γ₂) p
  | [], _, Γ₁, Γ₂ => by rw [List.append_nil]
  | jt :: rest, h, Γ₁, Γ₂ => by
    obtain ⟨hpar, hded⟩ := h jt (List.mem_cons_self ..)
    rw [show Γ₁ ++ (jt :: rest) ++ Γ₂ = Γ₁ ++ jt :: (rest ++ Γ₂) by simp,
      dedLevel?_insert hpar hded Γ₁ (rest ++ Γ₂),
      show Γ₁ ++ (rest ++ Γ₂) = Γ₁ ++ rest ++ Γ₂ by simp]
    exact dedLevel?_insert_block (fun kt hkt => h kt (List.mem_cons_of_mem _ hkt)) Γ₁ Γ₂

theorem parLevel_insert_block {Δ : XSystem S α ι} (h : ∀ jt ∈ Δ, XItem.par jt = none)
    (Γ₁ Γ₂ : XSystem S α ι) (p : Sigma α) :
    parLevel (Γ₁ ++ Δ ++ Γ₂) p = parLevel (Γ₁ ++ Γ₂) p := by
  rw [parLevel, parLevel, parLevel?_insert_block h Γ₁ Γ₂ p]

theorem dedLevel_insert_block {p : Sigma α} {Δ : XSystem S α ι}
    (h : ∀ jt ∈ Δ, XItem.par jt = none ∧ XItem.dedVar jt ≠ some p) (Γ₁ Γ₂ : XSystem S α ι) :
    dedLevel (Γ₁ ++ Δ ++ Γ₂) p = dedLevel (Γ₁ ++ Γ₂) p := by
  rw [dedLevel, dedLevel, dedLevel?_insert_block h Γ₁ Γ₂]

theorem maxpar_insert_block {Δ : XSystem S α ι} (h : ∀ jt ∈ Δ, XItem.par jt = none)
    (Γ₁ Γ₂ : XSystem S α ι) {τ : S.Srt} (M : Term S α τ) :
    maxpar (Γ₁ ++ Δ ++ Γ₂) M = maxpar (Γ₁ ++ Γ₂) M :=
  Finset.sup_congr rfl fun p _ => parLevel_insert_block h Γ₁ Γ₂ p

end Insert

/-! ## The arity of a constraint, against the level of a parameter

For the frame's own rules `wₖ ⊩ tₖ` the sharp condition *is* the positional one: `X ⪯ wₖ` says
`ar(X) < maxpar(wₖ)`, and `maxpar(wₖ)` is the position of the `pub` item itself. These are the two
readings' meeting point. -/

section Frame

variable [DecidableEq (Sigma α)]

/-- No constraint has a greater arity than the number of parameters the frame publishes. -/
theorem dedLevel_le_nPars : ∀ (Γ : XSystem S α ι) (p : Sigma α), dedLevel Γ p ≤ nPars Γ
  | [], p => by simp [dedLevel]
  | it :: rest, p => by
    by_cases hd : XItem.dedVar it = some p
    · rw [dedLevel, dedLevel?_cons_of_dedVar hd]
      exact Nat.zero_le _
    · cases hpar : XItem.par it with
      | none =>
        rw [dedLevel, dedLevel?_cons_of_none hd hpar, nPars_cons_of_par_none hpar]
        exact dedLevel_le_nPars rest p
      | some q =>
        cases it with
        | pub w t =>
          rw [dedLevel, dedLevel?_cons_pub w t, nPars_cons_pub]
          have h1 := dedLevel_le_nPars rest p
          cases hrest : dedLevel? rest p with
          | none => simp
          | some k =>
            rw [dedLevel, hrest, Option.getD_some] at h1
            simp only [Option.map_some, Option.getD_some]
            omega
        | _ => exact absurd hpar (by simp [XItem.par])

/-- What comes after a prefix does not change the arity of a constraint the prefix introduces. -/
theorem dedLevel?_append_of_mem : ∀ (Γ₁ Γ₂ : XSystem S α ι) (p : Sigma α), p ∈ xDed Γ₁ →
    dedLevel? (Γ₁ ++ Γ₂) p = dedLevel? Γ₁ p
  | [], _, p, h => absurd h (by simp)
  | it :: rest, Γ₂, p, h => by
    by_cases hd : XItem.dedVar it = some p
    · rw [List.cons_append, dedLevel?_cons_of_dedVar hd, dedLevel?_cons_of_dedVar hd]
    · have hrest : p ∈ xDed rest := by
        obtain ⟨jt, hjt, heq⟩ := List.mem_map.mp h
        rcases List.mem_cons.mp hjt with rfl | hjt
        · exact absurd heq hd
        · exact List.mem_map.mpr ⟨jt, hjt, heq⟩
      cases hpar : XItem.par it with
      | none =>
        rw [List.cons_append, dedLevel?_cons_of_none hd hpar, dedLevel?_cons_of_none hd hpar]
        exact dedLevel?_append_of_mem rest Γ₂ p hrest
      | some q =>
        cases it with
        | pub w t =>
          rw [List.cons_append, dedLevel?_cons_pub w t, dedLevel?_cons_pub w t,
            dedLevel?_append_of_mem rest Γ₂ p hrest]
        | _ => exact absurd hpar (by simp [XItem.par])

theorem dedLevel_append_of_mem (Γ₁ Γ₂ : XSystem S α ι) (p : Sigma α) (h : p ∈ xDed Γ₁) :
    dedLevel (Γ₁ ++ Γ₂) p = dedLevel Γ₁ p := by
  rw [dedLevel, dedLevel, dedLevel?_append_of_mem Γ₁ Γ₂ p h]

/-- The level of a parameter is the position of the item that publishes it. -/
theorem parLevel?_append_pub {τ : S.Srt} {w : α τ} (t : Val S α ι τ) :
    ∀ (Γ₁ Γ₂ : XSystem S α ι), (⟨τ, w⟩ : Sigma α) ∉ xPars Γ₁ →
      parLevel? (Γ₁ ++ XItem.pub w t :: Γ₂) (⟨τ, w⟩ : Sigma α) = some (nPars Γ₁ + 1)
  | [], Γ₂, _ => by rw [List.nil_append, parLevel?_cons_pub_self, nPars_nil]
  | it :: rest, Γ₂, hw => by
    have hrest : (⟨τ, w⟩ : Sigma α) ∉ xPars rest :=
      fun hc => hw (by rw [xPars_cons]; exact Or.inr hc)
    cases hpar : XItem.par it with
    | none =>
      rw [List.cons_append, parLevel?_cons_of_par_none hpar, nPars_cons_of_par_none hpar]
      exact parLevel?_append_pub t rest Γ₂ hrest
    | some q =>
      cases it with
      | pub w' t' =>
        have hq : (⟨_, w'⟩ : Sigma α) ≠ ⟨τ, w⟩ := by
          intro hc
          exact hw (by rw [xPars_cons, xPars_pub, hc]; exact Or.inl rfl)
        rw [List.cons_append, parLevel?_cons_pub_of_ne hq, parLevel?_append_pub t rest Γ₂ hrest,
          nPars_cons_pub, Option.map_some]
      | _ => exact absurd hpar (by simp [XItem.par])

/-- **A constraint introduced before a `pub` item has smaller arity than what it publishes.** This
is `X ⪯ wₖ` for the frame's own rules, and the one place the positional reading and the sharp one
are the same statement. -/
theorem dedLevel_lt_parLevel_of_mem {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {w : α τ}
    {t : Val S α ι τ} (hw : (⟨τ, w⟩ : Sigma α) ∉ xPars Γ₁) {p : Sigma α} (hp : p ∈ xDed Γ₁) :
    dedLevel (Γ₁ ++ XItem.pub w t :: Γ₂) p
      < parLevel (Γ₁ ++ XItem.pub w t :: Γ₂) (⟨τ, w⟩ : Sigma α) := by
  rw [parLevel, parLevel?_append_pub t Γ₁ Γ₂ hw, Option.getD_some,
    dedLevel_append_of_mem Γ₁ _ p hp]
  have h1 := dedLevel_le_nPars Γ₁ p
  omega

end Frame

/-! ## Appending items -/

section Append

variable [DecidableEq (Sigma α)]

/-- Appending items never lowers the level of a parameter. -/
theorem parLevel_le_append (Γ₁ Γ₂ : XSystem S α ι) (p : Sigma α) :
    parLevel Γ₁ p ≤ parLevel (Γ₁ ++ Γ₂) p := by
  by_cases hp : p ∈ xPars Γ₁
  · rw [parLevel_append_of_mem Γ₁ Γ₂ p hp]
  · have h1 : parLevel Γ₁ p = 0 := by
      by_contra hc
      exact hp ((parLevel_pos_iff Γ₁ p).mp (by omega))
    omega

theorem maxpar_le_append (Γ₁ Γ₂ : XSystem S α ι) {τ : S.Srt} (M : Term S α τ) :
    maxpar Γ₁ M ≤ maxpar (Γ₁ ++ Γ₂) M :=
  Finset.sup_mono_fun fun p _ => parLevel_le_append Γ₁ Γ₂ p

/-- Definition 4.6's condition survives the appending of items: the covering constraint stays, its
arity with it, and the recipe's parameters keep their levels. -/
theorem xRuleOk_append {Γ Δ : XSystem S α ι} {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}
    (h : XRuleOk Γ M t) : XRuleOk (Γ ++ Δ) M t :=
  xRuleOk_mono h (by rw [xPars_append]; exact Set.subset_union_left)
    (fun _ _ hc => hc.mono (List.subset_append_left ..))
    (fun p hp => le_of_eq (dedLevel_append_of_mem Γ Δ p hp)) (maxpar_le_append Γ Δ M)

/-- **A stratified system stays stratified when items are appended**, as soon as the new items'
own environment rules satisfy the condition. -/
theorem XStrat.append {Γ Δ : XSystem S α ι} (h : XStrat Γ)
    (hnew : ∀ it ∈ Δ, XItem.StratOk (Γ ++ Δ) it) : XStrat (Γ ++ Δ) := by
  intro it hit
  rcases List.mem_append.mp hit with hit | hit
  · cases it with
    | pub w t => exact xRuleOk_append (h _ hit)
    | know M t => exact xRuleOk_append (h _ hit)
    | _ => trivial
  · exact hnew it hit

end Append

/-! ## The initial system

For an initial system the two readings are the same statement: chapter 3's regularity asks each
`pub` item's value to mention only variables the *prefix* deduces, and the prefix is exactly what
comes before the parameter the item publishes. -/

section Initial

variable [DecidableEq (Sigma α)] [Nonempty ι]

/-- A chapter 3 constraint covers the variable that names it. -/
theorem xCovers_ofCSystem {Δ : CSystem S α ι} {p : Sigma α} (hp : p ∈ csDed Δ) :
    XCovers (ofCSystem Δ) p p := by
  obtain ⟨it, hit, hdv⟩ := List.mem_map.mp hp
  refine ⟨ofItem it, List.mem_map.mpr ⟨it, hit, rfl⟩, ?_, mem_covered_ofItem.mpr hdv⟩
  rw [XItem.dedVar_ofItem]
  exact hdv

/-- **Chapter 3's regularity is chapter 4's stratification, sharp.** -/
theorem xStrat_ofCSystem {Γ : CSystem S α ι} (h : SysWF Γ) : XStrat (ofCSystem Γ) := by
  induction Γ using List.reverseRecOn with
  | nil =>
    intro it hit
    simp [ofCSystem] at hit
  | append_singleton Δ it ih =>
    obtain ⟨hwf, hb, hv⟩ := h.snoc_inv
    rw [show ofCSystem (Δ ++ [it]) = ofCSystem Δ ++ [ofItem it] by simp [ofCSystem]]
    refine (ih hwf).append fun jt hjt => ?_
    obtain rfl : jt = ofItem it := by simpa using hjt
    cases it with
    | pub w t =>
      have hnotw : (⟨_, w⟩ : Sigma α) ∉ xPars (ofCSystem Δ) := by
        intro hc
        have h1 : (⟨_, w⟩ : Sigma α) ∈ xBound (ofCSystem Δ) := xPars_subset_xBound _ hc
        rw [xBound_ofCSystem] at h1
        exact hb _ rfl h1
      refine ⟨fun y hy => ?_, fun x hx => ?_⟩
      · obtain rfl : y = w := by
          rw [Term.var.injEq] at hy
          exact hy.symm
        rw [xPars_append]
        exact Or.inr (by simp [xPars, ofItem, XItem.par])
      · have hxd : x ∈ csDed Δ := hv hx
        refine ⟨x, (xCovers_ofCSystem hxd).mono (List.subset_append_left ..), Or.inr ?_⟩
        rw [maxpar_var]
        exact dedLevel_lt_parLevel_of_mem (Γ₂ := []) hnotw
          (by rw [xDed_ofCSystem]; exact hxd)
    | _ => trivial

end Initial

/-! ## Rebuilding a system around one item -/

section Replace

theorem forall₂_replace {Γ₁ Γ₂ : XSystem S α ι} {it it' : XItem S α ι}
    (hpar : XItem.par it' = XItem.par it) (hded : XItem.dedVar it' = XItem.dedVar it) :
    List.Forall₂ (fun jt kt => XItem.par jt = XItem.par kt ∧ XItem.dedVar jt = XItem.dedVar kt)
      (Γ₁ ++ it' :: Γ₂) (Γ₁ ++ it :: Γ₂) :=
  List.rel_append (List.forall₂_same.mpr fun _ _ => ⟨rfl, rfl⟩)
    (List.Forall₂.cons ⟨hpar, hded⟩ (List.forall₂_same.mpr fun _ _ => ⟨rfl, rfl⟩))

variable [DecidableEq (Sigma α)]

theorem xCovers_replace {Γ₁ Γ₂ : XSystem S α ι} {it it' : XItem S α ι}
    (hded : XItem.dedVar it' = XItem.dedVar it) (hcov : XItem.covered it ⊆ XItem.covered it')
    {p x : Sigma α} (h : XCovers (Γ₁ ++ it :: Γ₂) p x) : XCovers (Γ₁ ++ it' :: Γ₂) p x := by
  obtain ⟨jt, hjt, hd, hx⟩ := h
  rcases List.mem_append.mp hjt with hjt | hjt
  · exact ⟨jt, List.mem_append_left _ hjt, hd, hx⟩
  · rcases List.mem_cons.mp hjt with rfl | hjt
    · exact ⟨it', List.mem_append_right _ (List.mem_cons_self ..), hded.trans hd, hcov hx⟩
    · exact ⟨jt, List.mem_append_right _ (List.mem_cons_of_mem _ hjt), hd, hx⟩

/-- **Replacing an item by one that publishes and introduces the same thing, and covers as much,
keeps a system stratified** — as soon as the new item's own environment rule, if it is one,
satisfies Definition 4.6. -/
theorem xStrat_replace {Γ₁ Γ₂ : XSystem S α ι} {it it' : XItem S α ι}
    (h : XStrat (Γ₁ ++ it :: Γ₂)) (hpar : XItem.par it' = XItem.par it)
    (hded : XItem.dedVar it' = XItem.dedVar it) (hcov : XItem.covered it ⊆ XItem.covered it')
    (hnew : XItem.StratOk (Γ₁ ++ it' :: Γ₂) it') : XStrat (Γ₁ ++ it' :: Γ₂) := by
  have hf := forall₂_replace (Γ₁ := Γ₁) (Γ₂ := Γ₂) hpar hded
  have hfp := List.Forall₂.imp (fun _ _ hit => hit.1) hf
  have hmono : ∀ {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ},
      XRuleOk (Γ₁ ++ it :: Γ₂) M t → XRuleOk (Γ₁ ++ it' :: Γ₂) M t := by
    intro τ M t hr
    refine xRuleOk_mono hr (by rw [xPars_replace hpar.symm])
      (fun _ _ hc => xCovers_replace hded hcov hc)
      (fun q _ => le_of_eq (dedLevel_forall₂ hf q)) (le_of_eq (maxpar_forall₂ hfp M).symm)
  intro jt hjt
  rcases List.mem_append.mp hjt with hjt | hjt
  · have hold : jt ∈ Γ₁ ++ it :: Γ₂ := List.mem_append_left _ hjt
    cases jt with
    | pub w t => exact hmono (h _ hold)
    | know M t => exact hmono (h _ hold)
    | _ => trivial
  · rcases List.mem_cons.mp hjt with rfl | hjt
    · exact hnew
    · have hold : jt ∈ Γ₁ ++ it :: Γ₂ :=
        List.mem_append_right _ (List.mem_cons_of_mem _ hjt)
      cases jt with
      | pub w t => exact hmono (h _ hold)
      | know M t => exact hmono (h _ hold)
      | _ => trivial

end Replace

/-! ## Relate and Discard

The two rules the thesis dismisses in one word. `Relate` appends a constraint, an equation and a
normalisation condition, none of which is an environment rule; `Discard` replaces an environment
rule by the equation between the two recipes, which is not one either. -/

section RelateDiscard

variable [DecidableEq (Sigma α)]

/-- **Relate keeps a system stratified.** -/
theorem XStrat.relate {Γ : XSystem S α ι} (h : XStrat Γ) {τ : S.Srt} (X₀ : α τ)
    (M₀ : Term S α τ) (t₀ : Val S α ι τ) :
    XStrat (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) := by
  refine h.append fun jt hjt => ?_
  rcases List.mem_cons.mp hjt with rfl | hjt
  · trivial
  · rcases List.mem_cons.mp hjt with rfl | hjt
    · trivial
    · rcases List.mem_cons.mp hjt with rfl | hjt
      · trivial
      · exact absurd hjt (by simp)

/-- **Discard keeps a system stratified.** -/
theorem XStrat.discard {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M N : Term S α τ}
    {t : Val S α ι τ} (h : XStrat (Γ₁ ++ XItem.know M t :: Γ₂)) :
    XStrat (Γ₁ ++ XItem.eqn [] N M :: Γ₂) :=
  xStrat_replace h rfl rfl (by simp [XItem.covered]) trivial

end RelateDiscard

end Procedure
