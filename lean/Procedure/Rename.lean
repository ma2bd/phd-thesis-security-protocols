import Procedure.Arity

/-!
# Renaming a whole system

§4.1.3's subsumption order is defined modulo a renaming: `Σ ≥ Σ'` when some substitution `ρ`, whose
restriction to `var*(Σ)` is "un renommage bien formé inversible", carries `Φ, Ψ, 𝒞, σ` onto `Φ', Ψ',
𝒞', σ'` and `𝒩` into `𝒩'` (procedure.tex:1652–1660). It is used in exactly two places — as the
stopping condition `lem:comp_std` delivers, and as the hypothesis `lem:term_princ` contradicts —
and both need the renaming to act on a *whole system*, binders included.

The development has never needed that. Every substitution it applies to a system so far substitutes
*into* it — `xSubstFo` at the values, `xSubstSo` at the recipes — and leaves the binders alone,
because that is what a rule of the procedure does. A renaming is the other thing: it moves the
binders too, and nothing about the system changes except the names.

So this file gives the action. A renaming is a sort-preserving map on **variables**
(`Ren`), not a substitution: the thesis writes `ρ` as a substitution and then asks it to be a
renaming, but `pub w` holds a variable and not a term, so the action is only definable at the
sharper type. `Ren.toSubst` is the substitution it is, for the places that read recipes and values.

**A note on the one clause the thesis leaves implicit.** "Bien formé" means arity-preserving — the
alternative branch in the one place a subsumption is built reads "il existe `Y ∈ var*(Σ)` tel que
`ar(Yρ) < ar(Y)`" (procedure.tex:7040–7043). The thesis can leave this to the word "bien formé"
because `ar` is data it carries beside the system: a second-order variable comes with its arity, and
a renaming respecting the structure respects it. Here `ar` is a **reading of the list** —
`parLevel` counts `pub` items and `dedLevel` counts those before a constraint — so the clause has to
be stated, and it is stated as the levels agreeing across the renaming. That is not a choice between
readings of `≥` (finding 85 left it open as though it were): it is the thesis' "renommage bien
formé" written out at an encoding where arity is positional.

What this file proves is that the levels *do* agree as soon as the renaming is injective on the
parameters and the constraint variables — so the clause is not an extra assumption on `ρ` but a
consequence of invertibility, which is what the thesis' phrase bundles.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## The action -/

section Act

/-- **A renaming**: a sort-preserving map on variables. The thesis' `ρ`, at the type its action on
a system needs — a `pub` item holds a variable, not a term. -/
abbrev Ren (S : Signature) (α : S.Srt → Type) : Type := ∀ τ : S.Srt, α τ → α τ

/-- The substitution a renaming is, for the recipes and values. -/
def Ren.toSubst (ρ : Ren S α) : Subst S α α := fun τ x => Term.var (ρ τ x)

/-- **A renaming applied to an item**, binders included — which is what separates this from
`XItem.substFo` and `XItem.substSo`, the two actions the rules of the procedure use. -/
def XItem.ren (ρ : Ren S α) : XItem S α ι → XItem S α ι
  | .pub (τ := τ) w => .pub (ρ τ w)
  | .ded (τ := τ) X t => .ded (ρ τ X) (Val.isubst (diag ρ.toSubst) t)
  | .know M t => .know (M.subst ρ.toSubst) (Val.isubst (diag ρ.toSubst) t)
  | .eq u v => .eq (Val.isubst (diag ρ.toSubst) u) (Val.isubst (diag ρ.toSubst) v)
  | .neq u v => .neq (Val.isubst (diag ρ.toSubst) u) (Val.isubst (diag ρ.toSubst) v)
  | .norm t => .norm (Val.isubst (diag ρ.toSubst) t)
  | .eqn Zs M N =>
      .eqn (Zs.map fun p => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) (M.subst ρ.toSubst) (N.subst ρ.toSubst)
  | .solFo (τ := τ) x t => .solFo (ρ τ x) (Val.isubst (diag ρ.toSubst) t)
  | .solSo (τ := τ) X M => .solSo (ρ τ X) (M.subst ρ.toSubst)

/-- **And to a system**, item by item: the order is untouched, which is what makes every positional
reading survive. -/
def xRen (ρ : Ren S α) (Γ : XSystem S α ι) : XSystem S α ι := Γ.map (XItem.ren ρ)

@[simp] theorem xRen_nil (ρ : Ren S α) : xRen ρ ([] : XSystem S α ι) = [] := rfl

@[simp] theorem xRen_cons (ρ : Ren S α) (it : XItem S α ι) (Γ : XSystem S α ι) :
    xRen ρ (it :: Γ) = XItem.ren ρ it :: xRen ρ Γ := rfl

@[simp] theorem xRen_append (ρ : Ren S α) (Γ Δ : XSystem S α ι) :
    xRen ρ (Γ ++ Δ) = xRen ρ Γ ++ xRen ρ Δ := List.map_append ..

@[simp] theorem length_xRen (ρ : Ren S α) (Γ : XSystem S α ι) :
    (xRen ρ Γ).length = Γ.length := List.length_map ..

theorem mem_xRen_of_mem {ρ : Ren S α} {it : XItem S α ι} {Γ : XSystem S α ι} (h : it ∈ Γ) :
    XItem.ren ρ it ∈ xRen ρ Γ := List.mem_map_of_mem h

/-- The identity renaming is the identity substitution. -/
@[simp] theorem Ren.toSubst_id :
    (Ren.toSubst (fun _ x => x) : Subst S α α) = Term.idSubst := rfl

/-- A value is unchanged by the identity renaming. -/
theorem Val.isubst_renId {τ : S.Srt} (t : Val S α ι τ) :
    Val.isubst (diag (Term.idSubst : Subst S α α)) t = t := by
  funext i
  rw [Val.isubst]
  exact Term.subst_id _

/-- **And so is an item**, and a system. -/
@[simp] theorem XItem.ren_id (it : XItem S α ι) :
    XItem.ren (fun _ x => x) it = it := by
  cases it <;> simp [XItem.ren, Val.isubst_renId, List.map_id'']

@[simp] theorem xRen_id (Γ : XSystem S α ι) : xRen (fun _ x => x) Γ = Γ := by
  rw [xRen, List.map_id'' XItem.ren_id]

end Act

/-! ## The positional readings survive -/

section Levels

/-- **A renaming carries a parameter to a parameter**, and nothing else to one. -/
@[simp] theorem XItem.par_ren (ρ : Ren S α) (it : XItem S α ι) :
    XItem.par (XItem.ren ρ it) = (XItem.par it).map fun p => (⟨p.1, ρ p.1 p.2⟩ : Sigma α) := by
  cases it <;> rfl

/-- **And a constraint's variable to a constraint's variable.** -/
@[simp] theorem XItem.dedVar_ren (ρ : Ren S α) (it : XItem S α ι) :
    XItem.dedVar (XItem.ren ρ it)
      = (XItem.dedVar it).map fun p => (⟨p.1, ρ p.1 p.2⟩ : Sigma α) := by
  cases it <;> rfl

/-- **So the number of parameters is unchanged**: `k₀` is the same on both sides of a renaming. -/
@[simp] theorem nPars_xRen (ρ : Ren S α) (Γ : XSystem S α ι) : nPars (xRen ρ Γ) = nPars Γ := by
  induction Γ with
  | nil => rfl
  | cons it rest ih =>
    rw [nPars, nPars] at ih
    rw [xRen_cons, nPars, nPars, List.filter_cons, List.filter_cons, XItem.par_ren,
      Option.isSome_map]
    by_cases h : (XItem.par it).isSome = true
    · simp [h, ih]
    · simp [h, ih]

/-- **An injective renaming.** The thesis asks `ρ|_{var*(Σ)}` to be invertible; asking it of the
whole map loses nothing, each sort's supply of variables being infinite, and it is what the
positional readings need in a form an induction can carry. -/
def Ren.Injective (ρ : Ren S α) : Prop := ∀ (τ : S.Srt) (x y : α τ), ρ τ x = ρ τ y → x = y

theorem Ren.sigma_ne {ρ : Ren S α} (hρ : ρ.Injective) :
    ∀ {p q : Sigma α}, p ≠ q → (⟨p.1, ρ p.1 p.2⟩ : Sigma α) ≠ ⟨q.1, ρ q.1 q.2⟩ := by
  rintro ⟨τ, x⟩ ⟨υ, y⟩ h hc
  simp only [Sigma.mk.injEq] at hc
  obtain ⟨rfl, hxy⟩ := hc
  exact h (by rw [hρ _ _ _ (eq_of_heq hxy)])

variable [DecidableEq (Sigma α)]

/-- **A parameter's level survives a renaming**: the recursion matches a `pub` item's variable
against the one it is looking for, and an injective renaming cannot bring two of them together.

This is the thesis' "renommage **bien formé**" — the clause it leaves to that phrase, arity being
data it carries beside the system where here it is read off the list. So it is not an extra
assumption on `ρ` at all: invertibility already gives it. -/
theorem parLevel?_xRen {ρ : Ren S α} (hρ : ρ.Injective) :
    ∀ (Γ : XSystem S α ι) (p : Sigma α),
      parLevel? (xRen ρ Γ) ⟨p.1, ρ p.1 p.2⟩ = parLevel? Γ p := by
  intro Γ
  induction Γ with
  | nil => intro p; rfl
  | cons it rest ih =>
    intro p
    rw [xRen_cons, parLevel?, parLevel?, XItem.par_ren]
    cases hit : XItem.par it with
    | none => simpa using ih p
    | some q =>
      simp only [Option.map_some]
      by_cases hq : q = p
      · subst hq
        simp
      · simp [Ren.sigma_ne hρ hq, hq, ih p]

theorem parLevel_xRen {ρ : Ren S α} (hρ : ρ.Injective) (Γ : XSystem S α ι) (p : Sigma α) :
    parLevel (xRen ρ Γ) ⟨p.1, ρ p.1 p.2⟩ = parLevel Γ p := by
  rw [parLevel, parLevel, parLevel?_xRen hρ]

/-- **And so does a constraint variable's arity**, by the same argument at the other reading. -/
theorem dedLevel?_xRen {ρ : Ren S α} (hρ : ρ.Injective) :
    ∀ (Γ : XSystem S α ι) (p : Sigma α),
      dedLevel? (xRen ρ Γ) ⟨p.1, ρ p.1 p.2⟩ = dedLevel? Γ p := by
  intro Γ
  induction Γ with
  | nil => intro p; rfl
  | cons it rest ih =>
    intro p
    rw [xRen_cons, dedLevel?, dedLevel?, XItem.dedVar_ren]
    by_cases hd : XItem.dedVar it = some p
    · rw [hd]
      simp
    · have hne : (XItem.dedVar it).map (fun r => (⟨r.1, ρ r.1 r.2⟩ : Sigma α))
          ≠ some ⟨p.1, ρ p.1 p.2⟩ := by
        cases hdv : XItem.dedVar it with
        | none => simp
        | some q =>
          rw [hdv] at hd
          simp only [Option.map_some, ne_eq, Option.some.injEq]
          exact Ren.sigma_ne hρ fun hc => hd (by rw [hc])
      cases hpar : XItem.par it with
      | none => simp [hne, hd, XItem.par_ren, hpar, ih p]
      | some q => simp [hne, hd, XItem.par_ren, hpar, ih p]

theorem dedLevel_xRen {ρ : Ren S α} (hρ : ρ.Injective) (Γ : XSystem S α ι) (p : Sigma α) :
    dedLevel (xRen ρ Γ) ⟨p.1, ρ p.1 p.2⟩ = dedLevel Γ p := by
  rw [dedLevel, dedLevel, dedLevel?_xRen hρ]

end Levels

/-! ## The levels ignore the normality conditions -/

section Drop

/-- **Whether an item is a normality condition**, as a `Bool` so that it can filter a list. -/
def XItem.isNorm : XItem S α ι → Bool
  | .norm _ => true
  | _ => false

/-- **The system without its normality conditions** — the thesis' `Φ; Ψ; 𝒞; σ`, which its
subsumption order asks to agree *exactly* where it asks only `𝒩ρ ⊆ 𝒩'` of the rest. -/
def xDropNorm (Γ : XSystem S α ι) : XSystem S α ι := Γ.filter fun it => !XItem.isNorm it

@[simp] theorem xDropNorm_nil : xDropNorm ([] : XSystem S α ι) = [] := rfl

variable [DecidableEq (Sigma α)]

theorem parLevel?_cons_none {it : XItem S α ι} (h : XItem.par it = none) (Γ : XSystem S α ι)
    (p : Sigma α) : parLevel? (it :: Γ) p = parLevel? Γ p := by
  rw [parLevel?, h]

theorem parLevel?_cons_congr (it : XItem S α ι) {Γ Δ : XSystem S α ι} {p : Sigma α}
    (h : parLevel? Γ p = parLevel? Δ p) : parLevel? (it :: Γ) p = parLevel? (it :: Δ) p := by
  rw [parLevel?, parLevel?, h]

theorem dedLevel?_cons_none {it : XItem S α ι} (hp : XItem.par it = none)
    (hd : XItem.dedVar it = none) (Γ : XSystem S α ι) (p : Sigma α) :
    dedLevel? (it :: Γ) p = dedLevel? Γ p := by
  rw [dedLevel?, hd, hp]
  simp

theorem dedLevel?_cons_congr (it : XItem S α ι) {Γ Δ : XSystem S α ι} {p : Sigma α}
    (h : dedLevel? Γ p = dedLevel? Δ p) : dedLevel? (it :: Γ) p = dedLevel? (it :: Δ) p := by
  rw [dedLevel?, dedLevel?, h]

/-- **Removing items that declare no parameter leaves the parameter levels alone.** -/
theorem parLevel?_filter (f : XItem S α ι → Bool) :
    ∀ (Γ : XSystem S α ι), (∀ it ∈ Γ, f it = false → XItem.par it = none) →
      ∀ p : Sigma α, parLevel? (Γ.filter f) p = parLevel? Γ p := by
  intro Γ
  induction Γ with
  | nil => intro _ p; rfl
  | cons it rest ih =>
    intro hf p
    have hrest : ∀ jt ∈ rest, f jt = false → XItem.par jt = none :=
      fun jt hjt => hf jt (List.mem_cons_of_mem it hjt)
    rw [List.filter_cons]
    by_cases hit : f it = true
    · simp only [hit]
      exact parLevel?_cons_congr it (ih hrest p)
    · simp only [hit]
      rw [parLevel?_cons_none (hf it (List.mem_cons_self ..) (by simpa using hit))]
      exact ih hrest p

/-- **And the arities too**, a normality condition introducing no variable either. -/
theorem dedLevel?_filter (f : XItem S α ι → Bool) :
    ∀ (Γ : XSystem S α ι),
      (∀ it ∈ Γ, f it = false → XItem.par it = none ∧ XItem.dedVar it = none) →
      ∀ p : Sigma α, dedLevel? (Γ.filter f) p = dedLevel? Γ p := by
  intro Γ
  induction Γ with
  | nil => intro _ p; rfl
  | cons it rest ih =>
    intro hf p
    have hrest : ∀ jt ∈ rest, f jt = false →
        XItem.par jt = none ∧ XItem.dedVar jt = none :=
      fun jt hjt => hf jt (List.mem_cons_of_mem it hjt)
    rw [List.filter_cons]
    by_cases hit : f it = true
    · simp only [hit]
      exact dedLevel?_cons_congr it (ih hrest p)
    · obtain ⟨hpar, hded⟩ := hf it (List.mem_cons_self ..) (by simpa using hit)
      simp only [hit]
      rw [dedLevel?_cons_none hpar hded]
      exact ih hrest p

/-- **So a parameter's level is read off the system without its normality conditions.** -/
theorem parLevel_xDropNorm (Γ : XSystem S α ι) (p : Sigma α) :
    parLevel (xDropNorm Γ) p = parLevel Γ p := by
  rw [parLevel, parLevel, xDropNorm,
    parLevel?_filter _ Γ (fun it _ h => by cases it <;> simp_all [XItem.isNorm, XItem.par])]

/-- **And so is an arity.** -/
theorem dedLevel_xDropNorm (Γ : XSystem S α ι) (p : Sigma α) :
    dedLevel (xDropNorm Γ) p = dedLevel Γ p := by
  rw [dedLevel, dedLevel, xDropNorm,
    dedLevel?_filter _ Γ
      (fun it _ h => by cases it <;> simp_all [XItem.isNorm, XItem.par, XItem.dedVar])]

end Drop

/-! ## The subsumption order -/

section Subsume

/-- **`Σ ≥ Σ'`** (procedure.tex:1652–1660): there is an invertible renaming `ρ` carrying `Φ, Ψ, 𝒞`
and `σ` onto `Φ', Ψ', 𝒞', σ'` and `𝒩` into `𝒩'`.

Read on the list, "the four components agree" is that the two systems agree once their normality
conditions are dropped — and *in order*, which is how this encoding says what the thesis says with
its separate `ar`: a `pub` item is never a normality condition, so the order of the parameters is
part of the agreement and the levels come out equal on both sides
(`parLevel_subsumes`, `dedLevel_subsumes`). That is the thesis' "renommage **bien formé**", and it
is a theorem here rather than a clause. -/
def XSubsumes (Γ Γ' : XSystem S α ι) : Prop :=
  ∃ ρ : Ren S α, ρ.Injective ∧ xDropNorm (xRen ρ Γ) = xDropNorm Γ' ∧
    ∀ it ∈ xRen ρ Γ, XItem.isNorm it → it ∈ Γ'

/-- **It is reflexive**, the identity renaming doing nothing — so a derivation satisfying the
stopping condition has no two equal systems either. -/
theorem XSubsumes.refl (Γ : XSystem S α ι) : XSubsumes Γ Γ :=
  ⟨fun _ x => x, fun _ _ _ h => h, by rw [xRen_id], fun it hit _ => by rwa [xRen_id] at hit⟩

variable [DecidableEq (Sigma α)]

/-- **And the arity readings agree across it**, which is what `lem:term_princ` reads of it. -/
theorem parLevel_subsumes {Γ Γ' : XSystem S α ι} (h : XSubsumes Γ Γ') :
    ∃ ρ : Ren S α, ρ.Injective ∧
      ∀ p : Sigma α, parLevel Γ' ⟨p.1, ρ p.1 p.2⟩ = parLevel Γ p := by
  obtain ⟨ρ, hρ, heq, -⟩ := h
  refine ⟨ρ, hρ, fun p => ?_⟩
  rw [← parLevel_xDropNorm Γ', ← heq, parLevel_xDropNorm, parLevel_xRen hρ]

theorem dedLevel_subsumes {Γ Γ' : XSystem S α ι} (h : XSubsumes Γ Γ') :
    ∃ ρ : Ren S α, ρ.Injective ∧
      ∀ p : Sigma α, dedLevel Γ' ⟨p.1, ρ p.1 p.2⟩ = dedLevel Γ p := by
  obtain ⟨ρ, hρ, heq, -⟩ := h
  refine ⟨ρ, hρ, fun p => ?_⟩
  rw [← dedLevel_xDropNorm Γ', ← heq, dedLevel_xDropNorm, dedLevel_xRen hρ]

end Subsume

end Procedure
