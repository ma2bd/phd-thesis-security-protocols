import Procedure.Extended

/-!
# The equations and the frame (§4.1.1)

Two lemmas of §4.1.1 on the congruence `≐_Ψ` the equations of a system generate (Definition 4.2)
and on the interpretation `M[Φλ]` of a recipe in a frame:

* **`lem:subst_equations`** (`XEqv.substSo`): `≐_Ψ` survives a substitution, `M₁ ≐_Ψ M₂` implying
  `M₁λ ≐_{Ψλ} M₂λ`. This is what the rules that resolve a second-order variable will need of the
  equations, as `XSatBy_substSo` is what they need of the assignment.
* **`lem:context_equations`** (`xEval_eqv`): if every equation of `Ψ` is valid in the frame —
  `M[Φ] =_E N[Φ]` — then `≐_Ψ`-equal recipes evaluate to `=ᴱ`-equal values. This is what turns the
  second-order equalities the procedure collects into first-order ones, and it is the heart of the
  soundness invariant of Proposition 4.12.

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

`[Φλ]` of Definition 4.2: the substitution sending each parameter to the value its `pub` item
gives it.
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


/-! ## Deducibility from a frame is evaluation

Over a *frame* — `pub` items only — the relation `⊩_Φ` is the function `M ↦ M[Φλ]`: this is the
thesis' remark that "lorsque `Φ` est de la forme `{w₁ ⊩ t₁, …, w_{k₀} ⊩ t_{k₀}}`, on a `M ⊩_Φ t`
ssi `M[t₁,…,t_{k₀}] = t`". It is what makes the interpretation `[Φ₀λ]` of §4.2 agree with the
semantics of a constraint, and it is the bridge to chapter 3, whose systems *define* the value of a
constraint by evaluating its recipe. -/

section Ded

/-- The parameters of a system are the ones its `pub` items publish. -/
theorem mem_xPars_iff {Γ : XSystem S α ι} {τ : S.Srt} {w : α τ} :
    (⟨τ, w⟩ : Sigma α) ∈ xPars Γ ↔ ∃ t : Val S α ι τ, XItem.pub w t ∈ Γ := by
  constructor
  · intro h
    obtain ⟨it, hit, hpar⟩ := List.mem_map.mp h
    cases it with
    | @pub τ' w' t' =>
      rw [XItem.par] at hpar
      simp only [Option.some.injEq, Sigma.mk.injEq] at hpar
      obtain ⟨rfl, h2⟩ := hpar
      exact ⟨t', (eq_of_heq h2) ▸ hit⟩
    | _ => exact absurd hpar (by simp [XItem.par])
  · rintro ⟨t, ht⟩
    exact List.mem_map.mpr ⟨_, ht, rfl⟩

/-- **A published parameter is a closed recipe**, at its own position and at every later one. This
is the base case of every recipe the rules build. -/
theorem xRecipe_var_of_pub [Kinds S] [DecidableEq (Sigma α)] {Γ : XSystem S α ι} {τ : S.Srt}
    {w : α τ} {t : Val S α ι τ} (h : XItem.pub w t ∈ Γ) : XRecipe Γ (Term.var w) :=
  ⟨pubTerm_var _, by
    rw [Term.varFinset_var, Finset.coe_singleton, Set.singleton_subset_iff]
    exact mem_xPars_iff.mpr ⟨t, h⟩⟩

variable [DecidableEq (Sigma α)] {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {rc : Subst S α α}

/-- The frame gives a published parameter the value of one of its `pub` items. -/
theorem xFrame_pub_mem {Γ : XSystem S α ι} {τ : S.Srt} {w : α τ} {t : Val S α ι τ}
    (h : XItem.pub w t ∈ Γ) :
    ∃ t' : Val S α ι τ, XItem.pub w t' ∈ Γ ∧ xFrame Γ lv τ w = Val.isubst lv t' := by
  induction Γ with
  | nil => exact absurd h (by simp)
  | cons it Γ ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · exact ⟨t, List.mem_cons_self .., by rw [xFrame_cons_pub, updSubst_self]⟩
    · cases it with
      | @pub τ' w' t'' =>
        by_cases hw : (⟨τ, w⟩ : Sigma α) = ⟨τ', w'⟩
        · injection hw with h1 h2
          subst h1
          have h3 : w = w' := eq_of_heq h2
          subst h3
          exact ⟨t'', List.mem_cons_self .., by rw [xFrame_cons_pub, updSubst_self]⟩
        · obtain ⟨t₁, hmem, heq⟩ := ih h'
          exact ⟨t₁, List.mem_cons_of_mem _ hmem, by
            rw [xFrame_cons_pub, updSubst_of_ne _ _ _ _ hw, heq]⟩
      | _ =>
        obtain ⟨t₁, hmem, heq⟩ := ih h'
        exact ⟨t₁, List.mem_cons_of_mem _ hmem, by rw [xFrame_cons_of_par_none rfl, heq]⟩

/-- The same, read off the parameters. -/
theorem xFrame_of_mem_xPars {Γ : XSystem S α ι} {τ : S.Srt} {w : α τ}
    (h : (⟨τ, w⟩ : Sigma α) ∈ xPars Γ) :
    ∃ t : Val S α ι τ, XItem.pub w t ∈ Γ ∧ xFrame Γ lv τ w = Val.isubst lv t :=
  xFrame_pub_mem (mem_xPars_iff.mp h).choose_spec

/-- A system whose environment rules are a *frame*: it has no derived rule. -/
def XNoKnow (Γ : XSystem S α ι) : Prop :=
  ∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), XItem.know M t ∉ Γ

/-- A frame publishing each parameter once, which `XSysWF` guarantees. -/
def XFrameFun (Γ : XSystem S α ι) : Prop :=
  ∀ {τ : S.Srt} {w : α τ} {t t' : Val S α ι τ},
    XItem.pub w t ∈ Γ → XItem.pub w t' ∈ Γ → t = t'

/-- Then the value the frame gives a parameter is the value of its `pub` item. -/
theorem xFrame_pub {Γ : XSystem S α ι} (hfun : XFrameFun Γ) {τ : S.Srt} {w : α τ}
    {t : Val S α ι τ} (h : XItem.pub w t ∈ Γ) : xFrame Γ lv τ w = Val.isubst lv t := by
  obtain ⟨t', hmem, heq⟩ := xFrame_pub_mem (lv := lv) h
  rw [heq, hfun hmem h]

variable [Kinds S]

/-- **A recipe computes its evaluation.** -/
theorem xDed_xEval {Γ : XSystem S α ι} : ∀ {τ : S.Srt} {M : Term S α τ}, XRecipe Γ M →
    XDed (xFacts rc lv Γ) M (xEval Γ lv M)
  | _, .var w, hM => by
    have hmemP : (⟨_, w⟩ : Sigma α) ∈ xPars Γ := hM.2 (by simp)
    obtain ⟨t, hmem, heq⟩ := xFrame_of_mem_xPars (lv := lv) hmemP
    have heq2 : xEval Γ lv (Term.var w) = Val.isubst lv t := by rw [xEval, dsubst_var, heq]
    rw [heq2]
    exact .fact (List.mem_map.mpr ⟨XItem.pub w t, hmem, rfl⟩)
  | _, .app f hf ts, hM => by
    have hpub : Kinds.Pub f := hM.1 f (Occurs.head hf ts)
    have hsub : ∀ i, XRecipe Γ (ts i) := fun i =>
      ⟨fun g hg => hM.1 g (Occurs.arg ts i hg), fun p hp => hM.2 (by
        rw [Term.varFinset_app]
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩)⟩
    have hstep : XDed (xFacts rc lv Γ) (.app f hf ts)
        (fun j => .app f hf fun i => xEval Γ lv (ts i) j) :=
      .app hf hpub ts (fun i => xEval Γ lv (ts i)) fun i => xDed_xEval (hsub i)
    exact hstep

/-- **And over a frame it computes nothing else.** -/
theorem xDed_eq_xEval {Γ : XSystem S α ι} (hfr : XNoKnow Γ) (hfun : XFrameFun Γ) {τ : S.Srt}
    {M : Term S α τ} {t : Val S α ι τ} (h : XDed (xFacts rc lv Γ) M t) : t = xEval Γ lv M := by
  induction h with
  | @fact υ N u hmem =>
    obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hmem
    cases it with
    | know M t => exact absurd hit (hfr _ M t)
    | ded X t => exact absurd hfact (by simp [XItem.fact])
    | eq u v => exact absurd hfact (by simp [XItem.fact])
    | neq u v => exact absurd hfact (by simp [XItem.fact])
    | eqn Zs M N => exact absurd hfact (by simp [XItem.fact])
    | norm t => exact absurd hfact (by simp [XItem.fact])
    | solFo x t => exact absurd hfact (by simp [XItem.fact])
    | solSo X M => exact absurd hfact (by simp [XItem.fact])
    | @pub τ' w tw =>
    rw [XItem.fact] at hfact
    simp only [Option.some.injEq, Sigma.mk.injEq] at hfact
    obtain ⟨rfl, h2⟩ := hfact
    have h3 := eq_of_heq h2
    rw [Prod.ext_iff] at h3
    obtain ⟨hN, hu⟩ := h3
    simp only at hN hu
    subst hN
    subst hu
    rw [xEval, dsubst_var, xFrame_pub hfun hit]
  | @app υ f hf hpub Ms ts _ ih =>
    have h1 : ts = fun i => xEval Γ lv (Ms i) := funext ih
    have h2 : xEval Γ lv (Term.app f hf Ms)
        = fun j => .app f hf fun i => xEval Γ lv (Ms i) j := by
      simp only [xEval, dsubst_app]
    rw [h2, h1]

end Ded

/-! ## The interpretation respects deduction

If every environment rule of a system computes, in a frame, what it says it computes, then so does
every recipe built out of those rules: the interpretation `M ↦ M[Φ₀λ]` commutes with the public
contexts `⊩` is closed under. This is what makes the invariant of Proposition 4.12 usable. -/

section Ded2

variable [Kinds S] [DecidableEq (Sigma α)] {E : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **What the environment rules compute, every recipe over them computes.** -/
theorem xEval_of_xDed {Δ Γ : XSystem S α ι}
    (hfa : ∀ F ∈ xFacts rc lv Γ, Val.Eqv E (xEval Δ lv F.2.1) F.2.2) {τ : S.Srt}
    {M : Term S α τ} {u : Val S α ι τ} (h : XDed (xFacts rc lv Γ) M u) :
    Val.Eqv E (xEval Δ lv M) u := by
  induction h with
  | @fact υ N w hmem => exact hfa ⟨υ, N, w⟩ hmem
  | @app υ f hf hpub Ms ts _ ih =>
    intro j
    rw [xEval, dsubst_app]
    exact conv_congr fun i => ih i j

/-- The same, for the constraints as well: a weak solution makes them as correct as the rules. -/
theorem xEval_of_xDedC {R : Rules S α} {Δ Γ : XSystem S α ι}
    (hsat : XSatBy E R true rc lv Γ)
    (hfa : ∀ F ∈ xFacts rc lv Γ, Val.Eqv E (xEval Δ lv F.2.1) F.2.2) {τ : S.Srt}
    {M : Term S α τ} {u : Val S α ι τ} (h : XDed (xFactsC rc lv Γ) M u) :
    Val.Eqv E (xEval Δ lv M) u := by
  induction h with
  | @fact υ N w hmem =>
    obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hmem
    cases it with
    | @ded τ' X t =>
      -- a constraint: its own condition says the recipe computes its value
      rw [XItem.factC] at hfact
      simp only [Option.some.injEq, Sigma.mk.injEq] at hfact
      obtain ⟨rfl, h2⟩ := hfact
      have h3 := eq_of_heq h2
      rw [Prod.ext_iff] at h3
      obtain ⟨hN, hu⟩ := h3
      simp only at hN hu
      subst hN
      subst hu
      obtain ⟨Θ, Θ', hdec⟩ := List.append_of_mem hit
      obtain ⟨-, u', hded, heqv⟩ := hsat.ok_of_eq hdec
      exact Val.Eqv.trans (xEval_of_xDed hfa hded) heqv
    | _ => exact hfa ⟨υ, N, w⟩ (List.mem_map.mpr ⟨_, hit, hfact⟩)
  | @app υ f hf hpub Ms ts _ ih =>
    intro j
    rw [xEval, dsubst_app]
    exact conv_congr fun i => ih i j

end Ded2

section DedSyn

variable [Kinds S] {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- Syntactic deducibility instantiates: `N ⊩_{Φ,𝒞} t` gives `Nλ ⊩_{Φλ,𝒞λ} tλ`, the assignment
leaving the parameters alone. -/
theorem xDed_subst_of_syn {Γ : XSystem S α ι} (hrc : RcOk rc Γ) : ∀ {τ : S.Srt}
    {N : Term S α τ} {t : Val S α ι τ},
    XDed (xFactsC Term.idSubst (dsubstVars S α ι) Γ) N t →
      XDed (xFactsC rc lv Γ) (N.subst rc) (Val.isubst lv t) := by
  intro τ N t h
  induction h with
  | @fact υ N₀ t₀ hmem =>
    obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hmem
    refine .fact (List.mem_map.mpr ⟨it, hit, ?_⟩)
    cases it with
    | @pub τ' w t' =>
      have hf : some (⟨τ', (Term.var w, Val.isubst (dsubstVars S α ι) t')⟩ : XFact S α ι)
        = some ⟨υ, (N₀, t₀)⟩ := hfact
      simp only [Option.some.injEq, Sigma.mk.injEq] at hf
      obtain ⟨rfl, h2⟩ := hf
      have h3 := eq_of_heq h2
      rw [Prod.ext_iff] at h3
      obtain ⟨hN, ht⟩ := h3
      simp only at hN ht
      subst hN
      subst ht
      change some (⟨τ', (Term.var w, Val.isubst lv t')⟩ : XFact S α ι)
        = some ⟨τ', ((Term.var w).subst rc, Val.isubst lv (Val.isubst (dsubstVars S α ι) t'))⟩
      rw [Val.isubst_dsubstVars, Term.subst_var,
        hrc ⟨τ', w⟩ (List.mem_map.mpr ⟨_, hit, rfl⟩)]
    | @ded τ' X t' =>
      have hf : some (⟨τ', (Term.var X, Val.isubst (dsubstVars S α ι) t')⟩ : XFact S α ι)
        = some ⟨υ, (N₀, t₀)⟩ := hfact
      simp only [Option.some.injEq, Sigma.mk.injEq] at hf
      obtain ⟨rfl, h2⟩ := hf
      have h3 := eq_of_heq h2
      rw [Prod.ext_iff] at h3
      obtain ⟨hN, ht⟩ := h3
      simp only at hN ht
      subst hN
      subst ht
      simp only [XItem.factC, Val.isubst_dsubstVars, Term.subst_var]
    | @know τ' M' t' =>
      have hf : some (⟨τ', (M'.subst Term.idSubst,
          Val.isubst (dsubstVars S α ι) t')⟩ : XFact S α ι) = some ⟨υ, (N₀, t₀)⟩ := hfact
      simp only [Option.some.injEq, Sigma.mk.injEq] at hf
      obtain ⟨rfl, h2⟩ := hf
      have h3 := eq_of_heq h2
      rw [Prod.ext_iff] at h3
      obtain ⟨hN, ht⟩ := h3
      simp only at hN ht
      subst hN
      subst ht
      change some (⟨τ', (M'.subst rc, Val.isubst lv t')⟩ : XFact S α ι)
        = some ⟨τ', ((M'.subst Term.idSubst).subst rc,
          Val.isubst lv (Val.isubst (dsubstVars S α ι) t'))⟩
      rw [Val.isubst_dsubstVars, Term.subst_id]
    | _ => exact absurd hfact (by simp [XItem.factC, XItem.fact])
  | @app υ f hf hpub Ms ts _ ih =>
    rw [Term.subst_app]
    have hval : Val.isubst lv (fun j => Term.app f hf fun i => ts i j)
        = fun j => Term.app f hf fun i => Val.isubst lv (ts i) j := by
      funext j
      rfl
    rw [hval]
    exact .app hf hpub _ _ ih

end DedSyn

/-! ## The bound variables of the equations -/

/-- The lists of bound variables the equations of a system use. -/
def xBinders (Γ : XSystem S α ι) : Set (List (Sigma α)) :=
  {Zs | ∃ (τ : S.Srt) (M N : Term S α τ), XItem.eqn Zs M N ∈ Γ}

/-- The binders an item carries, if it is an equation. -/
def XItem.binderList : XItem S α ι → Option (List (Sigma α))
  | .eqn Zs _ _ => some Zs
  | _ => none

@[simp] theorem XItem.binderList_substSo (rc : Subst S α α) (it : XItem S α ι) :
    (XItem.substSo rc it).binderList = it.binderList := by cases it <;> rfl

/-- Substituting the recipes changes no equation's binders. -/
@[simp] theorem xBinders_xSubstSo (rc : Subst S α α) (Γ : XSystem S α ι) :
    xBinders (xSubstSo rc Γ) = xBinders Γ := by
  ext Zs
  constructor
  · rintro ⟨τ, M, N, hmem⟩
    obtain ⟨it, hit, heq⟩ := List.mem_map.mp hmem
    have h1 : it.binderList = some Zs := by
      rw [← XItem.binderList_substSo rc it, heq]
      rfl
    cases it with
    | eqn Zs' M' N' =>
      rw [XItem.binderList, Option.some_inj] at h1
      subst h1
      exact ⟨_, M', N', hit⟩
    | _ => exact absurd h1 (by simp [XItem.binderList])
  · rintro ⟨τ, M, N, hmem⟩
    exact ⟨τ, M.subst rc, N.subst rc, List.mem_map.mpr ⟨_, hmem, rfl⟩⟩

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
      refine (Term.subst_eq_self_of_eq_var fun p hp => ?_).symm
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
