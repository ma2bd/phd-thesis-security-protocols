import Procedure.Extended

/-!
# The equations and the frame (§4.1.1)

Two lemmas of §4.1.1 on the congruence `⋈_Ψ` the equations of a system generate (`def:ded_phi_c`)
and on the interpretation `M[Φλ]` of a recipe in a frame:

* **`lem:subst_equations`** (`XEqv.substSo`): `⋈_Ψ` survives a substitution, `M₁ ⋈_Ψ M₂` implying
  `M₁λ ⋈_{Ψλ} M₂λ`. This is what the rules that resolve a second-order variable will need of the
  equations, as `XSatBy_substSo` is what they need of the assignment.
* **`lem:context_equations`** (`xEval_eqv`): if every equation of `Ψ` is valid in the frame —
  `M[Φ] =_E N[Φ]` — then `⋈_Ψ`-equal recipes evaluate to `=ᴱ`-equal values. This is what turns the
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

`[Φλ]` of `def:ded_phi_c`: the substitution sending each parameter to the value the rule carried
beside it gives it. Since the split of `pub` that rule is a `know` item whose recipe is the
parameter itself, so this is the substitution the `know (var w) t` items of a system describe.
Outside those parameters it is the identity — the thesis' parameters are constants, so `M[Φλ]`
touches nothing else. -/

section Frame

/-- The parameter a rule gives a value to, when its recipe is a bare one. These are the rules a
*frame* consists of. -/
def XItem.frameVar : XItem S α ι → Option (Sigma α)
  | .know (τ := τ) (.var w) _ => some ⟨τ, w⟩
  | _ => none

/-- The parameters the frame gives a value to. -/
def xFrameDom (Γ : XSystem S α ι) : Set (Sigma α) := {p | some p ∈ Γ.map XItem.frameVar}

@[simp] theorem xFrameDom_cons (it : XItem S α ι) (Γ : XSystem S α ι) :
    xFrameDom (it :: Γ) = {p | XItem.frameVar it = some p} ∪ xFrameDom Γ := by
  ext p; simp [xFrameDom, eq_comm]

variable [DecidableEq (Sigma α)] {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- `[Φλ]`. -/
def xFrame (Γ : XSystem S α ι) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    ∀ τ : S.Srt, α τ → Val S α ι τ :=
  Γ.foldr (fun it ρ => match it with
    | .know (.var w) t => updSubst ρ w (Val.isubst lv t)
    | _ => ρ) (dsubstVars S α ι)

@[simp] theorem xFrame_nil : xFrame ([] : XSystem S α ι) lv = dsubstVars S α ι := rfl

@[simp] theorem xFrame_cons_know_var {τ : S.Srt} (w : α τ) (t : Val S α ι τ)
    (Γ : XSystem S α ι) :
    xFrame (XItem.know (Term.var w) t :: Γ) lv = updSubst (xFrame Γ lv) w (Val.isubst lv t) := rfl

/-- Only those rules matter: nothing else gives a parameter a value. -/
theorem xFrame_cons_of_frameVar_none {it : XItem S α ι} (h : XItem.frameVar it = none)
    (Γ : XSystem S α ι) : xFrame (it :: Γ) lv = xFrame Γ lv := by
  cases it with
  | know M t =>
    cases M with
    | var w => exact absurd h (by simp [XItem.frameVar])
    | app f hf Ms => rfl
  | _ => rfl

/-- `M[Φλ]`: the value a recipe computes in the frame. -/
def xEval (Γ : XSystem S α ι) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) {τ : S.Srt}
    (M : Term S α τ) : Val S α ι τ := dsubst (xFrame Γ lv) M

/-- The frame in one component, as a substitution on terms. -/
def xFrameAt (Γ : XSystem S α ι) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (i : ι) :
    Subst S α α := fun υ y => xFrame Γ lv υ y i

theorem xEval_apply (Γ : XSystem S α ι) {τ : S.Srt} (M : Term S α τ) (i : ι) :
    xEval Γ lv M i = M.subst (xFrameAt Γ lv i) := rfl

/-- The frame leaves a variable it gives no value alone. -/
theorem xFrame_eq_var {Γ : XSystem S α ι} {υ : S.Srt} {y : α υ}
    (h : (⟨υ, y⟩ : Sigma α) ∉ xFrameDom Γ) : xFrame Γ lv υ y = fun _ => .var y := by
  induction Γ with
  | nil => rfl
  | cons it Γ ih =>
    have h' : (⟨υ, y⟩ : Sigma α) ∉ xFrameDom Γ := fun hc => h (by
      rw [xFrameDom_cons]
      exact Or.inr hc)
    by_cases hfv : XItem.frameVar it = none
    · rw [xFrame_cons_of_frameVar_none hfv]
      exact ih h'
    · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hfv
      have hne : q ≠ ⟨υ, y⟩ := fun hc => h (by
        rw [xFrameDom_cons]
        exact Or.inl (hc ▸ hq))
      cases it with
      | know M t =>
        cases M with
        | var w =>
          rw [XItem.frameVar, Option.some.injEq] at hq
          rw [xFrame_cons_know_var, updSubst_of_ne _ _ _ _ (by rw [← hq] at hne; exact hne.symm)]
          exact ih h'
        | app f hf Ms => exact absurd (by simp [XItem.frameVar]) hfv
      | _ => exact absurd (by simp [XItem.frameVar]) hfv

/-- A variable of a frame value is either the variable itself, the frame having left it alone, or a
variable of one of the values the frame's rules carry. -/
theorem xFrame_mem_varFinset {Γ : XSystem S α ι} {υ : S.Srt} {y : α υ} {i : ι} {p : Sigma α}
    (h : p ∈ (xFrame Γ lv υ y i).varFinset) :
    p = ⟨υ, y⟩ ∨ ∃ (τ : S.Srt) (w : α τ) (t : Val S α ι τ),
      XItem.know (Term.var w) t ∈ Γ ∧ p ∈ (Val.isubst lv t i).varFinset := by
  induction Γ with
  | nil => exact Or.inl (by simpa [dsubstVars] using h)
  | cons it Γ ih =>
    have key : xFrame (it :: Γ) lv = xFrame Γ lv →
        p = ⟨υ, y⟩ ∨ ∃ (τ : S.Srt) (w : α τ) (t : Val S α ι τ),
          XItem.know (Term.var w) t ∈ it :: Γ ∧ p ∈ (Val.isubst lv t i).varFinset := by
      intro hrw
      rw [hrw] at h
      rcases ih h with h1 | ⟨τ'', w', t', hmem, hp⟩
      exacts [Or.inl h1, Or.inr ⟨τ'', w', t', List.mem_cons_of_mem _ hmem, hp⟩]
    cases it with
    | know M t =>
      cases M with
      | var w =>
        rw [xFrame_cons_know_var] at h
        by_cases hy : (⟨υ, y⟩ : Sigma α) = ⟨_, w⟩
        · injection hy with h1 h2
          subst h1
          have h3 : y = w := eq_of_heq h2
          subst h3
          rw [updSubst_self] at h
          exact Or.inr ⟨_, _, t, List.mem_cons_self .., h⟩
        · rw [updSubst_of_ne _ _ _ _ hy] at h
          rcases ih h with h1 | ⟨τ'', w', t', hmem, hp⟩
          exacts [Or.inl h1, Or.inr ⟨τ'', w', t', List.mem_cons_of_mem _ hmem, hp⟩]
      | app f hf Ms => exact key (xFrame_cons_of_frameVar_none rfl Γ)
    | _ => exact key (xFrame_cons_of_frameVar_none rfl Γ)

end Frame


/-! ## Deducibility from a frame is evaluation

Over a *frame* — rules whose recipes are the parameters themselves — the relation `▷_Φ` is the
function `M ↦ M[Φλ]`: this is the thesis' remark that "lorsque `Φ` est de la forme
`{w₁ ▷ t₁, …, w_{k₀} ▷ t_{k₀}}`, on a `M ▷_Φ t` ssi `M[t₁,…,t_{k₀}] = t`". It is what makes the
interpretation `[Φ₀λ]` of §4.2 agree with the semantics of a constraint, and it is the bridge to
chapter 3, whose systems *define* the value of a constraint by evaluating its recipe. -/

section Ded

/-- The parameters of a system are the ones its `pub` items declare. -/
theorem mem_xPars_iff {Γ : XSystem S α ι} {τ : S.Srt} {w : α τ} :
    (⟨τ, w⟩ : Sigma α) ∈ xPars Γ ↔ (XItem.pub w : XItem S α ι) ∈ Γ := by
  constructor
  · intro h
    obtain ⟨it, hit, hpar⟩ := List.mem_map.mp h
    cases it with
    | @pub τ' w' =>
      rw [XItem.par] at hpar
      simp only [Option.some.injEq, Sigma.mk.injEq] at hpar
      obtain ⟨rfl, h2⟩ := hpar
      exact (eq_of_heq h2) ▸ hit
    | _ => exact absurd hpar (by simp [XItem.par])
  · intro ht
    exact List.mem_map.mpr ⟨_, ht, rfl⟩

/-- **A published parameter is a closed recipe**, at its own position and at every later one. This
is the base case of every recipe the rules build. -/
theorem xRecipe_var_of_pub [Kinds S] [DecidableEq (Sigma α)] {Γ : XSystem S α ι} {τ : S.Srt}
    {w : α τ} (h : (XItem.pub w : XItem S α ι) ∈ Γ) : XRecipe Γ (Term.var w) :=
  ⟨pubTerm_var _, by
    rw [Term.varFinset_var, Finset.coe_singleton, Set.singleton_subset_iff]
    exact mem_xPars_iff.mpr h⟩

variable [DecidableEq (Sigma α)] {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {rc : Subst S α α}

/-- The frame gives a parameter the value of one of the rules that name it. -/
theorem xFrame_know_mem {Γ : XSystem S α ι} {τ : S.Srt} {w : α τ} {t : Val S α ι τ}
    (h : XItem.know (Term.var w) t ∈ Γ) :
    ∃ t' : Val S α ι τ, XItem.know (Term.var w) t' ∈ Γ ∧ xFrame Γ lv τ w = Val.isubst lv t' := by
  induction Γ with
  | nil => exact absurd h (by simp)
  | cons it Γ ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · exact ⟨t, List.mem_cons_self .., by rw [xFrame_cons_know_var, updSubst_self]⟩
    · have key : xFrame (it :: Γ) lv = xFrame Γ lv →
          ∃ t' : Val S α ι τ, XItem.know (Term.var w) t' ∈ it :: Γ ∧
            xFrame (it :: Γ) lv τ w = Val.isubst lv t' := by
        intro hrw
        obtain ⟨t₁, hmem, heq⟩ := ih h'
        exact ⟨t₁, List.mem_cons_of_mem _ hmem, by rw [hrw, heq]⟩
      cases it with
      | know M t'' =>
        cases M with
        | var w' =>
          by_cases hw : (⟨τ, w⟩ : Sigma α) = ⟨_, w'⟩
          · injection hw with h1 h2
            subst h1
            have h3 : w = w' := eq_of_heq h2
            subst h3
            exact ⟨t'', List.mem_cons_self .., by rw [xFrame_cons_know_var, updSubst_self]⟩
          · obtain ⟨t₁, hmem, heq⟩ := ih h'
            exact ⟨t₁, List.mem_cons_of_mem _ hmem, by
              rw [xFrame_cons_know_var, updSubst_of_ne _ _ _ _ hw, heq]⟩
        | app f hf Ms => exact key (xFrame_cons_of_frameVar_none rfl Γ)
      | _ => exact key (xFrame_cons_of_frameVar_none rfl Γ)

/-- The same, read off the parameters the frame gives values to. -/
theorem xFrame_of_mem_xFrameDom {Γ : XSystem S α ι} {τ : S.Srt} {w : α τ}
    (h : (⟨τ, w⟩ : Sigma α) ∈ xFrameDom Γ) :
    ∃ t : Val S α ι τ, XItem.know (Term.var w) t ∈ Γ ∧ xFrame Γ lv τ w = Val.isubst lv t := by
  obtain ⟨it, hit, hfv⟩ := List.mem_map.mp h
  cases it with
  | know M t =>
    cases M with
    | var w' =>
      rw [XItem.frameVar] at hfv
      simp only [Option.some.injEq, Sigma.mk.injEq] at hfv
      obtain ⟨rfl, h2⟩ := hfv
      have h3 : w' = w := eq_of_heq h2
      subst h3
      exact xFrame_know_mem hit
    | app f hf Ms => exact absurd hfv (by simp [XItem.frameVar])
  | _ => exact absurd hfv (by simp [XItem.frameVar])

/-- A system whose environment rules are a *frame*: every rule's recipe is a bare parameter. -/
def XIsFrame (Γ : XSystem S α ι) : Prop :=
  ∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), XItem.know M t ∈ Γ →
    ∃ w : α τ, M = Term.var w

/-- A frame giving each parameter one value, which `XSysWF` guarantees. -/
def XFrameFun (Γ : XSystem S α ι) : Prop :=
  ∀ {τ : S.Srt} {w : α τ} {t t' : Val S α ι τ},
    XItem.know (Term.var w) t ∈ Γ → XItem.know (Term.var w) t' ∈ Γ → t = t'

/-- Then the value the frame gives a parameter is the value of its rule. -/
theorem xFrame_know {Γ : XSystem S α ι} (hfun : XFrameFun Γ) {τ : S.Srt} {w : α τ}
    {t : Val S α ι τ} (h : XItem.know (Term.var w) t ∈ Γ) :
    xFrame Γ lv τ w = Val.isubst lv t := by
  obtain ⟨t', hmem, heq⟩ := xFrame_know_mem (lv := lv) h
  rw [heq, hfun hmem h]

variable [Kinds S]

/-- **A recipe computes its evaluation**, the assignment keeping the parameters. -/
theorem xDed_xEval {Γ : XSystem S α ι} (hrc : RcOk rc Γ)
    (hfr : ∀ p ∈ xPars Γ, p ∈ xFrameDom Γ) :
    ∀ {τ : S.Srt} {M : Term S α τ}, XRecipe Γ M → XDed (xFacts rc lv Γ) M (xEval Γ lv M)
  | _, .var w, hM => by
    have hmemP : (⟨_, w⟩ : Sigma α) ∈ xPars Γ := hM.2 (by simp)
    obtain ⟨t, hmem, heq⟩ := xFrame_of_mem_xFrameDom (lv := lv) (hfr _ hmemP)
    have heq2 : xEval Γ lv (Term.var w) = Val.isubst lv t := by rw [xEval, dsubst_var, heq]
    rw [heq2]
    refine .fact (List.mem_map.mpr ⟨XItem.know (Term.var w) t, hmem, ?_⟩)
    rw [XItem.fact, Term.subst_var, hrc _ hmemP]
  | _, .app f hf ts, hM => by
    have hpub : Kinds.Pub f := hM.1 f (Occurs.head hf ts)
    have hsub : ∀ i, XRecipe Γ (ts i) := fun i =>
      ⟨fun g hg => hM.1 g (Occurs.arg ts i hg), fun p hp => hM.2 (by
        rw [Term.varFinset_app]
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩)⟩
    have hstep : XDed (xFacts rc lv Γ) (.app f hf ts)
        (fun j => .app f hf fun i => xEval Γ lv (ts i) j) :=
      .app hf hpub ts (fun i => xEval Γ lv (ts i)) fun i => xDed_xEval hrc hfr (hsub i)
    rw [xEval, dsubst_app]
    exact hstep

/-- **And over a frame it computes nothing else.** -/
theorem xDed_eq_xEval {Γ : XSystem S α ι} (hrc : RcOk rc Γ) (hfr : XIsFrame Γ)
    (hfun : XFrameFun Γ) (hpar : ∀ (τ : S.Srt) (w : α τ) (t : Val S α ι τ),
      XItem.know (Term.var w) t ∈ Γ → (⟨τ, w⟩ : Sigma α) ∈ xPars Γ)
    {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}
    (h : XDed (xFacts rc lv Γ) M t) : t = xEval Γ lv M := by
  induction h with
  | @fact υ N u hmem =>
    obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hmem
    cases it with
    | ded X t => exact absurd hfact (by simp [XItem.fact])
    | eq u v => exact absurd hfact (by simp [XItem.fact])
    | neq u v => exact absurd hfact (by simp [XItem.fact])
    | eqn Zs M N => exact absurd hfact (by simp [XItem.fact])
    | norm t => exact absurd hfact (by simp [XItem.fact])
    | solFo x t => exact absurd hfact (by simp [XItem.fact])
    | solSo X M => exact absurd hfact (by simp [XItem.fact])
    | pub w => exact absurd hfact (by simp [XItem.fact])
    | @know τ' M' tw =>
      obtain ⟨w, rfl⟩ := hfr _ _ _ hit
      rw [XItem.fact] at hfact
      simp only [Option.some.injEq, Sigma.mk.injEq] at hfact
      obtain ⟨rfl, h2⟩ := hfact
      have h3 := eq_of_heq h2
      rw [Prod.ext_iff] at h3
      obtain ⟨hN, hu⟩ := h3
      simp only at hN hu
      subst hu
      rw [Term.subst_var, hrc _ (hpar _ w tw hit)] at hN
      subst hN
      rw [xEval, dsubst_var, xFrame_know hfun hit]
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
contexts `▷` is closed under. This is what makes the invariant of `prop:correction` usable. -/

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

/-- Syntactic deducibility instantiates: `N ▷_{Φ,𝒞} t` gives `Nλ ▷_{Φλ,𝒞λ} tλ`, the assignment
leaving the parameters alone. -/
theorem xDed_subst_of_syn {Γ : XSystem S α ι} (_hrc : RcOk rc Γ) : ∀ {τ : S.Srt}
    {N : Term S α τ} {t : Val S α ι τ},
    XDed (xFactsC Term.idSubst (dsubstVars S α ι) Γ) N t →
      XDed (xFactsC rc lv Γ) (N.subst rc) (Val.isubst lv t) := by
  intro τ N t h
  induction h with
  | @fact υ N₀ t₀ hmem =>
    obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hmem
    refine .fact (List.mem_map.mpr ⟨it, hit, ?_⟩)
    cases it with
    | pub w => exact absurd hfact (by simp [XItem.factC, XItem.fact])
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
      exact Term.subst_app ..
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
them. This is the thesis' "renaming the variables of `β` if necessary". -/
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
  /-- And they do not occur in the values the frame's rules carry. -/
  not_val : ∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), XItem.know M t ∈ Γ →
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

/-- **`lem:context_equations`**: equations valid in the frame turn `⋈_Ψ` into `=ᴱ`. -/
theorem xEval_eqv {Γ Δ : XSystem S α ι} (hfrpar : xFrameDom Γ ⊆ xPars Γ)
    (hfresh : ∀ Zs ∈ xBinders Δ, FrameFresh Γ lv Zs)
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
      have := xFrame_eq_var (lv := lv) (fun hc => hfr.not_par p hp (hfrpar hc))
      exact congrFun this i
    have hav : ∀ (υ' : S.Srt) (y : α υ'), (⟨υ', y⟩ : Sigma α) ∉ Zs →
        ∀ p ∈ (xFrameAt Γ lv i υ' y).varFinset, p ∉ Zs := by
      intro υ' y hy p hp
      rcases xFrame_mem_varFinset (lv := lv) hp with rfl | ⟨τ', w, t, hmem, hpt⟩
      · exact hy
      · exact hfr.not_val τ' _ t hmem i p hpt
    rw [xEval_apply, xEval_apply, subst_subst_comm hσ' hρ hav M₀,
      subst_subst_comm hσ' hρ hav N₀]
    exact conv_subst (hvalid Zs υ M₀ N₀ hit i) _
  | refl M => exact Val.Eqv.refl _
  | symm _ ih => exact Val.Eqv.symm ih
  | trans _ _ ih₁ ih₂ => exact Val.Eqv.trans ih₁ ih₂
  | app hf Ms Ns _ ih =>
    intro i
    rw [xEval, xEval, dsubst_app, dsubst_app]
    exact conv_congr fun k => ih k i

end Context

end Procedure
