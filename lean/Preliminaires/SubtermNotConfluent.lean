import Preliminaires.RuleRenaming

/-!
# The subterm property does not imply confluence

§2.7 remarks, right after `prop:term_theorie_st`, that the subterm property gives termination but
**not** confluence, and exhibits a system. This file is that remark, machine-checked. The thesis,
this file and `examples/nonconfluent.txt` all exhibit the **same** system, so that the claim, its
proof and the tool's own verdict on it cannot drift apart:

    f(f(x,y),z) → x        f(x,f(y,z)) → z

Both right-hand sides are variables, hence proper subterms of their left-hand sides, so
`def:theorie_st` holds and `prop:term_theorie_st` gives termination. The two left-hand sides overlap
at the root, and the overlap does not join:

    f(f(x,y),f(z,u)) → x        f(f(x,y),f(z,u)) → u

`x` and `u` being distinct variables, and a variable being normal under the subterm property
(`normal_var`). So `SubtermProperty` does not imply `Confluent`, and `prop:term_theorie_st`'s
"convergent if and only if locally confluent" is the most that can be said.

The thesis' earlier counterexample, `f(g(x)) → a` and `g(f(x)) → b`, belonged to the *broader*
`def:theorie_st` that let a right-hand side be a ground normal term — the one the remark after
`def:theorie_st` says this thesis does not take. Under the definition as it stands those two rules
do not have the subterm property at all, a constant being a subterm of nothing, so they witness
nothing; these two do.

The one general lemma this needs is that **a variable is normal** as soon as the rules have the
subterm property: no left-hand side is a variable (`lhs_ne_var_of_subtermProperty`), so no step has
a variable for its source. It is proved through a positive invariant rather than by inverting
`Step`, which keeps the proof clear of the dependent-elimination problems that `Term.app`'s
function argument otherwise raises.
-/

namespace Preliminaires

/-! ## A variable is normal under the subterm property -/

section Normal

variable {S : Signature} {α : S.Srt → Type} {R : Rules S α}

/-- Whether a term is an application — the invariant every step's source satisfies. -/
def IsAppT : ∀ {τ : S.Srt}, Term S α τ → Prop
  | _, .var _ => False
  | _, .app _ _ _ => True

@[simp] theorem isAppT_var {τ : S.Srt} (x : α τ) : ¬ IsAppT (Term.var x : Term S α τ) := id

@[simp] theorem isAppT_app {τ : S.Srt} (f : S.Op) (hf : S.resSort f = τ)
    (ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) :
    IsAppT (Term.app f hf ts) := trivial

/-- **Every step rewrites an application.** At the root because no left-hand side is a variable
(`def:theorie_st`), and under a context because a context is one. -/
theorem isAppT_of_step (hsub : SubtermProperty R) {τ : S.Srt} {t u : Term S α τ}
    (h : Step R t u) : IsAppT t := by
  induction h with
  | @rule υ l r σ hmem =>
    match l with
    | .var y => exact absurd rfl (lhs_ne_var_of_subtermProperty hsub υ _ r hmem y)
    | .app o ho ts => trivial
  | congr => trivial

/-- **A variable is normal**, as soon as the rules have the subterm property. -/
theorem normal_var (hsub : SubtermProperty R) {τ : S.Srt} (x : α τ) :
    ARS.Normal (Step R (τ := τ)) (Term.var x) :=
  fun _ h => isAppT_var x (isAppT_of_step hsub h)

end Normal

namespace SubtermNotConfluent

/-! ## The signature: one binary symbol -/

/-- One binary symbol, and the constant every signature must designate. -/
inductive Op where
  | /-- The binary symbol. -/ f
  | /-- The designated constant, which no rule mentions. -/ c
  deriving DecidableEq

/-- One sort and one binary symbol. Reducible, so that `sig.arity` computes in the elaborator and
`Fin (sig.arity .f)` is `Fin 2`. -/
@[reducible] def sig : Signature where
  Srt := Unit
  Op := Op
  arity
    | .f => 2
    | .c => 0
  argSort _ _ := ()
  resSort _ := ()
  cst _ := .c
  cst_arity _ := rfl
  cst_sort _ := rfl

/-- The variables: countably many, of the one sort. -/
abbrev var : sig.Srt → Type := fun _ => ℕ

/-- `f` applied to two terms. -/
def Fn (a b : Term sig var ()) : Term sig var () :=
  .app .f rfl fun i => if i = 0 then a else b

@[simp] theorem subst_Fn (σ : Subst sig var var) (a b : Term sig var ()) :
    (Fn a b).subst σ = Fn (a.subst σ) (b.subst σ) := by
  simp only [Fn, Term.subst_app]
  congr 1
  funext i
  by_cases h : i = 0 <;> simp [h]

/-- The first argument is a proper subterm. -/
theorem sub_left (a b : Term sig var ()) : IsProperSubterm a (Fn a b) := by
  simpa [Fn] using
    IsProperSubterm.direct (α := var) (τ' := ()) (f := Op.f) rfl
      (fun i => if i = 0 then a else b) 0

/-- And so is the second. -/
theorem sub_right (a b : Term sig var ()) : IsProperSubterm b (Fn a b) := by
  simpa [Fn] using
    IsProperSubterm.direct (α := var) (τ' := ()) (f := Op.f) rfl
      (fun i => if i = 0 then a else b) 1

/-- **The two rules**, as `examples/nonconfluent.txt` writes them. -/
def R : Rules sig var :=
  {⟨(), Fn (Fn (.var 0) (.var 1)) (.var 2), .var 0⟩,
   ⟨(), Fn (.var 3) (Fn (.var 4) (.var 5)), .var 5⟩}

/-! ## The subterm property -/

/-- **Both right-hand sides are variables of the left-hand side**, hence proper subterms, so
`def:theorie_st` holds as it stands. -/
theorem subtermProperty : SubtermProperty R := by
  intro p hp
  rcases hp with rfl | rfl
  · exact (sub_left (.var 0) (.var 1)).trans (sub_left (Fn (.var 0) (.var 1)) (.var 2))
  · exact (sub_right (.var 4) (.var 5)).trans (sub_right (.var 3) (Fn (.var 4) (.var 5)))

/-! ## The overlap, and its two reducts -/

/-- The instance of the first rule that meets the second at the root. -/
def σ₁ : Subst sig var var := fun _ n =>
  if n = 2 then Fn (.var 4) (.var 5) else .var n

/-- And the instance of the second that meets the first. -/
def σ₂ : Subst sig var var := fun _ n =>
  if n = 3 then Fn (.var 0) (.var 1) else .var n

/-- The critical overlap: `f(f(x,y),f(z,u))`. -/
def peak : Term sig var () := Fn (Fn (.var 0) (.var 1)) (Fn (.var 4) (.var 5))

theorem step_left : Step R peak (.var 0) := by
  have h : (⟨(), Fn (Fn (.var 0) (.var 1)) (.var 2), Term.var 0⟩ : Rule sig var) ∈ R := Or.inl rfl
  have := Step.rule (R := R) (l := Fn (Fn (.var 0) (.var 1)) (.var 2)) (r := .var 0) σ₁ h
  simpa [peak, σ₁] using this

theorem step_right : Step R peak (.var 5) := by
  have h : (⟨(), Fn (.var 3) (Fn (.var 4) (.var 5)), Term.var 5⟩ : Rule sig var) ∈ R := Or.inr rfl
  have := Step.rule (R := R) (l := Fn (.var 3) (Fn (.var 4) (.var 5))) (r := .var 5) σ₂ h
  simpa [peak, σ₂] using this

/-! ## And so the system is not confluent -/

/-- **§2.7's remark.** The subterm property does not imply confluence: the overlap
`f(f(x,y),f(z,u))` reduces both to `x` and to `u`, two distinct variables, hence two distinct
normal terms. -/
theorem not_confluent : ¬ Confluent R := by
  intro hconf
  obtain ⟨d, hd₁, hd₂⟩ :=
    hconf () _ _ _ (Relation.ReflTransGen.single step_left)
      (Relation.ReflTransGen.single step_right)
  have h₁ : (Term.var 0 : Term sig var ()) = d :=
    (normal_var subtermProperty (0 : ℕ)).eq_of_reflTransGen hd₁
  subst h₁
  have h₂ : (Term.var 5 : Term sig var ()) = Term.var (0 : ℕ) :=
    (normal_var subtermProperty (5 : ℕ)).eq_of_reflTransGen hd₂
  simp at h₂

/-- **So there is a rewrite system with the subterm property that is not confluent.** -/
theorem exists_subtermProperty_not_confluent :
    ∃ (S : Signature) (α : S.Srt → Type) (R : Rules S α),
      SubtermProperty R ∧ ¬ Confluent R :=
  ⟨sig, var, R, subtermProperty, not_confluent⟩

end SubtermNotConfluent

end Preliminaires
