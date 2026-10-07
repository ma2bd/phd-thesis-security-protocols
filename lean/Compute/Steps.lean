import Compute.Splits
import Compute.Finsets
import Compute.Fresh
import Compute.Deduce
import Compute.Unify
import Procedure.Standard
import Procedure.Main
import Procedure.Diagonal

/-!
# The enumerators

Layer 3 of `PLAN-TOOL.md`, one rule at a time. Each rule of Tables 4.1–4.3 is a relation that
*guesses*: a decomposition of the system, and then whatever the rule's own side conditions name. An
enumerator turns the guess into a list, and two statements tie it to the relation:

* **soundness**, `Δ ∈ step Γ → XStep Γ (some Δ)` — what the executable's answers rest on;
* **completeness**, every step the relation allows being in the list — what the search's
  completeness rests on.

The decomposition is shared: `Compute.splits` with its two directions. What is not shared is the
dependent matching, because an item carries its sort: two `ded` items can be coalesced only when
their sorts *and* their values agree, and identifying them is a transport. The idiom is the same
everywhere — test the equality of the sigma `⟨τ, t⟩`, and build the step inside the branch where it
holds — and the per-branch equations are derived once per rule, as in `Compute/Match.lean`.
-/

namespace Compute

open Preliminaires Specification Procedure

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-- Whether a term's head symbol is private, which is what `Fail` asks of the constraint. -/
def headNotPub [Kinds S] [DecidablePred (Kinds.Pub (S := S))] {τ : S.Srt} :
    Term S α τ → Bool
  | .var _ => false
  | .app f _ _ => !decide (Kinds.Pub f)

@[simp] theorem headNotPub_var [Kinds S] [DecidablePred (Kinds.Pub (S := S))] {τ : S.Srt}
    (x : α τ) : headNotPub (Term.var x) = false := rfl

@[simp] theorem headNotPub_app [Kinds S] [DecidablePred (Kinds.Pub (S := S))] {τ : S.Srt}
    (f : S.Op) (hf : S.resSort f = τ)
    (ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) :
    headNotPub (Term.app f hf ts) = !decide (Kinds.Pub f) := rfl

/-! ## Relate

The seventh rule, and the simplest of all: it asks for an environment rule and a fresh variable of
its sort, and appends the constraint that asks for that rule's value, the equation between the two
recipes, and the normality condition. Two premises, one of them the freshness the supply gives.
-/

section Relate

variable [Fresh S α]

/-- **`Relate` at a given environment rule.** -/
def relateAt (V : Finset (Sigma α)) (Γ : XSystem S α ι) (itR : XItem S α ι) :
    List (XSystem S α ι) := by
  cases itR with
  | @know τ M t =>
    exact [Γ ++ [XItem.ded (Fresh.fresh V τ) t,
      XItem.eqn [] (Term.var (Fresh.fresh V τ)) M, XItem.norm t]]
  | _ => exact []

theorem relateAt_know (V : Finset (Sigma α)) (Γ : XSystem S α ι) {τ : S.Srt} (M : Term S α τ)
    (t : Val S α ι τ) :
    relateAt V Γ (XItem.know M t) =
      [Γ ++ [XItem.ded (Fresh.fresh V τ) t,
        XItem.eqn [] (Term.var (Fresh.fresh V τ)) M, XItem.norm t]] := by
  simp [relateAt]

/-- **Soundness at an environment rule.** -/
theorem relateAt_sound [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α}
    {V : Finset (Sigma α)} {Γ : XSystem S α ι} {itR : XItem S α ι} {Δ : XSystem S α ι}
    (hV : ∀ p ∈ xVars Γ, p ∈ V) (hR : itR ∈ Γ)
    (h : Δ ∈ relateAt V Γ itR) : XMainStep R Γ Δ := by
  cases itR with
  | know M t =>
    rw [relateAt_know, List.mem_singleton] at h
    subst h
    exact XMainStep.relate _ hR fun hc => Fresh.fresh_notMem V _ (hV _ hc)
  | _ => exact absurd h (by simp [relateAt])

/-- **The enumerator**: every environment rule of the system. -/
def stepRelate [DecidableEq (Sigma α)] [Fintype ι] (Γ : XSystem S α ι) : List (XSystem S α ι) :=
  Γ.flatMap fun itR => relateAt (xVarsFinset Γ) Γ itR

/-- **Soundness.** -/
theorem stepRelate_sound [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] {R : Rules S α}
    {Γ Δ : XSystem S α ι} (h : Δ ∈ stepRelate Γ) :
    XMainStep R Γ Δ := by
  rw [stepRelate, List.mem_flatMap] at h
  obtain ⟨itR, hitR, h⟩ := h
  exact relateAt_sound (fun p hp => mem_xVarsFinset.mpr hp) hitR h

end Relate
variable [DecidableEq (Sigma α)]

/-! ## Coalesce

The first rule, and the one with nothing to guess but the two positions: two constraints on the same
term, of which the later — the one of greater arity — is resolved to the earlier.
-/

section Coalesce

variable [DecidableEq S.Srt] [DecidableEq S.Op] [Fintype ι]

/-- **The step itself**, at two constraints already known to be on the same term: the later
variable is resolved to the earlier one, unless they are the same variable. Keeping this
transport-free is what gives it usable equations. -/
def coalesceOne (Γ₁ : XSystem S α ι) {τ : S.Srt} (X₁ : α τ) (t : Val S α ι τ)
    (Γ₂ : XSystem S α ι) (X₂ : α τ) (Γ₃ : XSystem S α ι) : Option (XSystem S α ι) :=
  if (⟨τ, X₁⟩ : Sigma α) = ⟨τ, X₂⟩ then none
  else some (xSubstSo (oneSubst X₂ (Term.var X₁))
    (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)))

/-- **`Coalesce` at a given pair of positions**, if the rule applies there. The two items must be
constraints, and on the same term — sort included, which is the transport. -/
def coalesceAt (Γ₁ : XSystem S α ι) (it₁ : XItem S α ι) (Γ₂ : XSystem S α ι)
    (it₂ : XItem S α ι) (Γ₃ : XSystem S α ι) : Option (XSystem S α ι) := by
  cases it₁ with
  | ded X₁ t₁ =>
    cases it₂ with
    | ded X₂ t₂ =>
      exact if h : (⟨_, t₂⟩ : (τ : S.Srt) × Val S α ι τ) = ⟨_, t₁⟩ then
          coalesceOne Γ₁ X₁ t₁ Γ₂ (cast (congrArg α (congrArg Sigma.fst h)) X₂) Γ₃
        else none
    | _ => exact none
  | _ => exact none

/-- Its equation at two constraints on the same term. -/
theorem coalesceAt_ded {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} (X₁ X₂ : α τ) (t : Val S α ι τ) :
    coalesceAt Γ₁ (XItem.ded X₁ t) Γ₂ (XItem.ded X₂ t) Γ₃ = coalesceOne Γ₁ X₁ t Γ₂ X₂ Γ₃ := by
  simp [coalesceAt]

/-- And at two constraints on different terms. -/
theorem coalesceAt_ded_of_ne {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ₁ τ₂ : S.Srt} (X₁ : α τ₁)
    (t₁ : Val S α ι τ₁) (X₂ : α τ₂) (t₂ : Val S α ι τ₂)
    (h : (⟨τ₂, t₂⟩ : (τ : S.Srt) × Val S α ι τ) ≠ ⟨τ₁, t₁⟩) :
    coalesceAt Γ₁ (XItem.ded X₁ t₁) Γ₂ (XItem.ded X₂ t₂) Γ₃ = none := by
  simp only [coalesceAt]
  split
  · next hc => exact absurd hc h
  · rfl

/-- **The enumerator**: every pair of positions. -/
def stepCoalesce (Γ : XSystem S α ι) : List (XSystem S α ι) :=
  (splits Γ).flatMap fun s₁ =>
    (splits s₁.2.2).flatMap fun s₂ =>
      (coalesceAt s₁.1 s₁.2.1 s₂.1 s₂.2.1 s₂.2.2).toList

/-- **Soundness.** -/
theorem stepCoalesce_sound [Kinds S] {Γ Δ : XSystem S α ι} (h : Δ ∈ stepCoalesce Γ) :
    XStep Γ (some Δ) := by
  rw [stepCoalesce, List.mem_flatMap] at h
  obtain ⟨s₁, hs₁, h⟩ := h
  rw [List.mem_flatMap] at h
  obtain ⟨s₂, hs₂, h⟩ := h
  rw [Option.mem_toList] at h
  have hΓ : Γ = s₁.1 ++ s₁.2.1 :: s₁.2.2 := eq_of_mem_splits hs₁
  have hrest : s₁.2.2 = s₂.1 ++ s₂.2.1 :: s₂.2.2 := eq_of_mem_splits hs₂
  rw [hΓ, hrest]
  obtain ⟨Γ₁, it₁, rest⟩ := s₁
  obtain ⟨Γ₂, it₂, Γ₃⟩ := s₂
  clear hΓ hrest hs₁ hs₂
  cases it₁ with
  | ded X₁ t₁ =>
    cases it₂ with
    | ded X₂ t₂ =>
      by_cases hv : (⟨_, t₂⟩ : (τ : S.Srt) × Val S α ι τ) = ⟨_, t₁⟩
      · obtain ⟨rfl, hz⟩ := Sigma.mk.injEq .. ▸ hv
        cases eq_of_heq hz
        rw [coalesceAt_ded, coalesceOne] at h
        split at h
        · exact absurd h (by simp)
        · next hne =>
          obtain rfl : xSubstSo (oneSubst X₂ (Term.var X₁))
              (Γ₁ ++ XItem.ded X₁ t₂ :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)) = Δ := by
            injection h
          exact XStep.coalesce hne
      · rw [coalesceAt_ded_of_ne _ _ _ _ hv] at h
        exact absurd h (by simp)
    | _ => exact absurd h (by simp [coalesceAt])
  | _ => exact absurd h (by simp [coalesceAt])

/-- **Completeness**: every `Coalesce` step is in the list. It asks nothing of the signature's
kinds, being a statement about the list rather than about the relation — the relation's own
hypothesis `hne` is all that the rule has to guess, so the two directions meet at it. -/
theorem stepCoalesce_complete {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ}
    {t : Val S α ι τ} (hne : (⟨τ, X₁⟩ : Sigma α) ≠ ⟨τ, X₂⟩) :
    xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))
      ∈ stepCoalesce (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) := by
  rw [stepCoalesce, List.mem_flatMap]
  refine ⟨(Γ₁, XItem.ded X₁ t, Γ₂ ++ XItem.ded X₂ t :: Γ₃),
    mem_splits_of_eq _ _ _, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨(Γ₂, XItem.ded X₂ t, Γ₃), mem_splits_of_eq _ _ _, ?_⟩
  simp only [Option.mem_toList]
  rw [coalesceAt_ded, coalesceOne]
  simp [hne]

end Coalesce

/-! ## Constrain

The second rule, and the first that unifies. What it guesses is the position of an equation and a
most general unifier of the two values; layer 2 supplies the second, and §4.1's two conventions on
it come with it (`unify_spec`). Three of the rule's premises are **not** about the unifier and have
to be tested — that the variables it moves were not introduced by the system, that its images avoid
what the system has resolved, and that it fixes what the system has resolved — and all three are
decidable through layer 0's finite twins. The remaining premise about the unifier's own images,
that they avoid its support, is idempotence, which the reduced accumulator gives
(`unify_img_not_mem_dom`).

There being one index (`Subsingleton ι`, the chapter's setting), unifying two values is unifying
their components (`isubst_diag_eq_iff`), so the problem handed to layer 2 is a single equation.
-/

/-- The variables of the unification problem a pair of values poses, at one index, are the two
values' own — there being one index. -/
theorem mem_vars_of_mem_eqnVars_single [Subsingleton ι] {τ : S.Srt} (u v : Val S α ι τ) (i₀ : ι)
    {p : Sigma α} (hp : p ∈ eqnVars [(⟨τ, u i₀, v i₀⟩ : Rule S α)]) :
    p ∈ Val.vars u ∪ Val.vars v := by
  rw [eqnVars_cons, eqnVars_nil] at hp
  simp only [Finset.union_empty, Finset.mem_union] at hp
  rcases hp with hp | hp
  · exact Or.inl (by rw [vars_eq_varFinset u i₀]; exact hp)
  · exact Or.inr (by rw [vars_eq_varFinset v i₀]; exact hp)

section Constrain

variable [DecidableEq S.Op] [Inhabited ι]

/-- The unification problem an equation poses: one equation, there being one index. -/
def eqnOf {τ : S.Srt} (u v : Val S α ι τ) : Eqns S α := [⟨τ, u default, v default⟩]

/-- **`Constrain` at a given position**, if the rule applies there. -/
def constrainAt (fuel : Nat) (Γ₁ : XSystem S α ι) {τ : S.Srt} (u v : Val S α ι τ)
    (Γ₂ : XSystem S α ι) : List (XSystem S α ι) :=
  match unify fuel (eqnOf u v) [] with
  | .success σ =>
    if (∀ p ∈ Assoc.dom σ, p ∉ xIntroFinset (Γ₁ ++ XItem.eq u v :: Γ₂)) ∧
        (∀ p ∈ Assoc.dom σ, ∀ q ∈ (Assoc.toSubst σ p.1 p.2).varFinset,
          q ∉ xSolvedFinset (Γ₁ ++ XItem.eq u v :: Γ₂)) ∧
        (∀ p ∈ Assoc.dom σ, p ∉ xSolvedFinset (Γ₁ ++ Γ₂ ++ [XItem.norm u]))
    then [xSubstFo (Assoc.toSubst σ) (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++
      xRecordsFo (Assoc.dom σ) (Assoc.toSubst σ)]
    else []
  | _ => []

theorem constrainAt_success {fuel : Nat} {Γ₁ : XSystem S α ι} {τ : S.Srt} {u v : Val S α ι τ}
    {Γ₂ : XSystem S α ι} {σ : Assoc S α} (h : unify fuel (eqnOf u v) [] = .success σ) :
    constrainAt fuel Γ₁ u v Γ₂ =
      (if (∀ p ∈ Assoc.dom σ, p ∉ xIntroFinset (Γ₁ ++ XItem.eq u v :: Γ₂)) ∧
          (∀ p ∈ Assoc.dom σ, ∀ q ∈ (Assoc.toSubst σ p.1 p.2).varFinset,
            q ∉ xSolvedFinset (Γ₁ ++ XItem.eq u v :: Γ₂)) ∧
          (∀ p ∈ Assoc.dom σ, p ∉ xSolvedFinset (Γ₁ ++ Γ₂ ++ [XItem.norm u]))
        then [xSubstFo (Assoc.toSubst σ) (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++
          xRecordsFo (Assoc.dom σ) (Assoc.toSubst σ)]
        else []) := by
  rw [constrainAt, h]

/-- **The enumerator**: every equation of the system. -/
def stepConstrain (fuel : Nat) (Γ : XSystem S α ι) : List (XSystem S α ι) := by
  exact (splits Γ).flatMap fun s =>
    match s.2.1 with
    | .eq u v => constrainAt fuel s.1 u v s.2.2
    | _ => []

theorem stepConstrain_eq (fuel : Nat) (Γ : XSystem S α ι) :
    stepConstrain fuel Γ = (splits Γ).flatMap fun s =>
      match s.2.1 with
      | .eq u v => constrainAt fuel s.1 u v s.2.2
      | _ => [] := rfl


theorem constrainAt_fail {fuel : Nat} {Γ₁ : XSystem S α ι} {τ : S.Srt} {u v : Val S α ι τ}
    {Γ₂ : XSystem S α ι} (h : unify fuel (eqnOf u v) [] = .fail) :
    constrainAt fuel Γ₁ u v Γ₂ = [] := by
  rw [constrainAt, h]

theorem constrainAt_outOfFuel {fuel : Nat} {Γ₁ : XSystem S α ι} {τ : S.Srt} {u v : Val S α ι τ}
    {Γ₂ : XSystem S α ι} (h : unify fuel (eqnOf u v) [] = .outOfFuel) :
    constrainAt fuel Γ₁ u v Γ₂ = [] := by
  rw [constrainAt, h]

/-- **Soundness.** -/
theorem constrainAt_sound [Kinds S] [Subsingleton ι] {R : Rules S α} {fuel : Nat}
    {Γ₁ : XSystem S α ι} {τ : S.Srt} {u v : Val S α ι τ} {Γ₂ Δ : XSystem S α ι}
    (h : Δ ∈ constrainAt fuel Γ₁ u v Γ₂) : XMainStep R (Γ₁ ++ XItem.eq u v :: Γ₂) Δ := by
  cases hu : unify fuel (eqnOf u v) [] with
  | fail => rw [constrainAt_fail hu] at h; exact absurd h (by simp)
  | outOfFuel => rw [constrainAt_outOfFuel hu] at h; exact absurd h (by simp)
  | success σ =>
    rw [constrainAt_success hu] at h
    split at h
    case isFalse => exact absurd h (by simp)
    case isTrue htest =>
      obtain ⟨hintro, himgsol, hfosol⟩ := htest
      rw [List.mem_singleton] at h
      subst h
      obtain ⟨hmgu, -, himgIn, -, -⟩ := unify_spec hu
      refine XMainStep.constrain (R := R) ?_ ?_ ?_ ?_ (unify_dom_nodup hu) ?_ ?_ ?_ ?_
      · exact (isubst_diag_eq_iff (default : ι)).mpr
          (hmgu.unifies _ (List.mem_cons_self ..))
      · intro p hp
        refine Assoc.toSubst_eq_var_of_not_mem_dom fun hc => ?_
        exact hfosol p hc (mem_xSolvedFinset.mpr hp)
      · exact fun p hp => Assoc.toSubst_eq_var_of_not_mem_dom hp
      · exact fun p hp => mem_vars_of_mem_eqnVars_single u v default (unify_dom_subset hu hp)
      · exact fun p hp => fun hc => hintro p hp (mem_xIntroFinset.mpr hc)
      · exact fun p hp q hq => ⟨unify_img_not_mem_dom hu hp hq,
          fun hc => himgsol p hp q hq (mem_xSolvedFinset.mpr hc)⟩
      · exact fun p hp q hq => mem_vars_of_mem_eqnVars_single u v default
          (himgIn p (unify_dom_subset hu hp) q hq)
      · intro i
        rw [val_apply_eq u i (default : ι), val_apply_eq v i (default : ι)]
        exact hmgu


/-- **Soundness of the enumerator.** -/
theorem stepConstrain_sound [Kinds S] [Subsingleton ι] {R : Rules S α} {fuel : Nat}
    {Γ Δ : XSystem S α ι} (h : Δ ∈ stepConstrain fuel Γ) : XMainStep R Γ Δ := by
  rw [stepConstrain_eq, List.mem_flatMap] at h
  obtain ⟨s, hs, h⟩ := h
  have hΓ : Γ = s.1 ++ s.2.1 :: s.2.2 := eq_of_mem_splits hs
  rw [hΓ]
  obtain ⟨Γ₁, it, Γ₂⟩ := s
  cases it with
  | eq u v => exact constrainAt_sound h
  | _ => exact absurd h (by simp)

/-! ### What completeness says here

`Constrain` **branches on the nose**: its unifier is not merely some most general unifier but is
*determined* by the equation and by the list `xs` of records, because both of `Mgu.eq_of_suppIn`'s
hypotheses are premises of the rule — the support is `xs`, and the images avoid it. So at the list
the enumerator itself records there is nothing to choose, and completeness is an equality rather
than a covering.

What the general statement still owes is the *choice of that list*. The rule allows any `xs` whose
complement `μ` fixes, so it allows a longer one — padded with records `x ↦ x` for variables the
unifier does not move — and it allows the other orientation of a variable-variable equation, which
is a different unifier related to this one by a renaming. The thesis' own notation `supp(σ)σ` means
the first is not intended (finding 134 reads it that way), and §2.2's orientation convention pins
the second; the enumerator records exactly the support and fixes an orientation, so the statement
below is the rule read at the thesis' intended datum. The covering statement for an arbitrary `xs`
is `XRenEq`-shaped and belongs with the other nine rules' coverings.
-/

/-- **Completeness at the record list the enumerator makes.** -/
theorem constrainAt_complete [Subsingleton ι] {fuel : Nat} {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt}
    {u v : Val S α ι τ} {μ : Subst S α α} {σ : Assoc S α}
    (hu : unify fuel (eqnOf u v) [] = .success σ) (hmgu : Mgu μ (eqnOf u v))
    (hsupp : ∀ p : Sigma α, p ∉ Assoc.dom σ → μ p.1 p.2 = Term.var p.2)
    (himgdom : ∀ p ∈ Assoc.dom σ, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ Assoc.dom σ)
    (hintro : ∀ p ∈ Assoc.dom σ, p ∉ xIntro (Γ₁ ++ XItem.eq u v :: Γ₂))
    (himgsol : ∀ p ∈ Assoc.dom σ, ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∉ xSolved (Γ₁ ++ XItem.eq u v :: Γ₂))
    (hfo : FoOk μ (Γ₁ ++ Γ₂ ++ [XItem.norm u])) :
    xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo (Assoc.dom σ) μ
      ∈ constrainAt fuel Γ₁ u v Γ₂ := by
  obtain rfl : μ = Assoc.toSubst σ := funext fun υ => funext fun x =>
    hmgu.eq_of_suppIn (unify_spec hu).1 hsupp
      (fun p hp => Assoc.toSubst_eq_var_of_not_mem_dom hp) himgdom ⟨υ, x⟩
  rw [constrainAt_success hu]
  split
  · exact List.mem_singleton.mpr rfl
  · next hc =>
    exact absurd ⟨fun p hp hm => hintro p hp (mem_xIntroFinset.mp hm),
      fun p hp q hq hm => himgsol p hp q hq (mem_xSolvedFinset.mp hm),
      fun p hp hm => unify_moves_dom hu hp (hfo p (mem_xSolvedFinset.mp hm))⟩ hc

/-! ### The unifier the construction records

`exists_unifier_of_isubst_eq` builds the datum a rule that unifies needs from `exists_mgu`, an
abstract existence: *some* most general unifier, with *some* listing of its support. Finding 140
says that is not enough for the search, which records the support the way layer 2's algorithm
produces it; and the two readings may differ by more than an order, a variable-variable equation
having two unifiers, one per orientation.

So the construction has to take layer 2's own answer, and this is that reading of
`exists_unifier_of_isubst_eq`: the same list of side conditions, at the substitution and the record
list `unify` computes. The fuel is a bound rather than a parameter (`unify_mono`), which is what
lets one supply serve every step of a derivation.
-/

/-- **The unifier the rules ask for is one layer 2 computes**, as soon as the assignment identifies
the two values: at every large enough fuel the algorithm answers with a most general unifier, whose
support and images lie inside the two values' variables (§4.1's convention in both halves), whose
records are listed without repetition, and which the assignment absorbs. -/
theorem exists_unify_of_isubst_eq [Subsingleton ι] {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    {τ : S.Srt} {u v : Val S α ι τ} (heq : Val.isubst lv u = Val.isubst lv v) :
    ∃ (N : Nat) (σ : Assoc S α), (∀ n, N ≤ n → unify n (eqnOf u v) [] = .success σ) ∧
      Val.isubst (diag (Assoc.toSubst σ)) u = Val.isubst (diag (Assoc.toSubst σ)) v ∧
      (∀ p : Sigma α, p ∉ Assoc.dom σ → Assoc.toSubst σ p.1 p.2 = Term.var p.2) ∧
      (∀ p ∈ Assoc.dom σ, p ∈ Val.vars u ∪ Val.vars v) ∧ (Assoc.dom σ).Nodup ∧
      (∀ p ∈ Assoc.dom σ, ∀ q ∈ (Assoc.toSubst σ p.1 p.2).varFinset, q ∉ Assoc.dom σ) ∧
      (∀ p ∈ Assoc.dom σ, ∀ q ∈ (Assoc.toSubst σ p.1 p.2).varFinset,
        q ∈ Val.vars u ∪ Val.vars v) ∧
      compFo (Assoc.toSubst σ) lv = lv ∧
      ∀ i : ι, Mgu (Assoc.toSubst σ) [(⟨τ, u i, v i⟩ : Rule S α)] := by
  -- the assignment unifies the problem, read at the one index
  have hunif : ∀ i : ι, UnifiesAll (fun υ y => lv υ y i) (eqnOf u v) := by
    intro i e he
    rw [eqnOf, List.mem_singleton] at he
    subst he
    rw [show (fun (υ : S.Srt) (z : α υ) => lv υ z i) = fun υ z => lv υ z (default : ι) from
      funext fun υ => funext fun z => by rw [Subsingleton.elim i (default : ι)]]
    exact (isubst_eq_iff (default : ι)).mp heq
  -- so some fuel answers, and what it answers is not a failure
  obtain ⟨N, hN⟩ := exists_unify (eqnVars (eqnOf u v)).card (eqnOf u v) [] le_rfl
  cases hans : unify N (eqnOf u v) [] with
  | outOfFuel => exact absurd hans hN
  | fail =>
    exact absurd ⟨hunif (default : ι), solves_nil _⟩
      (unify_fail N (eqnOf u v) [] hans fun υ y => lv υ y (default : ι))
  | success σ =>
    obtain ⟨hmgu, -, himgIn, -, -⟩ := unify_spec hans
    refine ⟨N, σ, fun n hn => unify_success_mono hn hans, ?_,
      fun p hp => Assoc.toSubst_eq_var_of_not_mem_dom hp,
      fun p hp => mem_vars_of_mem_eqnVars_single u v default (unify_dom_subset hans hp),
      unify_dom_nodup hans, fun p hp q hq => unify_img_not_mem_dom hans hp hq,
      fun p hp q hq =>
        mem_vars_of_mem_eqnVars_single u v default (himgIn p (unify_dom_subset hans hp) q hq),
      compFo_of_mgu hmgu hunif, fun i => ?_⟩
    · exact (isubst_diag_eq_iff (default : ι)).mpr (hmgu.unifies _ (List.mem_cons_self ..))
    · rw [val_apply_eq u i (default : ι), val_apply_eq v i (default : ι)]
      exact hmgu

/-- **The same for a *system* of value equations**, which is what the two `Context` rules unify:
their premise runs over the decomposition's `lᵢ`, and with one index each pair is one first-order
equation, so §2.2's algorithm applies to the list unchanged — and the records it makes are the list
those rules keep. -/
theorem exists_unify_of_isubst_eqs [Subsingleton ι] {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (es : List ((τ : S.Srt) × Val S α ι τ × Val S α ι τ))
    (heq : ∀ e ∈ es, Val.isubst lv e.2.1 = Val.isubst lv e.2.2) :
    ∃ (N : Nat) (σ : Assoc S α),
      (∀ n, N ≤ n → unify n
          (es.map fun e => (⟨e.1, e.2.1 (default : ι), e.2.2 (default : ι)⟩ : Rule S α)) []
        = .success σ) ∧
      (∀ e ∈ es, Val.isubst (diag (Assoc.toSubst σ)) e.2.1
        = Val.isubst (diag (Assoc.toSubst σ)) e.2.2) ∧
      (∀ p : Sigma α, p ∉ Assoc.dom σ → Assoc.toSubst σ p.1 p.2 = Term.var p.2) ∧
      (∀ p ∈ Assoc.dom σ, ∃ e ∈ es, p ∈ Val.vars e.2.1 ∪ Val.vars e.2.2) ∧
      (Assoc.dom σ).Nodup ∧
      (∀ p ∈ Assoc.dom σ, ∀ q ∈ (Assoc.toSubst σ p.1 p.2).varFinset, q ∉ Assoc.dom σ) ∧
      (∀ p ∈ Assoc.dom σ, ∀ q ∈ (Assoc.toSubst σ p.1 p.2).varFinset, ∃ e ∈ es,
        q ∈ Val.vars e.2.1 ∪ Val.vars e.2.2) ∧
      (∀ lv₂ : ∀ τ : S.Srt, α τ → Val S α ι τ,
        (∀ e ∈ es, Val.isubst lv₂ e.2.1 = Val.isubst lv₂ e.2.2) →
          compFo (Assoc.toSubst σ) lv₂ = lv₂) ∧
      ∀ i : ι, Mgu (Assoc.toSubst σ) (es.map fun e => (⟨e.1, e.2.1 i, e.2.2 i⟩ : Rule S α)) := by
  classical
  set eqs : Eqns S α :=
    es.map (fun e => (⟨e.1, e.2.1 (default : ι), e.2.2 (default : ι)⟩ : Rule S α)) with heqs
  have hmemvars : ∀ p : Sigma α,
      p ∈ eqnVars eqs ↔ ∃ e ∈ es, p ∈ Val.vars e.2.1 ∪ Val.vars e.2.2 := by
    rw [heqs]
    exact mem_eqnVars_map_iff es (default : ι)
  -- every assignment that identifies the pairs unifies the problem, read at the one index
  have hunif : ∀ lv₂ : ∀ τ : S.Srt, α τ → Val S α ι τ,
      (∀ e ∈ es, Val.isubst lv₂ e.2.1 = Val.isubst lv₂ e.2.2) → ∀ i : ι,
      UnifiesAll (fun υ y => lv₂ υ y i) eqs := by
    intro lv₂ heq₂ i e he
    rw [heqs] at he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    rw [show (fun (υ : S.Srt) (z : α υ) => lv₂ υ z i) = fun υ z => lv₂ υ z (default : ι) from
      funext fun υ => funext fun z => by rw [Subsingleton.elim i (default : ι)]]
    exact (isubst_eq_iff (default : ι)).mp (heq₂ e' he')
  obtain ⟨N, hN⟩ := exists_unify (eqnVars eqs).card eqs [] le_rfl
  cases hans : unify N eqs [] with
  | outOfFuel => exact absurd hans hN
  | fail =>
    exact absurd ⟨hunif lv heq (default : ι), solves_nil _⟩
      (unify_fail N eqs [] hans fun υ y => lv υ y (default : ι))
  | success σ =>
    obtain ⟨hmgu, -, himgIn, -, -⟩ := unify_spec hans
    refine ⟨N, σ, fun n hn => unify_success_mono hn hans, fun e he => ?_,
      fun p hp => Assoc.toSubst_eq_var_of_not_mem_dom hp,
      fun p hp => (hmemvars p).mp (unify_dom_subset hans hp),
      unify_dom_nodup hans, fun p hp q hq => unify_img_not_mem_dom hans hp hq,
      fun p hp q hq => (hmemvars q).mp (himgIn p (unify_dom_subset hans hp) q hq),
      fun lv₂ heq₂ => compFo_of_mgu hmgu (hunif lv₂ heq₂), fun i => ?_⟩
    · refine (isubst_diag_eq_iff (default : ι)).mpr
        (hmgu.unifies (⟨e.1, e.2.1 (default : ι), e.2.2 (default : ι)⟩ : Rule S α) ?_)
      rw [heqs]
      exact List.mem_map.mpr ⟨e, he, rfl⟩
    · rw [Subsingleton.elim i (default : ι), ← heqs]
      exact hmgu



/-- **And on a *matching* problem its answer fixes the system.** This is the premise `hμfix` that
only the two `Context` rules carry, read at the computed unifier: when the pairs have a common
matcher — each left side's instance being the right side — §2.2's algorithm records only variables
of the left sides (`unify_dom_notMem_of_match`), and those are the rule's, fresh for the system. -/
theorem toSubst_eq_var_of_match [Subsingleton ι] {V : Set (Sigma α)} {σ : Assoc S α} {n : Nat}
    (es : List ((τ : S.Srt) × Val S α ι τ × Val S α ι τ))
    (hans : unify n
        (es.map fun e => (⟨e.1, e.2.1 (default : ι), e.2.2 (default : ι)⟩ : Rule S α)) []
      = .success σ)
    (hlhs : ∀ e ∈ es, ∀ p ∈ Val.vars e.2.1, p ∉ V)
    (hrhs : ∀ e ∈ es, ∀ p ∈ Val.vars e.2.2, p ∈ V)
    (hmatch : ∃ ν : Subst S α α, ∀ e ∈ es,
      (e.2.1 (default : ι)).subst ν = e.2.2 (default : ι)) :
    ∀ p ∈ V, Assoc.toSubst σ p.1 p.2 = Term.var p.2 := by
  classical
  obtain ⟨ν, hν⟩ := hmatch
  -- the matcher trimmed to the identity on the system, which the left sides do not see
  obtain ⟨ν', hν'fix, hν'out⟩ : ∃ ν' : Subst S α α,
      (∀ p : Sigma α, p ∈ V → ν' p.1 p.2 = Term.var p.2) ∧
      ∀ p : Sigma α, p ∉ V → ν' p.1 p.2 = ν p.1 p.2 := by
    refine ⟨fun τ z => if (⟨τ, z⟩ : Sigma α) ∈ V then Term.var z else ν τ z, fun p hp => ?_,
      fun p hp => ?_⟩
    · dsimp only
      split_ifs with hc
      · rfl
      · exact absurd hp hc
    · dsimp only
      split_ifs with hc
      · exact absurd hc hp
      · rfl
  have hν'rhs : ∀ e ∈ es, (e.2.2 (default : ι)).subst ν' = e.2.2 (default : ι) :=
    fun e he => Term.subst_eq_self_of_eq_var fun p hp => hν'fix p (hrhs e he p (by
      rw [vars_eq_varFinset e.2.2 (default : ι)]
      exact hp))
  have hν'lhs : ∀ e ∈ es, (e.2.1 (default : ι)).subst ν' = (e.2.1 (default : ι)).subst ν :=
    fun e he => Term.subst_congr fun p hp =>
      hν'out p (hlhs e he p (by rw [vars_eq_varFinset e.2.1 (default : ι)]; exact hp))
  -- so it is a unifier of the problem the algorithm answers, and fixes every right side
  have hunif : UnifiesAll ν'
      (es.map fun e => (⟨e.1, e.2.1 (default : ι), e.2.2 (default : ι)⟩ : Rule S α)) := by
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    change (e'.2.1 (default : ι)).subst ν' = (e'.2.2 (default : ι)).subst ν'
    rw [hν'lhs e' he', hν'rhs e' he', hν e' he']
  have hrhs' : ∀ e ∈ (es.map fun e => (⟨e.1, e.2.1 (default : ι), e.2.2 (default : ι)⟩ :
      Rule S α)), ∀ p ∈ e.2.2.varFinset, p ∈ V := by
    intro e he p hp
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact hrhs e' he' p (by rw [vars_eq_varFinset e'.2.2 (default : ι)]; exact hp)
  have hdom := unify_dom_notMem_of_match hν'fix n _ [] σ hans hunif hrhs' (by simp)
  exact fun p hp => Assoc.toSubst_eq_var_of_not_mem_dom fun hc => hdom p hc hp

end Constrain

/-- **`Imitate` read at a value given by an equation**, which is the form a caller has: the rule
matches the value against a diagonal application, and an item of the system is not definitionally
of that shape. -/
theorem XStep.imitate' [Kinds S] {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {t : Val S α ι τ}
    {f : S.Op} (hf : S.resSort f = τ) (hpub : Kinds.Pub f)
    (Xs : (i : Fin (S.arity f)) → α (S.argSort f i))
    (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i))
    (ht : t = fun j => Term.app f hf fun i => ts i j)
    (hXs : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉ xVars (Γ₁ ++ XItem.ded X t :: Γ₂))
    (hXsnd : ∀ i j, (⟨S.argSort f i, Xs i⟩ : Sigma α) = ⟨S.argSort f j, Xs j⟩ → i = j) :
    XStep (Γ₁ ++ XItem.ded X t :: Γ₂)
      (some (xSubstSo (oneSubst X (.app f hf fun i => .var (Xs i)))
        (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (.app f hf fun i => .var (Xs i)) :: Γ₂))) := by
  subst ht
  exact XStep.imitate hf hpub Xs ts hXs hXsnd

/-! ## Imitate

The third rule, and the first that **invents** variables. The item's value must be an application of
a *public* symbol, read diagonally; the arguments become the values of as many new constraints, at
the same position so that they keep the arity, and the variables that ask for them come from the
supply of `Compute/Fresh.lean`. That is what discharges §4.1's reservation instead of assuming it:
the variables are a function of the system, and `freshFam_notMem` is the condition the rule asks
for.
-/

section Imitate

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [Fresh S α] [Inhabited ι]

/-- **The step itself**, at an item whose value is already decomposed. -/
def imitateOne (V : Finset (Sigma α)) (Γ₁ : XSystem S α ι) {τ : S.Srt} (X : α τ) {f : S.Op}
    (hf : S.resSort f = τ) (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i))
    (Γ₂ : XSystem S α ι) : List (XSystem S α ι) :=
  if Kinds.Pub f then
    [xSubstSo (oneSubst X (.app f hf fun i => .var (freshFam V (fun i => S.argSort f i) i)))
      (Γ₁ ++ (List.ofFn fun i => XItem.ded (freshFam V (fun i => S.argSort f i) i) (ts i)) ++
        XItem.solSo X
          (.app f hf fun i => .var (freshFam V (fun i => S.argSort f i) i)) :: Γ₂)]
  else []

/-- **`Imitate` at a given position**, if the rule applies there. -/
def imitateAt (V : Finset (Sigma α)) (Γ₁ : XSystem S α ι) (it : XItem S α ι)
    (Γ₂ : XSystem S α ι) : List (XSystem S α ι) := by
  cases it with
  | ded X t =>
    exact match t default with
      | .var _ => []
      | .app f hf args => imitateOne V Γ₁ X hf (fun i _ => args i) Γ₂
  | _ => exact []

/-- Its equation at a constraint on a diagonal application. -/
theorem imitateAt_ded_app (V : Finset (Sigma α)) (Γ₁ : XSystem S α ι) {τ : S.Srt} (X : α τ)
    {f : S.Op} (hf : S.resSort f = τ)
    (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)) (Γ₂ : XSystem S α ι) :
    imitateAt V Γ₁ (XItem.ded X fun j => Term.app f hf fun i => ts i j) Γ₂
      = imitateOne V Γ₁ X hf (fun i (_ : ι) => ts i default) Γ₂ := by
  simp [imitateAt]

/-- **Soundness at a position.** -/
theorem imitateAt_sound [Subsingleton ι] {V : Finset (Sigma α)} {Γ₁ Γ₂ : XSystem S α ι}
    {it : XItem S α ι} {Δ : XSystem S α ι}
    (hV : ∀ p ∈ xVars (Γ₁ ++ it :: Γ₂), p ∈ V) (h : Δ ∈ imitateAt V Γ₁ it Γ₂) :
    XStep (Γ₁ ++ it :: Γ₂) (some Δ) := by
  cases it with
  | ded X t =>
    have ht : t = fun _ => t default := val_eq_diag t default
    cases hd : t default with
    | var y =>
      rw [show imitateAt V Γ₁ (XItem.ded X t) Γ₂ = [] by simp only [imitateAt, hd]] at h
      exact absurd h (by simp)
    | app f hf args =>
      have hts : t = fun j => Term.app f hf fun i => (fun i (_ : ι) => args i) i j := by
        rw [ht, hd]
      rw [show imitateAt V Γ₁ (XItem.ded X t) Γ₂
          = imitateOne V Γ₁ X hf (fun i (_ : ι) => args i) Γ₂ by
        simp only [imitateAt, hd]] at h
      rw [imitateOne] at h
      split at h
      case isFalse => exact absurd h (by simp)
      case isTrue hpub =>
        rw [List.mem_singleton] at h
        subst h
        exact XStep.imitate' hf hpub _ _ hts
          (fun i hc => freshFam_notMem _ V i (hV _ hc)) (freshFam_inj _ V)
  | _ => exact absurd h (by simp [imitateAt])

variable [Fintype ι]

/-- **The enumerator**: every constraint of the system. -/
def stepImitate (Γ : XSystem S α ι) : List (XSystem S α ι) :=
  (splits Γ).flatMap fun s => imitateAt (xVarsFinset Γ) s.1 s.2.1 s.2.2

/-- **Soundness.** -/
theorem stepImitate_sound [Subsingleton ι] {Γ Δ : XSystem S α ι} (h : Δ ∈ stepImitate Γ) :
    XStep Γ (some Δ) := by
  rw [stepImitate, List.mem_flatMap] at h
  obtain ⟨s, hs, h⟩ := h
  have hΓ : Γ = s.1 ++ s.2.1 :: s.2.2 := eq_of_mem_splits hs
  rw [hΓ] at h ⊢
  exact imitateAt_sound (fun p hp => mem_xVarsFinset.mpr hp) h

end Imitate

/-- **`Project` read at a value given by an equation**, as `XStep.fail'` and `XStep.imitate'`
are. -/
theorem XStep.project' [Kinds S] {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {tX t : Val S α ι τ}
    {M : Term S α τ} {f : S.Op} (hf : S.resSort f = τ)
    (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)) {μ : Subst S α α}
    {xs : List (Sigma α)} (ht : tX = fun j => Term.app f hf fun i => ts i j)
    (hrule : XRule (Γ₁ ++ XItem.ded X tX :: Γ₂) M t)
    (hleg : XRecipeOpen Γ₁ M) (hX : (⟨τ, X⟩ : Sigma α) ∉ M.varFinset)
    (hcovt : Val.vars t ⊆ xCovered Γ₁)
    (hunif : Val.isubst (diag μ) t = Val.isubst (diag μ) tX)
    (hμ : FoOk μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = .var p.2)
    (hxs : ∀ p ∈ xs, p ∈ Val.vars t ∪ Val.vars tX) (hxsnd : xs.Nodup)
    (hxsfresh : ∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ XItem.ded X tX :: Γ₂))
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧
      q ∉ xSolved (Γ₁ ++ XItem.ded X tX :: Γ₂))
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ Val.vars t ∪ Val.vars tX)
    (hmgu : ∀ i : ι, Mgu μ [(⟨τ, t i, tX i⟩ : Rule S α)]) :
    XStep (Γ₁ ++ XItem.ded X tX :: Γ₂)
      (some (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
        xRecordsFo xs μ)) := by
  subst ht
  exact XStep.project hf ts hrule hleg hX hcovt hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars
    hmgu

/-! ## Project

The fourth rule, and the one that puts the most on the enumerator: an environment rule of the system
whose term unifies with the constraint's, with the rule's recipe legal at the constraint's position.
Three of its premises are about the recipe and the value rather than the unifier — legality, that
the constraint's own variable does not occur in the recipe, and that the value's variables are
covered by what comes before — and all three are decidable, legality because a term's symbols are a
finite set with an `↔` to `Occurs` (`decidableXRecipeOpen`).

The constraint's value has to be an application: a constraint on a variable is pre-resolved and no
pre-resolution rule fires at it. The enumerator only needs that as a **guard**, not as data, so it
tests it with a `Bool` and the proof recovers the decomposition.
-/

section Project

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Op] [Inhabited ι]
  [Fintype ι]

/-- **The step itself**, with everything at one sort and the unifier found. -/
def projectOne (fuel : Nat) (Γ Γ₁ : XSystem S α ι) {τ : S.Srt} (X : α τ) (tX : Val S α ι τ)
    (M : Term S α τ) (t : Val S α ι τ) (Γ₂ : XSystem S α ι) : List (XSystem S α ι) :=
  match unify fuel [⟨τ, t default, tX default⟩] [] with
  | .success σ =>
    if XRecipeOpen Γ₁ M ∧ (⟨τ, X⟩ : Sigma α) ∉ M.varFinset ∧
        (∀ p ∈ Val.varsFinset t, p ∈ xCoveredFinset Γ₁) ∧
        (∀ p ∈ Assoc.dom σ, p ∉ xIntroFinset Γ) ∧
        (∀ p ∈ Assoc.dom σ, ∀ q ∈ (Assoc.toSubst σ p.1 p.2).varFinset, q ∉ xSolvedFinset Γ) ∧
        (∀ p ∈ Assoc.dom σ, p ∉ xSolvedFinset
          (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)))
    then [xSubstFo (Assoc.toSubst σ)
      (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
        xRecordsFo (Assoc.dom σ) (Assoc.toSubst σ)]
    else []
  | _ => []

theorem projectOne_success {fuel : Nat} {Γ Γ₁ : XSystem S α ι} {τ : S.Srt} {X : α τ}
    {tX : Val S α ι τ} {M : Term S α τ} {t : Val S α ι τ} {Γ₂ : XSystem S α ι} {σ : Assoc S α}
    (h : unify fuel [⟨τ, t default, tX default⟩] [] = .success σ) :
    projectOne fuel Γ Γ₁ X tX M t Γ₂ =
      (if XRecipeOpen Γ₁ M ∧ (⟨τ, X⟩ : Sigma α) ∉ M.varFinset ∧
          (∀ p ∈ Val.varsFinset t, p ∈ xCoveredFinset Γ₁) ∧
          (∀ p ∈ Assoc.dom σ, p ∉ xIntroFinset Γ) ∧
          (∀ p ∈ Assoc.dom σ, ∀ q ∈ (Assoc.toSubst σ p.1 p.2).varFinset, q ∉ xSolvedFinset Γ) ∧
          (∀ p ∈ Assoc.dom σ, p ∉ xSolvedFinset
            (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)))
        then [xSubstFo (Assoc.toSubst σ)
          (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
            xRecordsFo (Assoc.dom σ) (Assoc.toSubst σ)]
        else []) := by
  rw [projectOne, h]

theorem projectOne_fail {fuel : Nat} {Γ Γ₁ : XSystem S α ι} {τ : S.Srt} {X : α τ}
    {tX : Val S α ι τ} {M : Term S α τ} {t : Val S α ι τ} {Γ₂ : XSystem S α ι}
    (h : unify fuel [⟨τ, t default, tX default⟩] [] = .fail) :
    projectOne fuel Γ Γ₁ X tX M t Γ₂ = [] := by
  rw [projectOne, h]

theorem projectOne_outOfFuel {fuel : Nat} {Γ Γ₁ : XSystem S α ι} {τ : S.Srt} {X : α τ}
    {tX : Val S α ι τ} {M : Term S α τ} {t : Val S α ι τ} {Γ₂ : XSystem S α ι}
    (h : unify fuel [⟨τ, t default, tX default⟩] [] = .outOfFuel) :
    projectOne fuel Γ Γ₁ X tX M t Γ₂ = [] := by
  rw [projectOne, h]

/-! ### What completeness says here

`Project` **branches on the nose** for the same reason `Constrain` does: its unifier is determined
by the equation and by the list of records, both of `Mgu.eq_of_suppIn`'s hypotheses being premises
of the rule. So at the position, the environment rule and the record list the rule itself names,
the enumerator's list contains the rule's own conclusion.
-/

/-- **Completeness at the record list the enumerator makes.** -/
theorem projectOne_complete [Subsingleton ι] {fuel : Nat} {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt}
    {X : α τ} {tX : Val S α ι τ} {M : Term S α τ} {t : Val S α ι τ} {μ : Subst S α α}
    {σ : Assoc S α}
    (hu : unify fuel [(⟨τ, t default, tX default⟩ : Rule S α)] [] = .success σ)
    (hmgu : Mgu μ [(⟨τ, t default, tX default⟩ : Rule S α)])
    (hsupp : ∀ p : Sigma α, p ∉ Assoc.dom σ → μ p.1 p.2 = Term.var p.2)
    (himgdom : ∀ p ∈ Assoc.dom σ, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ Assoc.dom σ)
    (hleg : XRecipeOpen Γ₁ M) (hX : (⟨τ, X⟩ : Sigma α) ∉ M.varFinset)
    (hcovt : Val.vars t ⊆ xCovered Γ₁)
    (hintro : ∀ p ∈ Assoc.dom σ, p ∉ xIntro (Γ₁ ++ XItem.ded X tX :: Γ₂))
    (himgsol : ∀ p ∈ Assoc.dom σ, ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∉ xSolved (Γ₁ ++ XItem.ded X tX :: Γ₂))
    (hμ : FoOk μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))) :
    xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
        xRecordsFo (Assoc.dom σ) μ
      ∈ projectOne fuel (Γ₁ ++ XItem.ded X tX :: Γ₂) Γ₁ X tX M t Γ₂ := by
  obtain rfl : μ = Assoc.toSubst σ := funext fun υ => funext fun x =>
    hmgu.eq_of_suppIn (unify_spec hu).1 hsupp
      (fun p hp => Assoc.toSubst_eq_var_of_not_mem_dom hp) himgdom ⟨υ, x⟩
  rw [projectOne_success hu]
  split
  · exact List.mem_singleton.mpr rfl
  · next hc =>
    refine absurd ⟨hleg, hX, ?_, ?_, ?_, ?_⟩ hc
    · exact fun p hp => mem_xCoveredFinset.mpr (hcovt (Val.mem_vars_of_mem_varsFinset hp))
    · exact fun p hp hm => hintro p hp (mem_xIntroFinset.mp hm)
    · exact fun p hp q hq hm => himgsol p hp q hq (mem_xSolvedFinset.mp hm)
    · exact fun p hp hm => unify_moves_dom hu hp (hμ p (mem_xSolvedFinset.mp hm))

variable [DecidableEq S.Srt]

/-- **`Project` at a position and an environment rule**, if the rule applies there. -/
def projectAt (fuel : Nat) (Γ Γ₁ : XSystem S α ι) (itX itR : XItem S α ι)
    (Γ₂ : XSystem S α ι) : List (XSystem S α ι) :=
  match itX, itR with
  | .ded (τ := τX) X tX, .know (τ := τR) M t =>
    if isApp (tX default) then
      if h : τR = τX then
        projectOne fuel Γ Γ₁ X tX (cast (congrArg (Term S α) h) M)
          (cast (congrArg (Val S α ι) h) t) Γ₂
      else []
    else []
  | _, _ => []

/-- Its equation at an environment rule of the constraint's own sort. -/
theorem projectAt_ded_know (fuel : Nat) (Γ Γ₁ : XSystem S α ι) {τ : S.Srt} (X : α τ)
    (tX : Val S α ι τ) (M : Term S α τ) (t : Val S α ι τ) (Γ₂ : XSystem S α ι) :
    projectAt fuel Γ Γ₁ (XItem.ded X tX) (XItem.know M t) Γ₂ =
      (if isApp (tX default) then projectOne fuel Γ Γ₁ X tX M t Γ₂ else []) := by
  simp [projectAt]


/-- And at an environment rule of another sort, where nothing applies. -/
theorem projectAt_ded_know_of_ne (fuel : Nat) (Γ Γ₁ : XSystem S α ι) {τX τR : S.Srt} (X : α τX)
    (tX : Val S α ι τX) (M : Term S α τR) (t : Val S α ι τR) (Γ₂ : XSystem S α ι)
    (h : τR ≠ τX) : projectAt fuel Γ Γ₁ (XItem.ded X tX) (XItem.know M t) Γ₂ = [] := by
  simp [projectAt, h]

/-- **Soundness at a position and an environment rule.** -/
theorem projectAt_sound [Subsingleton ι] {fuel : Nat} {Γ₁ Γ₂ : XSystem S α ι}
    {itX itR : XItem S α ι} {Δ : XSystem S α ι} (hR : itR ∈ Γ₁ ++ itX :: Γ₂)
    (h : Δ ∈ projectAt fuel (Γ₁ ++ itX :: Γ₂) Γ₁ itX itR Γ₂) :
    XStep (Γ₁ ++ itX :: Γ₂) (some Δ) := by
  cases itX with
  | @ded τX X tX =>
    cases itR with
    | @know τR M t =>
      by_cases hτ : τR = τX
      case neg => rw [projectAt_ded_know_of_ne _ _ _ _ _ _ _ _ hτ] at h; exact absurd h (by simp)
      case pos =>
        subst hτ
        rw [projectAt_ded_know] at h
        split at h
        case isFalse => exact absurd h (by simp)
        case isTrue happ =>
          cases hd : tX default with
          | var y => rw [hd] at happ; simp at happ
          | app f hf args =>
            cases hu : unify fuel [(⟨_, t default, tX default⟩ : Rule S α)] [] with
            | fail => rw [projectOne_fail hu] at h; exact absurd h (by simp)
            | outOfFuel => rw [projectOne_outOfFuel hu] at h; exact absurd h (by simp)
            | success σ =>
              rw [projectOne_success hu] at h
              split at h
              case isFalse => exact absurd h (by simp)
              case isTrue htests =>
                obtain ⟨hleg, hX, hcov, hintro, himgsol, hfosol⟩ := htests
                rw [List.mem_singleton] at h
                subst h
                obtain ⟨hmgu, -, himgIn, -, -⟩ := unify_spec hu
                have ht : tX = fun j => Term.app f hf fun i => (fun i (_ : ι) => args i) i j := by
                  rw [val_eq_diag tX default, hd]
                refine XStep.project' hf (fun i (_ : ι) => args i) ht hR hleg hX ?_ ?_ ?_
                  (fun p hp => Assoc.toSubst_eq_var_of_not_mem_dom hp) ?_ (unify_dom_nodup hu)
                  ?_ ?_ ?_ ?_
                · exact fun p hp => mem_xCoveredFinset.mp (hcov p (Val.mem_varsFinset hp))
                · exact (isubst_diag_eq_iff (default : ι)).mpr
                    (hmgu.unifies _ (List.mem_cons_self ..))
                · intro p hp
                  refine Assoc.toSubst_eq_var_of_not_mem_dom fun hc => ?_
                  exact hfosol p hc (mem_xSolvedFinset.mpr hp)
                · exact fun p hp => mem_vars_of_mem_eqnVars_single t tX default
                    (unify_dom_subset hu hp)
                · exact fun p hp hc => hintro p hp (mem_xIntroFinset.mpr hc)
                · exact fun p hp q hq => ⟨unify_img_not_mem_dom hu hp hq,
                    fun hc => himgsol p hp q hq (mem_xSolvedFinset.mpr hc)⟩
                · exact fun p hp q hq => mem_vars_of_mem_eqnVars_single t tX default
                    (himgIn p (unify_dom_subset hu hp) q hq)
                · intro i
                  rw [val_apply_eq t i (default : ι), val_apply_eq tX i (default : ι)]
                  exact hmgu
    | _ => exact absurd h (by simp [projectAt])
  | _ => exact absurd h (by simp [projectAt])

/-- **The enumerator**: every constraint of the system against every environment rule of it. -/
def stepProject (fuel : Nat) (Γ : XSystem S α ι) : List (XSystem S α ι) :=
  (splits Γ).flatMap fun s => Γ.flatMap fun itR => projectAt fuel Γ s.1 s.2.1 itR s.2.2

/-- **Soundness.** -/
theorem stepProject_sound [Subsingleton ι] {fuel : Nat} {Γ Δ : XSystem S α ι}
    (h : Δ ∈ stepProject fuel Γ) : XStep Γ (some Δ) := by
  rw [stepProject, List.mem_flatMap] at h
  obtain ⟨s, hs, h⟩ := h
  rw [List.mem_flatMap] at h
  obtain ⟨itR, hitR, h⟩ := h
  have hΓ : Γ = s.1 ++ s.2.1 :: s.2.2 := eq_of_mem_splits hs
  rw [hΓ] at h hitR ⊢
  exact projectAt_sound hitR h


/-- **And at the position and the environment rule the rule names**: the enumerator's list contains
the conclusion of every `Project` step whose unifier is the one the records determine. -/
theorem stepProject_complete [Subsingleton ι] {fuel : Nat} {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt}
    {X : α τ} {M : Term S α τ} {t : Val S α ι τ} {f : S.Op} (hf : S.resSort f = τ)
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)} {μ : Subst S α α} {σ : Assoc S α}
    (hR : XItem.know M t ∈ Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
    (hu : unify fuel [(⟨τ, t default,
      Term.app f hf fun i => ts i (default : ι)⟩ : Rule S α)] [] = .success σ)
    (hmgu : Mgu μ [(⟨τ, t default, Term.app f hf fun i => ts i (default : ι)⟩ : Rule S α)])
    (hsupp : ∀ p : Sigma α, p ∉ Assoc.dom σ → μ p.1 p.2 = Term.var p.2)
    (himgdom : ∀ p ∈ Assoc.dom σ, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ Assoc.dom σ)
    (hleg : XRecipeOpen Γ₁ M) (hX : (⟨τ, X⟩ : Sigma α) ∉ M.varFinset)
    (hcovt : Val.vars t ⊆ xCovered Γ₁)
    (hintro : ∀ p ∈ Assoc.dom σ,
      p ∉ xIntro (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (himgsol : ∀ p ∈ Assoc.dom σ, ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∉ xSolved (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hμ : FoOk μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))) :
    xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
        xRecordsFo (Assoc.dom σ) μ
      ∈ stepProject fuel (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) := by
  rw [stepProject, List.mem_flatMap]
  refine ⟨(Γ₁, XItem.ded X (fun j => Term.app f hf fun i => ts i j), Γ₂),
    mem_splits_of_eq .., ?_⟩
  rw [List.mem_flatMap]
  refine ⟨XItem.know M t, hR, ?_⟩
  rw [projectAt_ded_know]
  split
  · exact projectOne_complete hu hmgu hsupp himgdom hleg hX hcovt hintro himgsol hμ
  · next hc => exact absurd rfl hc

end Project

/-! ## Fail

The fifth rule, and the only one whose premise is a claim about *all* substitutions: the constraint
asks for a term whose head is private, and **no** environment rule meets it. What makes that
decidable is layer 2's three-valued answer — `fail` is a proof that there is no unifier, where
`outOfFuel` would prove nothing — together with the observation that a rule imposes no obligation
when one of the conditions `Project` would need of it already fails. So the test at one rule is a
disjunction: either it does not apply, or its term does not unify with the constraint's.

`Fail` answers `none`, so what it enumerates is not a list of systems but a **verdict**, and the
test is a `Bool` throughout.
-/

section Fail

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Op] [Inhabited ι]
  [Fintype ι]

/-- **What `Fail` asks of one environment rule**: either it does not apply at this constraint, or
its term does not unify with the constraint's. -/
def FailOne (fuel : Nat) (Γ₁ : XSystem S α ι) {τ : S.Srt} (X : α τ) (tX : Val S α ι τ)
    (M : Term S α τ) (t : Val S α ι τ) : Prop :=
  ¬ (XRecipeOpen Γ₁ M ∧ (⟨τ, X⟩ : Sigma α) ∉ M.varFinset ∧
      ∀ p ∈ Val.varsFinset t, p ∈ xCoveredFinset Γ₁) ∨
    (unify fuel [⟨τ, t default, tX default⟩] []).isFail = true

instance decidableFailOne {fuel : Nat} {Γ₁ : XSystem S α ι} {τ : S.Srt} {X : α τ}
    {tX : Val S α ι τ} {M : Term S α τ} {t : Val S α ι τ} :
    Decidable (FailOne fuel Γ₁ X tX M t) :=
  decidable_of_iff (¬ (XRecipeOpen Γ₁ M ∧ (⟨τ, X⟩ : Sigma α) ∉ M.varFinset ∧
      ∀ p ∈ Val.varsFinset t, p ∈ xCoveredFinset Γ₁) ∨
    (unify fuel [⟨τ, t default, tX default⟩] []).isFail = true) Iff.rfl

variable [DecidableEq S.Srt]

/-- The test at one item of the system. -/
def failAt (fuel : Nat) (Γ₁ : XSystem S α ι) {τ : S.Srt} (X : α τ) (tX : Val S α ι τ)
    (itR : XItem S α ι) : Bool := by
  cases itR with
  | @know τR M t =>
    exact if h : τR = τ then
        decide (FailOne fuel Γ₁ X tX (cast (congrArg (Term S α) h) M)
          (cast (congrArg (Val S α ι) h) t))
      else true
  | _ => exact true

theorem failAt_know (fuel : Nat) (Γ₁ : XSystem S α ι) {τ : S.Srt} (X : α τ) (tX : Val S α ι τ)
    (M : Term S α τ) (t : Val S α ι τ) :
    failAt fuel Γ₁ X tX (XItem.know M t) = decide (FailOne fuel Γ₁ X tX M t) := by
  simp [failAt]

/-- **Whether `Fail` applies at a constraint.** -/
def failsAt (fuel : Nat) (Γ Γ₁ : XSystem S α ι) (itX : XItem S α ι) : Bool := by
  cases itX with
  | ded X tX => exact headNotPub (tX default) && Γ.all fun itR => failAt fuel Γ₁ X tX itR
  | _ => exact false

theorem failsAt_ded (fuel : Nat) (Γ Γ₁ : XSystem S α ι) {τ : S.Srt} (X : α τ)
    (tX : Val S α ι τ) :
    failsAt fuel Γ Γ₁ (XItem.ded X tX)
      = (headNotPub (tX default) && Γ.all fun itR => failAt fuel Γ₁ X tX itR) := by
  simp [failsAt]


/-- **Completeness of the verdict, at the reading its test takes.** `Fail`'s premise quantifies over
the substitutions meeting the side conditions `Project` would impose, and the test does not look at
them — the paragraph above says where that gap is, and why it is empty where the chapter works. What
the test does catch is the premise read *without* them: if the constraint's head is private and
every environment rule of its sort either fails a positional condition or has no unifier with it,
the verdict fires. -/
theorem failsAt_complete {fuel : Nat} {Γ Γ₁ : XSystem S α ι} {τ : S.Srt} {X : α τ}
    {tX : Val S α ι τ} {f : S.Op} (hf : S.resSort f = τ)
    (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i))
    (ht : tX = fun j => Term.app f hf fun i => ts i j) (hnpub : ¬ Kinds.Pub f)
    (hno : ∀ (M : Term S α τ) (t : Val S α ι τ), XItem.know M t ∈ Γ →
      FailOne fuel Γ₁ X tX M t) :
    failsAt fuel Γ Γ₁ (XItem.ded X tX) = true := by
  rw [failsAt_ded, Bool.and_eq_true]
  refine ⟨?_, List.all_eq_true.mpr fun itR hitR => ?_⟩
  · rw [ht]
    simpa using hnpub
  · cases itR with
    | @know υ M t =>
      by_cases hυ : υ = τ
      · subst hυ
        rw [failAt_know, decide_eq_true_iff]
        exact hno M t hitR
      · simp [failAt, hυ]
    | _ => rfl

/-- **The verdict**: whether some constraint of the system fails. -/
def stepFail (fuel : Nat) (Γ : XSystem S α ι) : Bool :=
  (splits Γ).any fun s => failsAt fuel Γ s.1 s.2.1



/-- **And of the verdict for the system.** -/
theorem stepFail_complete {fuel : Nat} {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ}
    {tX : Val S α ι τ} {f : S.Op} (hf : S.resSort f = τ)
    (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i))
    (ht : tX = fun j => Term.app f hf fun i => ts i j) (hnpub : ¬ Kinds.Pub f)
    (hno : ∀ (M : Term S α τ) (t : Val S α ι τ),
      XItem.know M t ∈ Γ₁ ++ XItem.ded X tX :: Γ₂ → FailOne fuel Γ₁ X tX M t) :
    stepFail fuel (Γ₁ ++ XItem.ded X tX :: Γ₂) = true := by
  rw [stepFail, List.any_eq_true]
  exact ⟨(Γ₁, XItem.ded X tX, Γ₂), mem_splits_of_eq .., failsAt_complete hf ts ht hnpub hno⟩

/-- **Soundness**: the verdict is a proof that the system has no solution, which is what
`XStep … none` says. -/
theorem failsAt_sound [Subsingleton ι] {fuel : Nat} {Γ₁ Γ₂ : XSystem S α ι} {itX : XItem S α ι}
    (h : failsAt fuel (Γ₁ ++ itX :: Γ₂) Γ₁ itX = true) : XStep (Γ₁ ++ itX :: Γ₂) none := by
  cases itX with
  | ded X tX =>
    rw [failsAt_ded, Bool.and_eq_true] at h
    obtain ⟨hhead, hall⟩ := h
    cases hd : tX default with
    | var y => rw [hd] at hhead; simp at hhead
    | app f hf args =>
      rw [hd] at hhead
      simp only [headNotPub_app, Bool.not_eq_true', decide_eq_false_iff_not] at hhead
      have ht : tX = fun j => Term.app f hf fun i => (fun i (_ : ι) => args i) i j := by
        rw [val_eq_diag tX default, hd]
      refine XStep.fail' hf hhead (fun i (_ : ι) => args i) ht ?_
      intro M t hrule hleg hX hcov μ xs _ _ _ _ _ _ _ _
      have hfa := List.all_eq_true.mp hall (XItem.know M t) hrule
      rw [failAt_know, decide_eq_true_eq] at hfa
      rcases hfa with hc | hunif
      · exact absurd ⟨hleg, hX, fun p hp =>
          mem_xCoveredFinset.mpr (hcov (Val.mem_vars_of_mem_varsFinset hp))⟩ hc
      · intro heq
        rw [Answer.isFail_iff] at hunif
        refine unify_fail _ _ _ hunif μ ⟨?_, solves_nil μ⟩
        intro e he
        rw [List.mem_singleton] at he
        subst he
        exact (isubst_diag_eq_iff (default : ι)).mp heq
  | _ => exact absurd h (by simp [failsAt])

/-- **And the verdict for the system.** -/
theorem stepFail_sound [Subsingleton ι] {fuel : Nat} {Γ : XSystem S α ι}
    (h : stepFail fuel Γ = true) : XStep Γ none := by
  rw [stepFail, List.any_eq_true] at h
  obtain ⟨s, hs, h⟩ := h
  have hΓ : Γ = s.1 ++ s.2.1 :: s.2.2 := eq_of_mem_splits hs
  rw [hΓ] at h ⊢
  exact failsAt_sound h

/-- **And at a pre-resolved system it never fires.** `Fail` asks a constraint's right-hand side to
be an *application* with a private head, and pre-resolvedness asks every right-hand side to be a
*variable*, so the rule is one of the four a pre-resolved system has already saturated
(`not_xStep_of_preResolved`) rather than something to test for beside them — which is why the search
tests pre-resolvedness alone where a phase starts. -/
theorem stepFail_eq_false_of_preResolved [Subsingleton ι] {fuel : Nat} {Γ : XSystem S α ι}
    (hres : XPreResolved Γ) : stepFail fuel Γ = false := by
  cases h : stepFail fuel Γ with
  | false => rfl
  | true => exact absurd (stepFail_sound h) (not_xStep_of_preResolved hres)

end Fail

/-! ## Discard

The sixth rule, and the one that completes the priority phase. It is the only rule that **guesses a
recipe**, so it is the only one that needs the deduction relation searched rather than tested
(`Compute/Deduce.lean`): the rule fires when some recipe, legal earlier than the rule it removes,
already computes that rule's value out of the system's own facts.
-/

section Discard

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Op] [DecidableEq S.Srt]
  [Inhabited ι] [Fintype ι]

/-- **`Discard` at a given position**: every recipe that computes the rule's value and precedes its
own. -/
def discardAt (Γ₁ : XSystem S α ι) (itX : XItem S α ι) (Γ₂ : XSystem S α ι) :
    List (XSystem S α ι) := by
  cases itX with
  | know M t =>
    exact (deduce (factList (Γ₁ ++ Γ₂)) t).filterMap fun N =>
      if XRecipeOpen Γ₁ N ∧ XPrec (Γ₁ ++ XItem.know M t :: Γ₂) N M then
        some (Γ₁ ++ XItem.eqn [] N M :: Γ₂)
      else none
  | _ => exact []

theorem discardAt_know (Γ₁ : XSystem S α ι) {τ : S.Srt} (M : Term S α τ) (t : Val S α ι τ)
    (Γ₂ : XSystem S α ι) :
    discardAt Γ₁ (XItem.know M t) Γ₂ =
      (deduce (factList (Γ₁ ++ Γ₂)) t).filterMap fun N =>
        if XRecipeOpen Γ₁ N ∧ XPrec (Γ₁ ++ XItem.know M t :: Γ₂) N M then
          some (Γ₁ ++ XItem.eqn [] N M :: Γ₂)
        else none := by
  simp [discardAt]

/-- **Soundness at a position.** -/
theorem discardAt_sound [Subsingleton ι] {Γ₁ Γ₂ : XSystem S α ι} {itX : XItem S α ι}
    {Δ : XSystem S α ι} (h : Δ ∈ discardAt Γ₁ itX Γ₂) : XPrioStep (Γ₁ ++ itX :: Γ₂) Δ := by
  cases itX with
  | know M t =>
    rw [discardAt_know, List.mem_filterMap] at h
    obtain ⟨N, hN, hΔ⟩ := h
    split at hΔ
    case isFalse => exact absurd hΔ (by simp)
    case isTrue htests =>
      rw [Option.some.injEq] at hΔ
      subst hΔ
      exact XPrioStep.discard
        (XDed.mono (fun G hG => mem_factList hG) (deduce_sound hN)) htests.1 htests.2
  | _ => exact absurd h (by simp [discardAt])

/-- **And the same step read as a `Discard` step of its own**, which is the form a standard
derivation's phases are stated with. -/
theorem discardAt_discardStep [Subsingleton ι] {Γ₁ Γ₂ : XSystem S α ι} {itX : XItem S α ι}
    {Δ : XSystem S α ι} (h : Δ ∈ discardAt Γ₁ itX Γ₂) : XDiscardStep (Γ₁ ++ itX :: Γ₂) Δ := by
  cases itX with
  | know M t =>
    rw [discardAt_know, List.mem_filterMap] at h
    obtain ⟨N, hN, hΔ⟩ := h
    split at hΔ
    case isFalse => exact absurd hΔ (by simp)
    case isTrue htests =>
      rw [Option.some.injEq] at hΔ
      subst hΔ
      exact XDiscardStep.mk
        (XDed.mono (fun G hG => mem_factList hG) (deduce_sound hN)) htests.1 htests.2
  | _ => exact absurd h (by simp [discardAt])

/-- **The enumerator**: every environment rule of the system. -/
def stepDiscard (Γ : XSystem S α ι) : List (XSystem S α ι) :=
  (splits Γ).flatMap fun s => discardAt s.1 s.2.1 s.2.2

/-- **And for the system.** -/
theorem stepDiscard_discardStep [Subsingleton ι] {Γ Δ : XSystem S α ι}
    (h : Δ ∈ stepDiscard Γ) : XDiscardStep Γ Δ := by
  rw [stepDiscard, List.mem_flatMap] at h
  obtain ⟨s, hs, h⟩ := h
  have hΓ : Γ = s.1 ++ s.2.1 :: s.2.2 := eq_of_mem_splits hs
  rw [hΓ]
  exact discardAt_discardStep h

/-- **Soundness.** -/
theorem stepDiscard_sound [Subsingleton ι] {Γ Δ : XSystem S α ι} (h : Δ ∈ stepDiscard Γ) :
    XPrioStep Γ Δ := by
  rw [stepDiscard, List.mem_flatMap] at h
  obtain ⟨s, hs, h⟩ := h
  have hΓ : Γ = s.1 ++ s.2.1 :: s.2.2 := eq_of_mem_splits hs
  rw [hΓ]
  exact discardAt_sound h


/-! ### What completeness says here

`Discard` guesses a **recipe**, and the oracle that offers the candidates is complete
(`deduce_complete`), so nothing is lost: the two remaining premises are the filter's own two tests.
The rule invents no variable, so this is again an equality rather than a covering.
-/

/-- **Completeness at a position.** -/
theorem discardAt_complete [Subsingleton ι] {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt}
    {M N : Term S α τ} {t : Val S α ι τ}
    (hded : XDed (xFactsSyn (Γ₁ ++ Γ₂)) N t) (hN : XRecipeOpen Γ₁ N)
    (hprec : XPrec (Γ₁ ++ XItem.know M t :: Γ₂) N M) :
    Γ₁ ++ XItem.eqn [] N M :: Γ₂ ∈ discardAt Γ₁ (XItem.know M t) Γ₂ := by
  rw [discardAt_know, List.mem_filterMap]
  refine ⟨N, deduce_complete (hded.mono fun G hG => ?_), ?_⟩
  · exact mem_factList_of_mem hG
  · split
    · rfl
    · next hc => exact absurd ⟨hN, hprec⟩ hc

/-- **And of the enumerator.** -/
theorem stepDiscard_complete [Subsingleton ι] {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt}
    {M N : Term S α τ} {t : Val S α ι τ}
    (hded : XDed (xFactsSyn (Γ₁ ++ Γ₂)) N t) (hN : XRecipeOpen Γ₁ N)
    (hprec : XPrec (Γ₁ ++ XItem.know M t :: Γ₂) N M) :
    Γ₁ ++ XItem.eqn [] N M :: Γ₂ ∈ stepDiscard (Γ₁ ++ XItem.know M t :: Γ₂) := by
  rw [stepDiscard, List.mem_flatMap]
  exact ⟨(Γ₁, XItem.know M t, Γ₂), mem_splits_of_eq .., discardAt_complete hded hN hprec⟩

end Discard


end Compute
