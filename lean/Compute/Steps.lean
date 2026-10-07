import Compute.Splits
import Compute.Finsets
import Compute.Fresh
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

variable {S : Signature} {α : S.Srt → Type} {ι : Type} [DecidableEq (Sigma α)]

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

end Compute
