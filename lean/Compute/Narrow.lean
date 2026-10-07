import Compute.Deduce
import Compute.Lists
import Compute.Unify
import Compute.Rewrite
import Compute.Fresh

/-!
# The syntactic replacement

`Narrowing` replaces a redex `t₀ = f(t₁,…,tₙ)` by a rule's right-hand side **throughout** the
system, and the development states that as a relation: `XItem.Narrows ρ`, item by item, over
`SynReplaces ρ` on the values. An enumerator has to produce the new system, so the relation has to
be run as a function — which it can be, the replacement being syntactic (`Conv ∅` is equality).

The one subtlety is the sort. A term matches the replacement only if its sort is the head symbol's
result sort, so the test is an equality of `STerm`s and the replacement comes back through a cast.
Keeping that in one place — `targetAt`, whose two spec lemmas are the only thing the proofs use —
is what keeps the recursion's proof free of transport.
-/

namespace Compute

open Preliminaires Specification Procedure

variable {S : Signature} {α : S.Srt → Type} {ι : Type}
  [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)]

/-- **The term a replacement replaces**: the thesis' `t₀`. -/
def redex (ρ : ElemRepl S α) : Term S α (S.resSort ρ.head) := .app ρ.head rfl ρ.args

/-- **What the replacement puts at a term**, if that term is the redex: `ρ.target`, at the term's
own sort. -/
def targetAt (ρ : ElemRepl S α) {τ : S.Srt} (t : Term S α τ) : Option (Term S α τ) :=
  if h : (⟨S.resSort ρ.head, redex ρ⟩ : STerm S α) = ⟨τ, t⟩ then
    some (cast (congrArg (Term S α) (congrArg Sigma.fst h)) ρ.target)
  else none

/-- When it fires, the term **is** the redex and the answer is the target. -/
theorem targetAt_eq_some {ρ : ElemRepl S α} {τ : S.Srt} {t u : Term S α τ}
    (h : targetAt ρ t = some u) :
    ∃ hτ : S.resSort ρ.head = τ,
      t = cast (congrArg (Term S α) hτ) (redex ρ) ∧
      u = cast (congrArg (Term S α) hτ) ρ.target := by
  rw [targetAt] at h
  split at h
  case isFalse => exact absurd h (by simp)
  case isTrue hq =>
    rw [Option.some.injEq] at h
    obtain ⟨-, hz⟩ := Sigma.mk.injEq .. ▸ hq
    exact ⟨congrArg Sigma.fst hq, (cast_eq_iff_heq.mpr hz).symm, h.symm⟩

/-- And when it does not, the term is not the redex. -/
theorem targetAt_eq_none {ρ : ElemRepl S α} {τ : S.Srt} {t : Term S α τ}
    (h : targetAt ρ t = none) (hτ : S.resSort ρ.head = τ) :
    t ≠ cast (congrArg (Term S α) hτ) (redex ρ) := by
  intro hc
  rw [targetAt] at h
  split at h
  case isTrue => exact absurd h (by simp)
  case isFalse hq =>
    refine hq ?_
    subst hτ
    rw [hc]
    rfl

/-- **The replacement, as a function**: outermost first, as `Replaces` reads it. -/
def replaceSyn (ρ : ElemRepl S α) : ∀ {τ : S.Srt}, Term S α τ → Term S α τ
  | _, .var x => .var x
  | _, .app f hf ts =>
    match targetAt ρ (Term.app f hf ts) with
    | some u => u
    | none => .app f hf fun i => replaceSyn ρ (ts i)

@[simp] theorem replaceSyn_var (ρ : ElemRepl S α) {τ : S.Srt} (x : α τ) :
    replaceSyn ρ (Term.var x : Term S α τ) = Term.var x := rfl

theorem replaceSyn_app_of_some {ρ : ElemRepl S α} {τ : S.Srt} {f : S.Op} {hf : S.resSort f = τ}
    {ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)} {u : Term S α τ}
    (h : targetAt ρ (Term.app f hf ts) = some u) : replaceSyn ρ (Term.app f hf ts) = u := by
  rw [replaceSyn, h]

theorem replaceSyn_app_of_none {ρ : ElemRepl S α} {τ : S.Srt} {f : S.Op} {hf : S.resSort f = τ}
    {ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)}
    (h : targetAt ρ (Term.app f hf ts) = none) :
    replaceSyn ρ (Term.app f hf ts) = .app f hf fun i => replaceSyn ρ (ts i) := by
  rw [replaceSyn, h]

/-- **It is the relation**: what the function produces is what `SynReplaces` relates the term to. -/
theorem synReplaces_replaceSyn (ρ : ElemRepl S α) :
    ∀ {τ : S.Srt} (t : Term S α τ), SynReplaces ρ t (replaceSyn ρ t)
  | _, .var x => Replaces.var x
  | τ, .app f hf ts => by
    cases h : targetAt ρ (Term.app f hf ts) with
    | some u =>
      rw [replaceSyn_app_of_some h]
      obtain ⟨hτ, hts, rfl⟩ := targetAt_eq_some h
      subst hτ
      rw [hts]
      exact Replaces.hit rfl (ElemRepl.matches_app rfl fun i => Relation.EqvGen.refl _)
    | none =>
      rw [replaceSyn_app_of_none h]
      refine Replaces.miss (fun hm => ?_) fun i => synReplaces_replaceSyn ρ (ts i)
      obtain ⟨hτ, ws, hws, hall⟩ := hm
      refine targetAt_eq_none h hτ ?_
      subst hτ
      rw [hws]
      have : ws = ρ.args := funext fun i => conv_empty_iff.mp (hall i)
      rw [this]
      rfl

/-! ## The replacement on a system

`XItem.Narrows` relates two items when the replacement has been applied to the item's **values** —
its recipes, its bound variables and its records are untouched, which is what the constructors say
item by item. So the function is `Val.isubst`-shaped, and the relation between a system and its
image is `List.Forall₂`, which a `map` satisfies by induction.
-/

/-- **The replacement on an item.** -/
def narrowItem (ρ : ElemRepl S α) : XItem S α ι → XItem S α ι
  | .pub w => .pub w
  | .ded X t => .ded X fun i => replaceSyn ρ (t i)
  | .eq u v => .eq (fun i => replaceSyn ρ (u i)) fun i => replaceSyn ρ (v i)
  | .neq u v => .neq (fun i => replaceSyn ρ (u i)) fun i => replaceSyn ρ (v i)
  | .know M t => .know M fun i => replaceSyn ρ (t i)
  | .eqn Zs M N => .eqn Zs M N
  | .norm t => .norm t
  | .solFo x t => .solFo x t
  | .solSo X M => .solSo X M

theorem narrows_narrowItem (ρ : ElemRepl S α) (it : XItem S α ι) :
    XItem.Narrows ρ it (narrowItem (ι := ι) ρ it) := by
  cases it with
  | pub w => exact .pub w
  | ded X t => exact .ded X fun i => synReplaces_replaceSyn ρ (t i)
  | eq u v =>
    exact .eq (fun i => synReplaces_replaceSyn ρ (u i)) fun i => synReplaces_replaceSyn ρ (v i)
  | neq u v =>
    exact .neq (fun i => synReplaces_replaceSyn ρ (u i)) fun i => synReplaces_replaceSyn ρ (v i)
  | know M t => exact .know M fun i => synReplaces_replaceSyn ρ (t i)
  | eqn Zs M N => exact .eqn Zs M N
  | norm t => exact .norm t
  | solFo x t => exact .solFo x t
  | solSo X M => exact .solSo X M

/-- **The replacement on a system.** -/
def narrowSys (ρ : ElemRepl S α) (Γ : XSystem S α ι) : XSystem S α ι := Γ.map (narrowItem ρ)

/-- **And it is the relation the rule asks for.** -/
theorem forall₂_narrowSys (ρ : ElemRepl S α) :
    ∀ Γ : XSystem S α ι, List.Forall₂ (XItem.Narrows ρ) Γ (narrowSys ρ Γ)
  | [] => List.Forall₂.nil
  | it :: rest => List.Forall₂.cons (narrows_narrowItem ρ it) (forall₂_narrowSys ρ rest)

/-! ## The step

`Narrowing` has sixteen premises, and they divide in three. Layer 2 supplies the five about the
unifier, as at `Constrain`. Six are finite checks on the system — that no normality condition
already contains the redex, that neither the redex's nor the rule's variables are resolved, that the
redex's variables are ones the frame and the constraints mention, and the three the unifier's
records need — and layer 0's twins decide them, `xStFinset` and `xPhiVarsFinset` among them. The
remaining five are about the *rule*: that its left side is not a variable, that its right side's
variables are its left side's, that its variables are fresh for the system, that it belongs to the
renaming closure, and that the redex is a node of the system. Those are the dispatch's business,
and they are what `freshRenList` and `xStFinset` are for.
-/

section Step

variable [Inhabited ι] [Fintype ι]

/-- Whether a normality condition already contains the redex, which `Narrowing` forbids. -/
def normHits (ρ : ElemRepl S α) (i : ι) : XItem S α ι → Bool
  | .norm t => decide ((⟨S.resSort ρ.head, redex ρ⟩ : STerm S α) ∈ Term.subtermsFinset (t i))
  | _ => false

/-- The six finite checks the system has to pass. -/
def NarrowOk (Γ : XSystem S α ι) (ρ : ElemRepl S α) (l : Term S α (S.resSort ρ.head))
    (σ : Assoc S α) : Prop :=
  (∀ it ∈ Γ, normHits ρ (default : ι) it = false) ∧
  (∀ p ∈ (redex ρ).varFinset ∪ l.varFinset, p ∉ xSolvedFinset Γ) ∧
  (∀ p ∈ (redex ρ).varFinset, p ∈ xPhiVarsFinset Γ) ∧
  (∀ p ∈ Assoc.dom σ, p ∉ xIntroFinset Γ) ∧
  (∀ p ∈ Assoc.dom σ, ∀ q ∈ (Assoc.toSubst σ p.1 p.2).varFinset, q ∉ xSolvedFinset Γ) ∧
  (∀ p ∈ Assoc.dom σ, p ∉ xSolvedFinset (narrowSys ρ Γ ++ xNorms ρ))

instance decidableNarrowOk {Γ : XSystem S α ι} {ρ : ElemRepl S α}
    {l : Term S α (S.resSort ρ.head)} {σ : Assoc S α} : Decidable (NarrowOk Γ ρ l σ) :=
  decidable_of_iff ((∀ it ∈ Γ, normHits ρ (default : ι) it = false) ∧
    (∀ p ∈ (redex ρ).varFinset ∪ l.varFinset, p ∉ xSolvedFinset Γ) ∧
    (∀ p ∈ (redex ρ).varFinset, p ∈ xPhiVarsFinset Γ) ∧
    (∀ p ∈ Assoc.dom σ, p ∉ xIntroFinset Γ) ∧
    (∀ p ∈ Assoc.dom σ, ∀ q ∈ (Assoc.toSubst σ p.1 p.2).varFinset, q ∉ xSolvedFinset Γ) ∧
    (∀ p ∈ Assoc.dom σ, p ∉ xSolvedFinset (narrowSys ρ Γ ++ xNorms ρ))) Iff.rfl

/-- **The step itself**, with the rule's left side and the redex at one sort. -/
def narrowOne (fuel : Nat) (Γ : XSystem S α ι) (ρ : ElemRepl S α)
    (l : Term S α (S.resSort ρ.head)) : List (XSystem S α ι) :=
  match unify fuel [⟨S.resSort ρ.head, redex ρ, l⟩] [] with
  | .success σ =>
    if NarrowOk Γ ρ l σ then
      [xSubstFo (Assoc.toSubst σ) (narrowSys ρ Γ ++ xNorms ρ) ++
        xRecordsFo (Assoc.dom σ) (Assoc.toSubst σ)]
    else []
  | _ => []

theorem narrowOne_success {fuel : Nat} {Γ : XSystem S α ι} {ρ : ElemRepl S α}
    {l : Term S α (S.resSort ρ.head)} {σ : Assoc S α}
    (h : unify fuel [⟨S.resSort ρ.head, redex ρ, l⟩] [] = .success σ) :
    narrowOne fuel Γ ρ l =
      (if NarrowOk Γ ρ l σ then
        [xSubstFo (Assoc.toSubst σ) (narrowSys ρ Γ ++ xNorms ρ) ++
          xRecordsFo (Assoc.dom σ) (Assoc.toSubst σ)]
      else []) := by
  rw [narrowOne, h]

theorem narrowOne_fail {fuel : Nat} {Γ : XSystem S α ι} {ρ : ElemRepl S α}
    {l : Term S α (S.resSort ρ.head)}
    (h : unify fuel [⟨S.resSort ρ.head, redex ρ, l⟩] [] = .fail) : narrowOne fuel Γ ρ l = [] := by
  rw [narrowOne, h]

theorem narrowOne_outOfFuel {fuel : Nat} {Γ : XSystem S α ι} {ρ : ElemRepl S α}
    {l : Term S α (S.resSort ρ.head)}
    (h : unify fuel [⟨S.resSort ρ.head, redex ρ, l⟩] [] = .outOfFuel) :
    narrowOne fuel Γ ρ l = [] := by
  rw [narrowOne, h]

/-- **Soundness of the step**, given what the dispatch knows about the rule. -/
theorem narrowOne_sound [Kinds S] [Subsingleton ι] {R : Rules S α} {fuel : Nat}
    {Γ : XSystem S α ι} {ρ : ElemRepl S α} {l : Term S α (S.resSort ρ.head)}
    {Δ : XSystem S α ι}
    (hR : (⟨S.resSort ρ.head, l, ρ.target⟩ : Rule S α) ∈ R)
    (hl : ∀ y : α (S.resSort ρ.head), l ≠ Term.var y)
    (hrvars : ρ.target.varFinset ⊆ l.varFinset)
    (hlfresh : ∀ p ∈ l.varFinset, p ∉ xVars Γ)
    (hst : ⟨S.resSort ρ.head, redex ρ⟩ ∈ xSt Γ (default : ι))
    (h : Δ ∈ narrowOne fuel Γ ρ l) : XMainStep R Γ Δ := by
  cases hu : unify fuel [(⟨S.resSort ρ.head, redex ρ, l⟩ : Rule S α)] [] with
  | fail => rw [narrowOne_fail hu] at h; exact absurd h (by simp)
  | outOfFuel => rw [narrowOne_outOfFuel hu] at h; exact absurd h (by simp)
  | success σ =>
    rw [narrowOne_success hu] at h
    split at h
    case isFalse => exact absurd h (by simp)
    case isTrue htests =>
      obtain ⟨hnorm, hvfo, hphi, hintro, himgsol, hfosol⟩ := htests
      rw [List.mem_singleton] at h
      subst h
      obtain ⟨hmgu, -, himgIn, -, -⟩ := unify_spec hu
      refine XMainStep.narrowing hR hl hrvars ?_ (forall₂_narrowSys ρ Γ) ?_
        (fun p hp => Assoc.toSubst_eq_var_of_not_mem_dom hp) ?_ ?_ (unify_dom_nodup hu)
        ?_ ?_ ?_ hlfresh ?_ ?_ hmgu ⟨default, hst⟩
      · exact hmgu.unifies _ (List.mem_cons_self ..)
      · intro p hp
        refine Assoc.toSubst_eq_var_of_not_mem_dom fun hc => ?_
        exact hfosol p hc (mem_xSolvedFinset.mpr hp)
      · intro p hp
        have := unify_dom_subset hu hp
        rw [eqnVars_cons, eqnVars_nil, Finset.union_empty] at this
        exact this
      · intro υ t ht i hc
        have hfalse := hnorm (XItem.norm t) ht
        rw [normHits, decide_eq_false_iff_not] at hfalse
        refine hfalse ?_
        rw [Term.mem_subtermsFinset, val_apply_eq t default i]
        exact hc
      · exact fun p hp hc => hintro p hp (mem_xIntroFinset.mpr hc)
      · exact fun p hp q hq => ⟨unify_img_not_mem_dom hu hp hq,
          fun hc => himgsol p hp q hq (mem_xSolvedFinset.mpr hc)⟩
      · exact fun p hp hc => hvfo p hp (mem_xSolvedFinset.mpr hc)
      · exact fun p hp => mem_xPhiVarsFinset.mp (hphi p hp)
      · intro p hp q hq
        have := himgIn p (unify_dom_subset hu hp) q hq
        rw [eqnVars_cons, eqnVars_nil, Finset.union_empty] at this
        exact this

/-! ## The dispatch

The rule comes from the list and the redex from `xStFinset`, and between them sits the **renaming**:
the rule the step reads is not a rule of `R` but a fresh copy of one, which is why the relation is
stated over `renClosure R`. The sorts are identified once, by a `dif` on the rule's sort against the
node's head's result sort, and the two casts it produces are the only transport here.
-/

variable [Fresh S α]

/-- **`Narrowing` at a rule and a node of the system.** -/
def narrowAt (fuel : Nat) (Γ : XSystem S α ι) (p : Rule S α) {υ : S.Srt} (t : Term S α υ) :
    List (XSystem S α ι) := by
  cases t with
  | var _ => exact []
  | app f hf args =>
    exact if hsort : p.1 = S.resSort f then
        (if isApp p.2.1 = true ∧ p.2.2.varFinset ⊆ p.2.1.varFinset then
          narrowOne fuel Γ
            ⟨f, args, (cast (congrArg (Term S α) hsort) p.2.2).subst
              (ruleRen Γ (cast (congrArg (Term S α) hsort) p.2.1))⟩
            ((cast (congrArg (Term S α) hsort) p.2.1).subst
              (ruleRen Γ (cast (congrArg (Term S α) hsort) p.2.1)))
        else [])
      else []

/-- Its equation at a rule whose sort is the node's. -/
theorem narrowAt_app (fuel : Nat) (Γ : XSystem S α ι) {f : S.Op} {υ : S.Srt}
    (hf : S.resSort f = υ) (args : (i : Fin (S.arity f)) → Term S α (S.argSort f i))
    (l₀ r₀ : Term S α (S.resSort f)) :
    narrowAt fuel Γ ⟨S.resSort f, l₀, r₀⟩ (Term.app f hf args) =
      (if isApp l₀ = true ∧ r₀.varFinset ⊆ l₀.varFinset then
        narrowOne fuel Γ ⟨f, args, r₀.subst (ruleRen Γ l₀)⟩ (l₀.subst (ruleRen Γ l₀))
      else []) := by
  simp [narrowAt]

theorem narrowAt_of_ne (fuel : Nat) (Γ : XSystem S α ι) {p : Rule S α} {f : S.Op} {υ : S.Srt}
    (hf : S.resSort f = υ) (args : (i : Fin (S.arity f)) → Term S α (S.argSort f i))
    (h : p.1 ≠ S.resSort f) : narrowAt fuel Γ p (Term.app f hf args) = [] := by
  simp [narrowAt, h]

/-- **Soundness at a rule and a node.** -/
theorem narrowAt_sound [Kinds S] [Subsingleton ι] {R₀ : RuleList S α} {fuel : Nat}
    {Γ : XSystem S α ι} {p : Rule S α} {υ : S.Srt} {t : Term S α υ} {Δ : XSystem S α ι}
    (hp : p ∈ R₀) (hst : (⟨υ, t⟩ : STerm S α) ∈ xSt Γ (default : ι))
    (h : Δ ∈ narrowAt fuel Γ p t) : XMainStep (renClosureInj {q | q ∈ R₀}) Γ Δ := by
  obtain ⟨υ₀, l₀, r₀⟩ := p
  cases t with
  | var x => exact absurd h (by simp [narrowAt])
  | app f hf args =>
    subst hf
    by_cases hsort : υ₀ = S.resSort f
    · subst hsort
      rw [narrowAt_app] at h
      split at h
      case isFalse => exact absurd h (by simp)
      case isTrue htests =>
        obtain ⟨happ, hrv⟩ := htests
        refine narrowOne_sound ?_ ?_ ?_ (fun _ hq => ruleRen_fresh Γ l₀ hq) hst h
        · exact mem_renClosureInj_subst (subset_renClosureInj hp) (isRen_ruleRen Γ l₀)
            (injOnVars_ruleRen Γ l₀)
        · exact fun y => ne_var_of_isApp happ _ y
        · exact varFinset_subst_mono hrv _
    · rw [narrowAt_of_ne fuel Γ rfl args hsort] at h
      exact absurd h (by simp)

/-- **The enumerator**: every rule of the list against every node of the system. -/
def stepNarrow (fuel : Nat) (R₀ : RuleList S α) (Γ : XSystem S α ι) : List (XSystem S α ι) :=
  R₀.flatMap fun p => (xStList Γ (default : ι)).flatMap fun q => narrowAt fuel Γ p q.2

/-- **Soundness.** -/
theorem stepNarrow_sound [Kinds S] [Subsingleton ι] {R₀ : RuleList S α} {fuel : Nat}
    {Γ Δ : XSystem S α ι} (h : Δ ∈ stepNarrow fuel R₀ Γ) :
    XMainStep (renClosureInj {q | q ∈ R₀}) Γ Δ := by
  rw [stepNarrow, List.mem_flatMap] at h
  obtain ⟨p, hp, h⟩ := h
  rw [List.mem_flatMap] at h
  obtain ⟨q, hq, h⟩ := h
  exact narrowAt_sound hp (mem_xStList hq) h

end Step

end Compute
