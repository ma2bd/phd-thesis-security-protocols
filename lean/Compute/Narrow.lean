import Compute.Deduce
import Compute.Lists
import Compute.Unifier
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
Keeping that in one place — `targetAt?`, whose two spec lemmas are the only thing the proofs use —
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
def targetAt? (ρ : ElemRepl S α) {τ : S.Srt} (t : Term S α τ) : Option (Term S α τ) :=
  if h : (⟨S.resSort ρ.head, redex ρ⟩ : STerm S α) = ⟨τ, t⟩ then
    some (cast (congrArg (Term S α) (congrArg Sigma.fst h)) ρ.target)
  else none

/-- When it fires, the term **is** the redex and the answer is the target. -/
theorem targetAt?_eq_some {ρ : ElemRepl S α} {τ : S.Srt} {t u : Term S α τ}
    (h : targetAt? ρ t = some u) :
    ∃ hτ : S.resSort ρ.head = τ,
      t = cast (congrArg (Term S α) hτ) (redex ρ) ∧
      u = cast (congrArg (Term S α) hτ) ρ.target := by
  rw [targetAt?] at h
  split at h
  case isFalse => exact absurd h (by simp)
  case isTrue hq =>
    rw [Option.some.injEq] at h
    obtain ⟨-, hz⟩ := Sigma.mk.injEq .. ▸ hq
    exact ⟨congrArg Sigma.fst hq, (cast_eq_iff_heq.mpr hz).symm, h.symm⟩

/-- And when it does not, the term is not the redex. -/
theorem targetAt?_eq_none {ρ : ElemRepl S α} {τ : S.Srt} {t : Term S α τ}
    (h : targetAt? ρ t = none) (hτ : S.resSort ρ.head = τ) :
    t ≠ cast (congrArg (Term S α) hτ) (redex ρ) := by
  intro hc
  rw [targetAt?] at h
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
    match targetAt? ρ (Term.app f hf ts) with
    | some u => u
    | none => .app f hf fun i => replaceSyn ρ (ts i)

@[simp] theorem replaceSyn_var (ρ : ElemRepl S α) {τ : S.Srt} (x : α τ) :
    replaceSyn ρ (Term.var x : Term S α τ) = Term.var x := rfl

theorem replaceSyn_app_of_some {ρ : ElemRepl S α} {τ : S.Srt} {f : S.Op} {hf : S.resSort f = τ}
    {ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)} {u : Term S α τ}
    (h : targetAt? ρ (Term.app f hf ts) = some u) : replaceSyn ρ (Term.app f hf ts) = u := by
  rw [replaceSyn, h]

theorem replaceSyn_app_of_none {ρ : ElemRepl S α} {τ : S.Srt} {f : S.Op} {hf : S.resSort f = τ}
    {ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)}
    (h : targetAt? ρ (Term.app f hf ts) = none) :
    replaceSyn ρ (Term.app f hf ts) = .app f hf fun i => replaceSyn ρ (ts i) := by
  rw [replaceSyn, h]

/-- **It is the relation**: what the function produces is what `SynReplaces` relates the term to. -/
theorem synReplaces_replaceSyn (ρ : ElemRepl S α) :
    ∀ {τ : S.Srt} (t : Term S α τ), SynReplaces ρ t (replaceSyn ρ t)
  | _, .var x => Replaces.var x
  | τ, .app f hf ts => by
    cases h : targetAt? ρ (Term.app f hf ts) with
    | some u =>
      rw [replaceSyn_app_of_some h]
      obtain ⟨hτ, hts, rfl⟩ := targetAt?_eq_some h
      subst hτ
      rw [hts]
      exact Replaces.hit rfl (ElemRepl.matches_app rfl fun i => Relation.EqvGen.refl _)
    | none =>
      rw [replaceSyn_app_of_none h]
      refine Replaces.miss (fun hm => ?_) fun i => synReplaces_replaceSyn ρ (ts i)
      obtain ⟨hτ, ws, hws, hall⟩ := hm
      refine targetAt?_eq_none h hτ ?_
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

/-! ### The replacement is a function

`Replaces` hits a term exactly when the term matches the redex, so its `hit` and `miss` cases are
mutually exclusive and the relation is a function (`eq_of_replaces`) — the one `replaceSyn`
computes. So the system a `Narrowing` step replaces into is the one the enumerator builds, and
nothing of the step's conclusion is left to guess but the unifier.
-/

/-- **So the item the step replaces into is the one the enumerator builds.** -/
theorem eq_narrowItem_of_narrows {ρ : ElemRepl S α} {it jt : XItem S α ι}
    (h : XItem.Narrows ρ it jt) : jt = narrowItem ρ it := by
  cases h with
  | pub w => rfl
  | ded X h =>
    exact congrArg _ (funext fun i => eq_of_replaces (h i) (synReplaces_replaceSyn ρ _))
  | eq hu hv =>
    exact congrArg₂ _ (funext fun i => eq_of_replaces (hu i) (synReplaces_replaceSyn ρ _))
      (funext fun i => eq_of_replaces (hv i) (synReplaces_replaceSyn ρ _))
  | neq hu hv =>
    exact congrArg₂ _ (funext fun i => eq_of_replaces (hu i) (synReplaces_replaceSyn ρ _))
      (funext fun i => eq_of_replaces (hv i) (synReplaces_replaceSyn ρ _))
  | know M h =>
    exact congrArg _ (funext fun i => eq_of_replaces (h i) (synReplaces_replaceSyn ρ _))
  | eqn Zs M N => rfl
  | norm t => rfl
  | solFo x t => rfl
  | solSo X M => rfl

/-- **And the system too.** -/
theorem eq_narrowSys_of_forall₂ {ρ : ElemRepl S α} : ∀ {Γ Γ' : XSystem S α ι},
    List.Forall₂ (XItem.Narrows ρ) Γ Γ' → Γ' = narrowSys ρ Γ
  | [], [], _ => rfl
  | it :: rest, jt :: rest', h => by
    obtain ⟨hit, hrest⟩ := List.forall₂_cons.mp h
    rw [narrowSys, List.map_cons, ← narrowSys, eq_narrowItem_of_narrows hit,
      eq_narrowSys_of_forall₂ hrest]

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
def narrowOne (Γ : XSystem S α ι) (ρ : ElemRepl S α)
    (l : Term S α (S.resSort ρ.head)) : List (XSystem S α ι) :=
  match unify [⟨S.resSort ρ.head, redex ρ, l⟩] [] with
  | .success σ =>
    if NarrowOk Γ ρ l σ then
      [xSubstFoEager (Assoc.toSubst σ) (narrowSys ρ Γ ++ xNorms ρ) ++
        xRecordsFo (Assoc.dom σ) (Assoc.toSubst σ)]
    else []
  | _ => []

theorem narrowOne_success [Subsingleton ι] {Γ : XSystem S α ι} {ρ : ElemRepl S α}
    {l : Term S α (S.resSort ρ.head)} {σ : Assoc S α}
    (h : unify [⟨S.resSort ρ.head, redex ρ, l⟩] [] = .success σ) :
    narrowOne Γ ρ l =
      (if NarrowOk Γ ρ l σ then
        [xSubstFo (Assoc.toSubst σ) (narrowSys ρ Γ ++ xNorms ρ) ++
          xRecordsFo (Assoc.dom σ) (Assoc.toSubst σ)]
      else []) := by
  rw [narrowOne, h]
  dsimp only
  rw [xSubstFoEager_eq]

theorem narrowOne_fail {Γ : XSystem S α ι} {ρ : ElemRepl S α}
    {l : Term S α (S.resSort ρ.head)}
    (h : unify [⟨S.resSort ρ.head, redex ρ, l⟩] [] = .fail) : narrowOne Γ ρ l = [] := by
  rw [narrowOne, h]

/-- **Completeness of the step at the record list the enumerator makes.** `Narrowing` branches on
the nose there, as `Constrain` and `Project` do: the unifier is determined by the equation and the
records (`Mgu.eq_of_suppIn`, both hypotheses being premises of the rule), and the system it replaces
into is determined by the replacement (`eq_of_replaces`). The six checks are the rule's own
premises, read through layer 0's twins. -/
theorem narrowOne_complete [Subsingleton ι] {Γ : XSystem S α ι} {ρ : ElemRepl S α}
    {l : Term S α (S.resSort ρ.head)} {μ : Subst S α α} {σa : Assoc S α}
    (hu : unify [(⟨S.resSort ρ.head, redex ρ, l⟩ : Rule S α)] [] = .success σa)
    (hmgu : Mgu μ [(⟨S.resSort ρ.head, redex ρ, l⟩ : Rule S α)])
    (hsupp : ∀ p : Sigma α, p ∉ Assoc.dom σa → μ p.1 p.2 = Term.var p.2)
    (himgdom : ∀ p ∈ Assoc.dom σa, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ Assoc.dom σa)
    (hnorm : ∀ (υ : S.Srt) (t : Val S α ι υ), XItem.norm t ∈ Γ → ∀ i : ι,
      (⟨S.resSort ρ.head, redex ρ⟩ : STerm S α) ∉ (t i).subterms)
    (hvfo : ∀ p ∈ (redex ρ).varFinset ∪ l.varFinset, p ∉ xSolved Γ)
    (ht₀vars : ∀ p ∈ (redex ρ).varFinset, p ∈ xPhiVars Γ)
    (hxsfresh : ∀ p ∈ Assoc.dom σa, p ∉ xIntro Γ)
    (himgsol : ∀ p ∈ Assoc.dom σa, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xSolved Γ)
    (hμ : FoOk μ (narrowSys ρ Γ ++ xNorms ρ)) :
    xSubstFo μ (narrowSys ρ Γ ++ xNorms ρ) ++ xRecordsFo (Assoc.dom σa) μ
      ∈ narrowOne Γ ρ l := by
  obtain rfl : μ = Assoc.toSubst σa := funext fun υ => funext fun x =>
    hmgu.eq_of_suppIn (unify_spec hu).1 hsupp
      (fun p hp => Assoc.toSubst_eq_var_of_not_mem_dom hp) himgdom ⟨υ, x⟩
  rw [narrowOne_success hu]
  split
  · exact List.mem_singleton.mpr rfl
  · next hc =>
    refine absurd ⟨fun it hit => ?_, fun p hp hm => hvfo p hp (mem_xSolvedFinset.mp hm),
      fun p hp => mem_xPhiVarsFinset.mpr (ht₀vars p hp),
      fun p hp hm => hxsfresh p hp (mem_xIntroFinset.mp hm),
      fun p hp q hq hm => himgsol p hp q hq (mem_xSolvedFinset.mp hm),
      fun p hp hm => unify_moves_dom hu hp (hμ p (mem_xSolvedFinset.mp hm))⟩ hc
    cases it with
    | norm t =>
      rw [normHits, decide_eq_false_iff_not, Term.mem_subtermsFinset]
      exact hnorm _ t hit default
    | _ => rfl

/-- **Soundness of the step**, given what the dispatch knows about the rule. -/
theorem narrowOne_sound [Kinds S] [Subsingleton ι] {R : Rules S α}
    {Γ : XSystem S α ι} {ρ : ElemRepl S α} {l : Term S α (S.resSort ρ.head)}
    {Δ : XSystem S α ι}
    (hR : (⟨S.resSort ρ.head, l, ρ.target⟩ : Rule S α) ∈ R)
    (hl : ∀ y : α (S.resSort ρ.head), l ≠ Term.var y)
    (hrvars : ρ.target.varFinset ⊆ l.varFinset)
    (hlfresh : ∀ p ∈ l.varFinset, p ∉ xVars Γ)
    (hst : ⟨S.resSort ρ.head, redex ρ⟩ ∈ xSt Γ (default : ι))
    (h : Δ ∈ narrowOne Γ ρ l) : XMainStep R Γ Δ := by
  cases hu : unify [(⟨S.resSort ρ.head, redex ρ, l⟩ : Rule S α)] [] with
  | fail => rw [narrowOne_fail hu] at h; exact absurd h (by simp)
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
def narrowAt (Γ : XSystem S α ι) (p : Rule S α) {υ : S.Srt} (t : Term S α υ) :
    List (XSystem S α ι) := by
  cases t with
  | var _ => exact []
  | app f hf args =>
    exact if hsort : p.1 = S.resSort f then
        (if isApp p.2.1 = true ∧ p.2.2.varFinset ⊆ p.2.1.varFinset then
          narrowOne Γ
            ⟨f, args, (cast (congrArg (Term S α) hsort) p.2.2).subst
              (ruleRen Γ (cast (congrArg (Term S α) hsort) p.2.1))⟩
            ((cast (congrArg (Term S α) hsort) p.2.1).subst
              (ruleRen Γ (cast (congrArg (Term S α) hsort) p.2.1)))
        else [])
      else []

/-- Its equation at a rule whose sort is the node's. -/
theorem narrowAt_app (Γ : XSystem S α ι) {f : S.Op} {υ : S.Srt}
    (hf : S.resSort f = υ) (args : (i : Fin (S.arity f)) → Term S α (S.argSort f i))
    (l₀ r₀ : Term S α (S.resSort f)) :
    narrowAt Γ ⟨S.resSort f, l₀, r₀⟩ (Term.app f hf args) =
      (if isApp l₀ = true ∧ r₀.varFinset ⊆ l₀.varFinset then
        narrowOne Γ ⟨f, args, r₀.subst (ruleRen Γ l₀)⟩ (l₀.subst (ruleRen Γ l₀))
      else []) := by
  simp [narrowAt]

theorem narrowAt_of_ne (Γ : XSystem S α ι) {p : Rule S α} {f : S.Op} {υ : S.Srt}
    (hf : S.resSort f = υ) (args : (i : Fin (S.arity f)) → Term S α (S.argSort f i))
    (h : p.1 ≠ S.resSort f) : narrowAt Γ p (Term.app f hf args) = [] := by
  simp [narrowAt, h]

/-- **Soundness at a rule and a node.** -/
theorem narrowAt_sound [Kinds S] [Subsingleton ι] {R₀ : RuleList S α}
    {Γ : XSystem S α ι} {p : Rule S α} {υ : S.Srt} {t : Term S α υ} {Δ : XSystem S α ι}
    (hp : p ∈ R₀) (hst : (⟨υ, t⟩ : STerm S α) ∈ xSt Γ (default : ι))
    (h : Δ ∈ narrowAt Γ p t) : XMainStep (renClosureInj {q | q ∈ R₀}) Γ Δ := by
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
    · rw [narrowAt_of_ne Γ rfl args hsort] at h
      exact absurd h (by simp)

/-- **The enumerator**: every rule of the list against every node of the system, hoisting
`xVarsFinset`, `xStList`, and `freshRenList` outside the per-node loop. -/
def stepNarrow (R₀ : RuleList S α) (Γ : XSystem S α ι) : List (XSystem S α ι) :=
  let V := xVarsFinset Γ
  let nodes := xStList Γ (default : ι)
  R₀.flatMap fun p =>
    if isApp p.2.1 && decide (p.2.2.varFinset ⊆ p.2.1.varFinset) then
      let ren := freshRenList V (Term.varList p.2.1)
      let σr := Assoc.toSubst ren
      let l' := p.2.1.subst σr
      let r' := p.2.2.subst σr
      nodes.flatMap fun q =>
        match q.2 with
        | .var _ => []
        | .app f _ args =>
          if hsort : p.1 = S.resSort f then
            narrowOne Γ ⟨f, args, cast (congrArg (Term S α) hsort) r'⟩
              (cast (congrArg (Term S α) hsort) l')
          else []
    else []

theorem stepNarrow_eq (R₀ : RuleList S α) (Γ : XSystem S α ι) :
    stepNarrow R₀ Γ = R₀.flatMap fun p => (xStList Γ (default : ι)).flatMap fun q =>
      narrowAt Γ p q.2 := by
  unfold stepNarrow
  dsimp only
  congr 1
  funext p
  rcases p with ⟨τ, l₀, r₀⟩
  by_cases hcond : isApp l₀ = true ∧ r₀.varFinset ⊆ l₀.varFinset
  · have hb : (isApp l₀ && decide (r₀.varFinset ⊆ l₀.varFinset)) = true := by
      simp [hcond.1, hcond.2]
    simp only [hb, ↓reduceIte]
    congr 1
    funext q
    rcases q with ⟨υ, t⟩
    cases t with
    | var _ => rfl
    | app f hf args =>
      dsimp only
      by_cases hsort : τ = S.resSort f
      · subst hsort
        simp only [↓reduceDIte, narrowAt_app, hcond, and_self, ↓reduceIte]
        rfl
      · simp only [hsort, ↓reduceDIte]
        exact (narrowAt_of_ne Γ hf args (p := ⟨τ, l₀, r₀⟩) hsort).symm
  · have hb : (isApp l₀ && decide (r₀.varFinset ⊆ l₀.varFinset)) = false := by
      cases ha : isApp l₀
      · rfl
      · simp only [Bool.true_and, decide_eq_false_iff_not]
        exact fun hr => hcond ⟨ha, hr⟩
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    symm
    refine List.flatMap_eq_nil_iff.mpr fun q _ => ?_
    rcases q with ⟨υ, t⟩
    cases t with
    | var _ => rfl
    | app f hf args =>
      by_cases hsort : τ = S.resSort f
      · subst hsort
        simp only [narrowAt_app, hcond, ↓reduceIte]
      · exact narrowAt_of_ne Γ hf args hsort

/-- **And the enumerator's list contains the step**, at the rule and the node the step names: the
dispatch is the two finite checks on the rule and the position of the redex among the system's
nodes, which the rule's own premises give. -/
theorem mem_narrowAt_of_mem_narrowOne {Γ : XSystem S α ι} {f : S.Op} {υ : S.Srt}
    (hf : S.resSort f = υ) {args : (i : Fin (S.arity f)) → Term S α (S.argSort f i)}
    {l₀ r₀ : Term S α (S.resSort f)} (happ : isApp l₀ = true)
    (hrv : r₀.varFinset ⊆ l₀.varFinset) {Δ : XSystem S α ι}
    (h : Δ ∈ narrowOne Γ ⟨f, args, r₀.subst (ruleRen Γ l₀)⟩ (l₀.subst (ruleRen Γ l₀))) :
    Δ ∈ narrowAt Γ ⟨S.resSort f, l₀, r₀⟩ (Term.app f hf args) := by
  rw [narrowAt_app]
  split
  · exact h
  · next hc => exact absurd ⟨happ, hrv⟩ hc

theorem mem_stepNarrow_of_mem_narrowAt {R₀ : RuleList S α} {Γ : XSystem S α ι}
    {p : Rule S α} {q : STerm S α} (hp : p ∈ R₀) (hq : q ∈ xStList Γ (default : ι))
    {Δ : XSystem S α ι} (h : Δ ∈ narrowAt Γ p q.2) : Δ ∈ stepNarrow R₀ Γ :=
  stepNarrow_eq R₀ Γ ▸ List.mem_flatMap.mpr ⟨p, hp, List.mem_flatMap.mpr ⟨q, hq, h⟩⟩

/-- **Soundness.** -/
theorem stepNarrow_sound [Kinds S] [Subsingleton ι] {R₀ : RuleList S α}
    {Γ Δ : XSystem S α ι} (h : Δ ∈ stepNarrow R₀ Γ) :
    XMainStep (renClosureInj {q | q ∈ R₀}) Γ Δ := by
  rw [stepNarrow_eq, List.mem_flatMap] at h
  obtain ⟨p, hp, h⟩ := h
  rw [List.mem_flatMap] at h
  obtain ⟨q, hq, h⟩ := h
  exact narrowAt_sound hp (mem_xStList hq) h

end Step

end Compute
