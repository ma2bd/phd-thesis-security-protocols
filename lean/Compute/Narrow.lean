import Compute.Deduce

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

end Compute
