import Preliminaires.Rewriting
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin

/-!
# Positions, as one-hole contexts

`Preliminaires/Terms.lean` says positions are absent from this development, the rewrite relation
being a congruence closure, and that chapter 2 needs them "only for critical pairs". This file is
the start of exactly that: deciding `Confluent ℛ` is the one hypothesis of the tool's verdicts that
is decidable in principle and not decided (`PLAN-CH4.md`, finding 186), the route is
`prop:term_theorie_st` — the subterm property gives termination, so convergence reduces to *local*
confluence — and local confluence of a terminating system is decided by its critical pairs. Critical
pairs are about where two redexes sit relative to one another, which is what a position is for.

What a position is here is a **one-hole context** `Ctx1 S α υ τ`: a term of sort `τ` with a single
distinguished subterm of sort `υ` missing. That is not an arbitrary choice between equivalent
encodings. A position as a list of argument indices would have to be paired with a proof that it
*is* a position of the term in question, and every lemma would carry that proof; the context carries
the term and the position in one value, and `Ctx1.fill` recovers the term. More to the point, it is
the shape the congruence closure already has: `Step.congr` descends into one argument and keeps the
others, which is precisely `Ctx1.app`, so the characterisation below — every step is a rule fired
inside a context — is an induction with no arithmetic in it.

The two facts this file is for:

* `Step.exists_ctx` and `Step.of_ctx`, the two directions of that characterisation. Together they
  say that `Step R` is the congruence closure *and* the position-indexed relation, which is what
  lets the overlap analysis compare two steps out of one term.
* `Term.reflTransGen_subst_pointwise`, that a substitution rewriting pointwise rewrites every term
  it is applied to. This is what the **variable-overlap** case of the critical pair lemma needs: a
  step inside `lσ` below a variable of `l` is a step of `σ`, and both sides of the peak rejoin at
  `r` applied to the stepped substitution — in several steps, the variable possibly occurring
  several times, which is why the critical pair lemma gives local confluence and not the diamond.
-/

namespace Preliminaires

variable {S : Signature} {α : S.Srt → Type}

/-! ## One-hole contexts -/

/-- **A term with one subterm missing**: `Ctx1 S α υ τ` is a term of sort `τ` with a hole of sort
`υ`. `app f hf i ts C` keeps the arguments `ts` and descends into the `i`-th, which is the shape
`Step.congr` has. -/
inductive Ctx1 (S : Signature) (α : S.Srt → Type) : S.Srt → S.Srt → Type where
  | /-- The hole itself. -/
    here {υ : S.Srt} : Ctx1 S α υ υ
  | /-- An application whose `i`-th argument carries the hole. -/
    app {υ τ : S.Srt} (f : S.Op) (hf : S.resSort f = τ) (i : Fin (S.arity f))
      (ts : (j : Fin (S.arity f)) → Term S α (S.argSort f j))
      (C : Ctx1 S α υ (S.argSort f i)) : Ctx1 S α υ τ

/-- **Filling the hole.** The `i`-th argument is replaced, the others kept, which is why the
context records all of `ts`. -/
def Ctx1.fill {υ : S.Srt} : ∀ {τ : S.Srt}, Ctx1 S α υ τ → Term S α υ → Term S α τ
  | _, .here, t => t
  | _, .app f hf i ts C, t => .app f hf (Function.update ts i (C.fill t))

@[simp] theorem Ctx1.fill_here {υ : S.Srt} (t : Term S α υ) :
    (Ctx1.here : Ctx1 S α υ υ).fill t = t := rfl

@[simp] theorem Ctx1.fill_app {υ τ : S.Srt} {f : S.Op} (hf : S.resSort f = τ)
    (i : Fin (S.arity f)) (ts : (j : Fin (S.arity f)) → Term S α (S.argSort f j))
    (C : Ctx1 S α υ (S.argSort f i)) (t : Term S α υ) :
    (Ctx1.app f hf i ts C).fill t = .app f hf (Function.update ts i (C.fill t)) := rfl

/-- **A context is a congruence for one step**: rewriting what sits in the hole rewrites the
whole. -/
theorem Ctx1.step_fill {R : Rules S α} {υ τ : S.Srt} (C : Ctx1 S α υ τ) {a b : Term S α υ}
    (h : Step R a b) : Step R (C.fill a) (C.fill b) := by
  induction C with
  | here => exact h
  | app f hf i ts C ih => simpa using Step.congr_update hf ts i ih

/-- And for several steps. -/
theorem Ctx1.reflTransGen_fill {R : Rules S α} {υ τ : S.Srt} (C : Ctx1 S α υ τ)
    {a b : Term S α υ} (h : Relation.ReflTransGen (Step R) a b) :
    Relation.ReflTransGen (Step R) (C.fill a) (C.fill b) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (C.step_fill hstep)

/-! ## Every step is a rule fired in a context -/

/-- **One direction**: a rule, a substitution and a context make a step. -/
theorem Step.of_ctx {R : Rules S α} {υ τ : S.Srt} (C : Ctx1 S α υ τ) {l r : Term S α υ}
    (hR : (⟨υ, l, r⟩ : Rule S α) ∈ R) (σ : Subst S α α) :
    Step R (C.fill (l.subst σ)) (C.fill (r.subst σ)) :=
  C.step_fill (Step.rule σ hR)

/-- **And the other**: every step *is* a rule fired under a substitution inside a context. The
induction is the congruence closure's own — `Step.rule` gives the empty context and `Step.congr`
wraps one `Ctx1.app` around it — which is the whole reason positions are encoded this way. -/
theorem Step.exists_ctx {R : Rules S α} {τ : S.Srt} {s t : Term S α τ} (h : Step R s t) :
    ∃ (υ : S.Srt) (C : Ctx1 S α υ τ) (l r : Term S α υ) (σ : Subst S α α),
      (⟨υ, l, r⟩ : Rule S α) ∈ R ∧ s = C.fill (l.subst σ) ∧ t = C.fill (r.subst σ) := by
  induction h with
  | @rule υ l r σ hr => exact ⟨υ, .here, l, r, σ, hr, rfl, rfl⟩
  | @congr τ f hf ts us i _ hj ih =>
    obtain ⟨υ, C, l, r, σ, hR, hs, ht⟩ := ih
    refine ⟨υ, .app f hf i ts C, l, r, σ, hR, ?_, ?_⟩
    · rw [Ctx1.fill_app, ← hs, Function.update_eq_self]
    · rw [Ctx1.fill_app, ← ht]
      refine congrArg _ (funext fun j => ?_)
      by_cases hji : j = i
      · subst hji; simp
      · simp [Function.update_of_ne hji, hj j hji]

/-! ## A substitution that rewrites pointwise rewrites every term

The variable-overlap case of the critical pair lemma needs this: the peak's two sides rejoin at the
rule's right-hand side applied to the *stepped* substitution, and getting there costs one step per
occurrence of the variable.
-/

/-- Rewriting one argument, in several steps. -/
theorem Step.reflTransGen_congr_update {R : Rules S α} {τ : S.Srt} {f : S.Op}
    (hf : S.resSort f = τ) (ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i))
    (i : Fin (S.arity f)) {v w : Term S α (S.argSort f i)}
    (h : Relation.ReflTransGen (Step R) v w) :
    Relation.ReflTransGen (Step R)
      (.app f hf (Function.update ts i v)) (.app f hf (Function.update ts i w)) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (Step.congr_update hf ts i hstep)

/-- **Rewriting every argument at once**, one at a time: the induction is on the set of arguments
already rewritten, because the arguments are a dependent family and there is no induction on the
arity to be had. -/
theorem Step.reflTransGen_app {R : Rules S α} {τ : S.Srt} {f : S.Op} (hf : S.resSort f = τ)
    {ts us : (i : Fin (S.arity f)) → Term S α (S.argSort f i)}
    (h : ∀ i, Relation.ReflTransGen (Step R) (ts i) (us i)) :
    Relation.ReflTransGen (Step R) (.app f hf ts) (.app f hf us) := by
  classical
  have key : ∀ s : Finset (Fin (S.arity f)),
      Relation.ReflTransGen (Step R) (.app f hf ts)
        (.app f hf fun i => if i ∈ s then us i else ts i) := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using Relation.ReflTransGen.refl
    | @insert a s ha ih =>
      set g : (i : Fin (S.arity f)) → Term S α (S.argSort f i) :=
        fun i => if i ∈ s then us i else ts i with hg
      have hsrc : g = Function.update g a (ts a) := by
        funext j
        by_cases hja : j = a
        · subst hja; simp [hg, ha]
        · simp [Function.update_of_ne hja]
      have htgt : (fun i => if i ∈ insert a s then us i else ts i)
          = Function.update g a (us a) := by
        funext j
        by_cases hja : j = a
        · subst hja; simp
        · simp [hg, Finset.mem_insert, hja]
      rw [htgt]
      refine ih.trans ?_
      have hstep := Step.reflTransGen_congr_update hf g a (h a)
      rwa [← hsrc] at hstep
  simpa using key Finset.univ

/-- **A substitution that rewrites pointwise rewrites every term it is applied to.** -/
theorem Term.reflTransGen_subst_pointwise {R : Rules S α} {σ σ' : Subst S α α}
    (h : ∀ (υ : S.Srt) (x : α υ), Relation.ReflTransGen (Step R) (σ υ x) (σ' υ x)) :
    ∀ {τ : S.Srt} (t : Term S α τ),
      Relation.ReflTransGen (Step R) (t.subst σ) (t.subst σ')
  | _, .var x => h _ x
  | _, .app f hf ts => by
    simp only [Term.subst_app]
    exact Step.reflTransGen_app hf fun i => Term.reflTransGen_subst_pointwise h (ts i)

end Preliminaires
