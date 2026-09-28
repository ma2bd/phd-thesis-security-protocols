import Preliminaires.Replacement

/-!
# The greatest common context of two terms (the core of Lemma 4.6)

Chapter 4's Lemma 4.6 says that when a public context over known terms is an instance of the
left-hand side of a rewrite rule, the matching *factors through a decomposition* of that left-hand
side. Its proof is a parallel descent of the two terms: go down while the head symbols agree, and
stop where one side is a variable. What the descent produces is their **greatest common context**,
and that is all this file contains — nothing about public symbols or constraint systems.

The context is a term whose *variables are the pairs of subterms they stand for*, over the family
`fun υ => Term S α υ × Term S α υ`, so that

* reading each hole as its first component gives the first term back,
* reading it as its second gives the second, and
* two holes holding the same pair of subterms are literally the *same variable*.

The last point is the thesis' "en regroupant les termes identiques" done by the representation
rather than by hand. It is also why the decompositions of a rewrite rule are best described this
way: the lists `l₁,…,lₙ`, `y₁,…,y_p`, `z₁,…,z_q` of Definition 4.5 and their pairwise distinctness
are then not data to carry but readings of the context.
-/

namespace Preliminaires

variable {S : Signature} {α β : S.Srt → Type}

/-- A *context* over holes that remember the two terms they stand for. -/
abbrev Ctx (S : Signature) (α : S.Srt → Type) (τ : S.Srt) : Type :=
  Term S (fun υ => Term S α υ × Term S α υ) τ

/-- Reading a context on the left. -/
def Ctx.fst {τ : S.Srt} (D : Ctx S α τ) : Term S α τ := D.subst fun _ q => q.1

/-- Reading it on the right. -/
def Ctx.snd {τ : S.Srt} (D : Ctx S α τ) : Term S α τ := D.subst fun _ q => q.2

@[simp] theorem Ctx.fst_var {τ : S.Srt} (q : Term S α τ × Term S α τ) :
    Ctx.fst (Term.var q : Ctx S α τ) = q.1 := rfl

@[simp] theorem Ctx.snd_var {τ : S.Srt} (q : Term S α τ × Term S α τ) :
    Ctx.snd (Term.var q : Ctx S α τ) = q.2 := rfl

@[simp] theorem Ctx.fst_app {τ : S.Srt} (f : S.Op) (hf : S.resSort f = τ)
    (Ds : (i : Fin (S.arity f)) → Ctx S α (S.argSort f i)) :
    Ctx.fst (Term.app f hf Ds) = .app f hf fun i => Ctx.fst (Ds i) := rfl

@[simp] theorem Ctx.snd_app {τ : S.Srt} (f : S.Op) (hf : S.resSort f = τ)
    (Ds : (i : Fin (S.arity f)) → Ctx S α (S.argSort f i)) :
    Ctx.snd (Term.app f hf Ds) = .app f hf fun i => Ctx.snd (Ds i) := rfl

/-! ## A property of every hole -/

/-- Every hole of a term over `β` satisfies `P`. Stated by recursion rather than through the
variables as a finite set, which would ask for a decidable equality the holes do not have. -/
def AllHoles (P : Sigma β → Prop) : ∀ {τ : S.Srt}, Term S β τ → Prop
  | _, .var x => P ⟨_, x⟩
  | _, .app _ _ ts => ∀ i, AllHoles P (ts i)

@[simp] theorem allHoles_var {P : Sigma β → Prop} {τ : S.Srt} (x : β τ) :
    AllHoles P (Term.var x : Term S β τ) ↔ P ⟨τ, x⟩ := Iff.rfl

@[simp] theorem allHoles_app {P : Sigma β → Prop} {τ : S.Srt} (f : S.Op) (hf : S.resSort f = τ)
    (ts : (i : Fin (S.arity f)) → Term S β (S.argSort f i)) :
    AllHoles P (Term.app f hf ts) ↔ ∀ i, AllHoles P (ts i) := Iff.rfl

theorem AllHoles.mono {P Q : Sigma β → Prop} (h : ∀ p, P p → Q p) :
    ∀ {τ : S.Srt} {t : Term S β τ}, AllHoles P t → AllHoles Q t
  | _, .var _, hx => h _ hx
  | _, .app _ _ _, hts => fun i => AllHoles.mono h (hts i)

theorem AllHoles.and {P Q : Sigma β → Prop} :
    ∀ {τ : S.Srt} {t : Term S β τ}, AllHoles P t → AllHoles Q t →
      AllHoles (fun p => P p ∧ Q p) t
  | _, .var _, hx, hx' => ⟨hx, hx'⟩
  | _, .app _ _ _, hts, hts' => fun i => AllHoles.and (hts i) (hts' i)

/-! ## The descent -/

/-- **Two terms that a pair of substitutions makes equal have a common context.** Reading its
holes on the left gives the first term, on the right the second; at every hole one of the two sides
is a variable — the descent stopped there — and the two sides still agree under the substitutions.

This is the "plus grand contexte commun" of Lemma 4.6's proof. Nothing is assumed of the
substitutions: the equation is what forces the head symbols to agree all the way down. -/
theorem exists_common_ctx {σ θ : Subst S α α} :
    ∀ {τ : S.Srt} (t u : Term S α τ), t.subst σ = u.subst θ →
      ∃ D : Ctx S α τ, D.fst = t ∧ D.snd = u ∧
        AllHoles (fun q => ((∃ x, q.2.1 = .var x) ∨ (∃ y, q.2.2 = .var y)) ∧
          q.2.1.subst σ = q.2.2.subst θ) D
  | _, .var x, u, h => ⟨.var ⟨.var x, u⟩, rfl, rfl, ⟨Or.inl ⟨x, rfl⟩, h⟩⟩
  | _, .app f hf ts, .var y, h => ⟨.var ⟨.app f hf ts, .var y⟩, rfl, rfl, ⟨Or.inr ⟨y, rfl⟩, h⟩⟩
  | _, .app f hf ts, .app g hg us, h => by
    have h' : Term.app f hf (fun i => (ts i).subst σ)
        = Term.app g hg (fun i => (us i).subst θ) := h
    simp only [Term.app.injEq] at h'
    obtain ⟨hfg, harg⟩ := h'
    subst hfg
    have hi : ∀ i, (ts i).subst σ = (us i).subst θ := fun i =>
      congrFun (eq_of_heq harg) i
    have key : ∀ i, ∃ D : Ctx S α (S.argSort f i), D.fst = ts i ∧ D.snd = us i ∧
        AllHoles (fun q => ((∃ x, q.2.1 = .var x) ∨ (∃ y, q.2.2 = .var y)) ∧
          q.2.1.subst σ = q.2.2.subst θ) D := fun i => exists_common_ctx (ts i) (us i) (hi i)
    refine ⟨.app f hf fun i => (key i).choose, ?_, ?_, fun i => (key i).choose_spec.2.2⟩
    · rw [Ctx.fst_app]
      exact congrArg _ (funext fun i => (key i).choose_spec.1)
    · rw [Ctx.snd_app]
      exact congrArg _ (funext fun i => (key i).choose_spec.2.1)

/-! ## What the holes inherit -/

/-- The symbols of a hole's left reading are symbols of the whole left reading: so a property of
the symbols of the first term — being public, say — passes to every context the descent leaves in
a hole. -/
theorem allHoles_occurs_fst {P : S.Op → Prop} :
    ∀ {τ : S.Srt} (D : Ctx S α τ), (∀ f, Occurs f D.fst → P f) →
      AllHoles (fun q => ∀ f, Occurs f q.2.1 → P f) D
  | _, .var q, h => h
  | _, .app f hf Ds, h => by
    intro i
    refine allHoles_occurs_fst (Ds i) fun g hg => h g ?_
    rw [Ctx.fst_app]
    exact Occurs.arg _ i hg

/-- And the same on the right. -/
theorem allHoles_occurs_snd {P : S.Op → Prop} :
    ∀ {τ : S.Srt} (D : Ctx S α τ), (∀ f, Occurs f D.snd → P f) →
      AllHoles (fun q => ∀ f, Occurs f q.2.2 → P f) D
  | _, .var q, h => h
  | _, .app f hf Ds, h => by
    intro i
    refine allHoles_occurs_snd (Ds i) fun g hg => h g ?_
    rw [Ctx.snd_app]
    exact Occurs.arg _ i hg

end Preliminaires
