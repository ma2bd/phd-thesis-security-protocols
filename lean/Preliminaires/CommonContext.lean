import Preliminaires.Replacement
import Preliminaires.Size

/-!
# The greatest common context of two terms (the core of `lem:decomp`)

Chapter 4's `lem:decomp` says that when a public context over known terms is an instance of the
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
way: the lists `l₁,…,lₙ`, `y₁,…,y_p`, `z₁,…,z_q` of `def:decomp` and their pairwise distinctness are
then not data to carry but readings of the context.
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
    Ctx.fst (Term.app f hf Ds) = .app f hf fun i => Ctx.fst (Ds i) := Term.subst_app ..

@[simp] theorem Ctx.snd_app {τ : S.Srt} (f : S.Op) (hf : S.resSort f = τ)
    (Ds : (i : Fin (S.arity f)) → Ctx S α (S.argSort f i)) :
    Ctx.snd (Term.app f hf Ds) = .app f hf fun i => Ctx.snd (Ds i) := Term.subst_app ..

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

/-- `q` occurs as a hole of the term. The dual of `AllHoles`, and what takes the place of
`varFinset` for a context: the holes carry terms, which have no decidable equality. -/
def HoleIn (q : Sigma β) : ∀ {τ : S.Srt}, Term S β τ → Prop
  | _, .var x => q = ⟨_, x⟩
  | _, .app _ _ ts => ∃ i, HoleIn q (ts i)

@[simp] theorem holeIn_var {q : Sigma β} {τ : S.Srt} (x : β τ) :
    HoleIn q (Term.var x : Term S β τ) ↔ q = ⟨τ, x⟩ := Iff.rfl

@[simp] theorem holeIn_app {q : Sigma β} {τ : S.Srt} (f : S.Op) (hf : S.resSort f = τ)
    (ts : (i : Fin (S.arity f)) → Term S β (S.argSort f i)) :
    HoleIn q (Term.app f hf ts) ↔ ∃ i, HoleIn q (ts i) := Iff.rfl

/-- The two readings of "every hole" agree. -/
theorem allHoles_iff {P : Sigma β → Prop} :
    ∀ {τ : S.Srt} {t : Term S β τ}, AllHoles P t ↔ ∀ q, HoleIn q t → P q
  | _, .var x => ⟨fun h q hq => hq ▸ h, fun h => h _ rfl⟩
  | _, .app _ _ ts => by
    constructor
    · rintro h q ⟨i, hi⟩
      exact (allHoles_iff (t := ts i)).mp (h i) q hi
    · intro h i
      exact (allHoles_iff (t := ts i)).mpr fun q hq => h q ⟨i, hq⟩

/-- **Substitution reads a context only at its holes.** The `varFinset` version of this asks for a
decidable equality on the variables, which the holes do not have. -/
theorem Term.subst_congr_holes {γ : S.Srt → Type} {σ θ : Subst S β γ} :
    ∀ {τ : S.Srt} {t : Term S β τ}, AllHoles (fun q => σ q.1 q.2 = θ q.1 q.2) t →
      t.subst σ = t.subst θ
  | _, .var _, h => h
  | _, .app _ _ _, h => by
    rw [Term.subst_app, Term.subst_app]
    exact congrArg _ (funext fun i => Term.subst_congr_holes (h i))

/-- The holes of a term, listed — with repetitions, which is all the rules need: a hole holding a
given term is one hole, so a repetition is the same item twice. -/
def holeList : ∀ {τ : S.Srt}, Term S β τ → List (Sigma β)
  | _, .var x => [⟨_, x⟩]
  | _, .app _ _ ts => (List.ofFn fun i => holeList (ts i)).flatten

@[simp] theorem mem_holeList {q : Sigma β} :
    ∀ {τ : S.Srt} {t : Term S β τ}, q ∈ holeList t ↔ HoleIn q t
  | _, .var x => by simp [holeList]
  | _, .app f hf ts => by
    simp only [holeList, List.mem_flatten, List.mem_ofFn, holeIn_app]
    constructor
    · rintro ⟨as, ⟨i, rfl⟩, hi⟩
      exact ⟨i, (mem_holeList (t := ts i)).mp hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨holeList (ts i), ⟨i, rfl⟩, (mem_holeList (t := ts i)).mpr hi⟩

/-- Substituting variables for the holes: the holes of the result are those of the source, read
through the substitution. -/
theorem holeIn_subst_var {γ : S.Srt → Type} {g : ∀ υ : S.Srt, β υ → γ υ} :
    ∀ {τ : S.Srt} {t : Term S β τ} {p : Sigma γ},
      HoleIn p (t.subst fun υ x => Term.var (g υ x)) ↔
        ∃ q, HoleIn q t ∧ p = ⟨q.1, g q.1 q.2⟩
  | _, .var x, p => by
    constructor
    · intro h
      exact ⟨⟨_, x⟩, rfl, h⟩
    · rintro ⟨q, rfl, rfl⟩
      rfl
  | _, .app f hf ts, p => by
    simp only [Term.subst_app, holeIn_app]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨q, hq, rfl⟩ := (holeIn_subst_var (t := ts i)).mp hi
      exact ⟨q, ⟨i, hq⟩, rfl⟩
    · rintro ⟨q, ⟨i, hq⟩, rfl⟩
      exact ⟨i, (holeIn_subst_var (t := ts i)).mpr ⟨q, hq, rfl⟩⟩

/-- And a symbol of the result is a symbol of either reading. -/
theorem occurs_subst_var {γ : S.Srt → Type} {g : ∀ υ : S.Srt, β υ → γ υ} {h : Subst S β α} :
    ∀ {τ : S.Srt} {t : Term S β τ} {f : S.Op},
      Occurs f (t.subst fun υ x => Term.var (g υ x)) → Occurs f (t.subst h)
  | _, .var x, f, hf => by cases hf
  | _, .app f' hf' ts, _f, hf => by
    rw [Term.subst_app] at hf ⊢
    cases hf with
    | head _ _ => exact Occurs.head hf' _
    | arg _ i hi => exact Occurs.arg _ i (occurs_subst_var hi)

/-- **A variable of an instantiated context comes from one of its holes.** -/
theorem exists_holeIn_of_mem_varFinset {γ : S.Srt → Type} [DecidableEq (Sigma γ)]
    {θ : Subst S β γ} {p : Sigma γ} :
    ∀ {τ : S.Srt} (t : Term S β τ), p ∈ (t.subst θ).varFinset →
      ∃ q : Sigma β, HoleIn q t ∧ p ∈ (θ q.1 q.2).varFinset
  | _, .var x, h => ⟨⟨_, x⟩, rfl, h⟩
  | _, .app f hf ts, h => by
    rw [Term.subst_app, Term.varFinset_app, Finset.mem_biUnion] at h
    obtain ⟨i, -, h⟩ := h
    obtain ⟨q, hq, hp⟩ := exists_holeIn_of_mem_varFinset (ts i) h
    exact ⟨q, ⟨i, hq⟩, hp⟩

/-- **And every variable of a hole's image is a variable of the instance.** -/
theorem mem_varFinset_subst_of_holeIn {γ : S.Srt → Type} [DecidableEq (Sigma γ)]
    {θ : Subst S β γ} {p : Sigma γ} {q : Sigma β} :
    ∀ {τ : S.Srt} {t : Term S β τ}, HoleIn q t → p ∈ (θ q.1 q.2).varFinset →
      p ∈ (t.subst θ).varFinset
  | _, .var x, h, hp => by
    rw [holeIn_var] at h
    subst h
    rw [Term.subst_var]
    exact hp
  | _, .app f hf ts, h, hp => by
    obtain ⟨i, hi⟩ := (holeIn_app f hf ts).mp h
    rw [Term.subst_app, Term.varFinset_app, Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i, mem_varFinset_subst_of_holeIn hi hp⟩

/-! ## Size, read at the holes -/

/-- What a hole becomes is no bigger than what the context becomes. -/
theorem Term.size_subst_le_of_holeIn {γ : S.Srt → Type} {σ : Subst S β γ} {q : Sigma β} :
    ∀ {τ : S.Srt} {t : Term S β τ}, HoleIn q t → (σ q.1 q.2).size ≤ (t.subst σ).size
  | _, .var x, h => by
    subst h
    exact le_rfl
  | _, .app f hf ts, h => by
    obtain ⟨i, hi⟩ := h
    have h1 : (σ q.1 q.2).size ≤ ((ts i).subst σ).size := Term.size_subst_le_of_holeIn hi
    have h2 : ((ts i).subst σ).size ≤ ∑ j, ((ts j).subst σ).size :=
      Finset.single_le_sum (f := fun j => ((ts j).subst σ).size) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)
    rw [Term.subst_app, Term.size_app]
    omega

/-- And strictly smaller when the context is not a bare hole. -/
theorem Term.size_subst_lt_of_holeIn {γ : S.Srt → Type} {σ : Subst S β γ} {q : Sigma β}
    {τ : S.Srt} {f : S.Op} {hf : S.resSort f = τ}
    {ts : (i : Fin (S.arity f)) → Term S β (S.argSort f i)} (h : HoleIn q (Term.app f hf ts)) :
    (σ q.1 q.2).size < ((Term.app f hf ts).subst σ).size := by
  obtain ⟨i, hi⟩ := h
  have h1 : (σ q.1 q.2).size ≤ ((ts i).subst σ).size := Term.size_subst_le_of_holeIn hi
  have h2 : ((ts i).subst σ).size ≤ ∑ j, ((ts j).subst σ).size :=
    Finset.single_le_sum (f := fun j => ((ts j).subst σ).size) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ i)
  rw [Term.subst_app, Term.size_app]
  omega

/-! ## The descent -/

/-- **Two terms that a pair of substitutions makes equal have a common context.** Reading its
holes on the left gives the first term, on the right the second; at every hole one of the two sides
is a variable — the descent stopped there — and the two sides still agree under the substitutions.

This is the "plus grand contexte commun" of `lem:decomp`'s proof. Nothing is assumed of the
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
        = Term.app g hg (fun i => (us i).subst θ) := by
      simpa only [Term.subst_app] using h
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

/-- **And the same for the variables**: a hole's left reading uses only variables of the whole left
reading, which is how a caller knows the public parts the descent leaves are over the same
variables as the term it started from. -/
theorem allHoles_varFinset_fst [DecidableEq (Sigma α)] {V : Set (Sigma α)} :
    ∀ {τ : S.Srt} (D : Ctx S α τ), ↑D.fst.varFinset ⊆ V →
      AllHoles (fun q => ↑(q.2.1).varFinset ⊆ V) D
  | _, .var q, h => h
  | _, .app f hf Ds, h => by
    intro i
    refine allHoles_varFinset_fst (Ds i) fun p hp => h ?_
    rw [Ctx.fst_app, Term.varFinset_app, Finset.coe_biUnion]
    exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_univ i)) hp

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
