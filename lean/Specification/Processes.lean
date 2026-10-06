import Preliminaires.JointFree

/-!
# Processes and bi-processes (§3.1.1 and §3.1.4)

The process calculus of chapter 3, over the many-sorted terms of chapter 2.

**One syntax for processes and bi-processes.** In the thesis a process carries terms, a
bi-process carries *double* terms `diff[u₁,u₂]`, and the two syntaxes, the two transition
systems and the two notions of `=_E` are given separately. Here a process carries
`ι`-indexed families of terms (`Val`): `ι = Unit` is a process of §3.1.1 and `ι = Bool` a
bi-process of §3.1.4. The projections `fst` and `snd` are then two instances of one
reindexing operation `Proc.map`, and everything that holds for both tables is proved once.

**Binders.** `input` and `new` bind a variable, and processes are compared up to renaming of
bound variables in the thesis. No renaming is needed here: the semantics only ever
substitutes *closed* values (a received message, a fresh name) for a variable, and a closed
value captures nothing. Substitution is therefore the naive one, shadowing included.

**Names.** The signature is partitioned into public symbols, private symbols and names
(§3.1.1); the class `Kinds` records the two predicates that matter. Names are constants, so
a name is a term (`nameTerm`), and there are infinitely many of each sort, which is what
makes the rule (new) of the semantics applicable (`exists_fresh_name`).
-/

namespace Specification

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι ι' ι'' : Type}

/-! ## The signature: public symbols and names -/

/-- The partition `ℱ = ℱpub ⊎ ℱpriv ⊎ 𝒩` of §3.1.1, through the two predicates the
development uses: `Pub` marks the symbols available to the attacker, `Nm` the names. The
private symbols are the remaining ones and never need a name of their own. -/
class Kinds (S : Signature) where
  /-- The public symbols `ℱpub`. -/
  Pub : S.Op → Prop
  /-- The names `𝒩`. -/
  Nm : S.Op → Prop
  /-- Names are constants. -/
  nm_arity : ∀ n, Nm n → S.arity n = 0
  /-- Names are not public: the attacker has no access to them. -/
  nm_not_pub : ∀ n, Nm n → ¬ Pub n
  /-- There are infinitely many names of each sort. -/
  nm_infinite : ∀ τ : S.Srt, Infinite {n : S.Op // Nm n ∧ S.resSort n = τ}

/- §3.1.1 makes one further assumption "pour des raisons techniques": `ℱpub` contains infinitely
many free constants of each sort. It is not a field of `Kinds` because nothing up to §3.3.1 uses
it; the relation `≼pub_n` of §3.3.2 is where it becomes necessary, and it will be a hypothesis
there (freeness in `E` cannot be stated here anyway, `Kinds` not mentioning `E`). -/

/-! ### Constants, and replacing them -/

/-- A constant, as a term. -/
def constTerm {f : S.Op} (h0 : S.arity f = 0) {τ : S.Srt} (hτ : S.resSort f = τ) :
    Term S α τ :=
  .app f hτ fun i => (Fin.cast h0 i).elim0

/-- Substituting inside a constant changes nothing. -/
@[simp] theorem constTerm_subst {f : S.Op} (h0 : S.arity f = 0) {τ : S.Srt}
    (hτ : S.resSort f = τ) (σ : Subst S α α) :
    (constTerm h0 hτ : Term S α τ).subst σ = constTerm h0 hτ := by
  rw [constTerm, Term.subst_app]
  exact congrArg _ (funext fun i => (Fin.cast h0 i).elim0)

/-- A constant is a closed term. -/
@[simp] theorem varFinset_constTerm [DecidableEq (Sigma α)] {f : S.Op} (h0 : S.arity f = 0)
    {τ : S.Srt} (hτ : S.resSort f = τ) : (constTerm h0 hτ : Term S α τ).varFinset = ∅ := by
  have hempty : IsEmpty (Fin (S.arity f)) := by rw [h0]; exact inferInstance
  rw [constTerm, Term.varFinset_app]
  simp [Finset.univ_eq_empty]

/-- The constant itself occurs in it. -/
theorem occurs_constTerm {f : S.Op} (h0 : S.arity f = 0) {τ : S.Srt} (hτ : S.resSort f = τ) :
    Occurs f (constTerm h0 hτ : Term S α τ) := Occurs.head hτ _

/-- And nothing else does. -/
theorem eq_of_occurs_constTerm {f g : S.Op} (h0 : S.arity f = 0) {τ : S.Srt}
    (hτ : S.resSort f = τ) (h : Occurs g (constTerm h0 hτ : Term S α τ)) : g = f := by
  rw [constTerm] at h
  cases h with
  | head _ _ => rfl
  | arg _ i _ => exact (Fin.cast h0 i).elim0

/-- A replacement of constants that meets none of the symbols of a term leaves it alone. -/
theorem replaceConsts_eq_self {g : ∀ f : S.Op, Option (Term S α (S.resSort f))} {τ : S.Srt}
    {t : Term S α τ} (ht : ∀ f, Occurs f t → g f = none) : replaceConsts g t = t := by
  induction t with
  | var x => rfl
  | app f hf ts ih =>
    rw [replaceConsts_app_none (ht f (Occurs.head hf ts)) hf]
    exact congrArg _ (funext fun i => ih i fun f' hf' => ht f' (Occurs.arg ts i hf'))

/-- A symbol occurring in a substituted term occurs in the term or in the substitution. -/
theorem occurs_subst {f : S.Op} {τ : S.Srt} {t : Term S α τ} {σ : Subst S α α}
    (h : Occurs f (t.subst σ)) :
    Occurs f t ∨ ∃ (υ : S.Srt) (x : α υ), Occurs f (σ υ x) := by
  induction t with
  | var x => exact Or.inr ⟨_, x, h⟩
  | app g hg ts ih =>
    rw [Term.subst_app] at h
    cases h with
    | head _ _ => exact Or.inl (Occurs.head hg ts)
    | arg _ i hi =>
      rcases ih i hi with h' | h'
      · exact Or.inl (Occurs.arg ts i h')
      · exact Or.inr h'

/-- A replacement of constants by *closed* terms commutes with substitution. -/
theorem replaceConsts_subst_of_closed {g : ∀ f : S.Op, Option (Term S α (S.resSort f))}
    (hg : ∀ (f : S.Op) (u : Term S α (S.resSort f)), g f = some u →
      ∀ σ : Subst S α α, u.subst σ = u)
    {τ : S.Srt} (t : Term S α τ) (σ : Subst S α α) :
    replaceConsts g (t.subst σ)
      = (replaceConsts g t).subst fun υ x => replaceConsts g (σ υ x) := by
  induction t with
  | var x => rfl
  | app f hf ts ih =>
    subst hf
    cases hgf : g f with
    | some u =>
      rw [Term.subst_app, replaceConsts_app_some hgf, replaceConsts_app_some hgf]
      exact (hg f u hgf _).symm
    | none =>
      rw [Term.subst_app, replaceConsts_app_none hgf, replaceConsts_app_none hgf,
        Term.subst_app]
      exact congrArg _ (funext fun i => ih i)

/-- **§4.1's fixed constant `c_τ`, as a term.** The sort's designated constant, which the
signature carries (see `Signature.cst`): the `Context-1` rule puts it at the holes its right-hand
side does not see, and it is the *same* term at every step, which is what makes that rule branch
finitely (finding 132). It is closed, so it is a term over any variables. -/
def cstTerm (S : Signature) (α : S.Srt → Type) (τ : S.Srt) : Term S α τ :=
  constTerm (S.cst_arity τ) (S.cst_sort τ)

/-- It is closed. -/
@[simp] theorem varFinset_cstTerm [DecidableEq (Sigma α)] (τ : S.Srt) :
    (cstTerm S α τ).varFinset = ∅ := varFinset_constTerm ..

/-- A recipe the rules read as `c_τ` is closed. -/
theorem varFinset_eq_empty_of_eq_cstTerm [DecidableEq (Sigma α)] {τ : S.Srt} {M : Term S α τ}
    (h : M = cstTerm S α τ) : M.varFinset = ∅ := by rw [h, varFinset_cstTerm]

/-- So substituting in it changes nothing. -/
@[simp] theorem cstTerm_subst (τ : S.Srt) (θ : Subst S α α) :
    (cstTerm S α τ).subst θ = cstTerm S α τ := constTerm_subst ..

section Kinds

variable [Kinds S]

/-- A name, as a term: names are constants. -/
def nameTerm {n : S.Op} (hn : Kinds.Nm n) {τ : S.Srt} (hτ : S.resSort n = τ) :
    Term S α τ := constTerm (Kinds.nm_arity n hn) hτ

/-- A name of a given sort avoiding a finite set of names: the side condition of the rule
(new) can always be met. -/
theorem exists_fresh_name (F : Finset S.Op) (τ : S.Srt) :
    ∃ n : S.Op, Kinds.Nm n ∧ S.resSort n = τ ∧ n ∉ F := by
  classical
  have := Kinds.nm_infinite (S := S) τ
  obtain ⟨n, hn⟩ :=
    Infinite.exists_notMem_finset (F.preimage (fun n : {n : S.Op // Kinds.Nm n ∧ S.resSort n = τ}
      => n.1) (fun a _ b _ hab => Subtype.ext hab))
  exact ⟨n.1, n.2.1, n.2.2, fun hc => hn (Finset.mem_preimage.mpr hc)⟩

/-- §3.1.1's remaining assumption, made "pour des raisons techniques": `ℱpub` contains
infinitely many *free* constants of each sort. It is not a field of `Kinds` because nothing up to
§3.3.1 uses it — the relation `≼pub_n` of §3.3.2 is where it becomes necessary — and because the
signatures of the examples need not satisfy it.

Freeness is part of the assumption, exactly as §3.1.1 states it: the constants the proofs choose
fresh stand in for values they must be able to replace, which is Proposition 2.5, and that asks
those constants to be free. Nothing asks the *other* public constants to be free. -/
def FreeConstsInfinite (E : Rules S α) : Prop :=
  ∀ τ : S.Srt,
    Infinite {f : S.Op // Kinds.Pub f ∧ S.arity f = 0 ∧ S.resSort f = τ ∧ FreeSem E f}

/-- Under that assumption a free public constant of a given sort can always be chosen fresh, which
is what "une constante libre publique n'apparaissant pas dans `𝒦₁`" asks for. -/
theorem exists_fresh_freeConst {E : Rules S α} (hinf : FreeConstsInfinite E) (F : Finset S.Op)
    (τ : S.Srt) :
    ∃ c : S.Op, Kinds.Pub c ∧ S.arity c = 0 ∧ S.resSort c = τ ∧ FreeSem E c ∧ c ∉ F := by
  classical
  have := hinf τ
  obtain ⟨c, hc⟩ :=
    Infinite.exists_notMem_finset
      (F.preimage (fun c : {f : S.Op // Kinds.Pub f ∧ S.arity f = 0 ∧ S.resSort f = τ ∧
          FreeSem E f} => c.1) (fun a _ b _ hab => Subtype.ext hab))
  exact ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2,
    fun hmem => hc (Finset.mem_preimage.mpr hmem)⟩

/-- **One fresh public constant per variable**, of the right sort, pairwise distinct and outside a
given finite set of symbols. This is what lets a public process stand in for a family of names it
would otherwise have to create. -/
theorem exists_fresh_freeConsts {E : Rules S α} (hinf : FreeConstsInfinite E)
    (F : Finset S.Op) (c₀ : S.Op) (D : Finset (Sigma α)) :
    ∃ e : Sigma α → S.Op, (∀ z ∈ D, Kinds.Pub (e z) ∧ S.arity (e z) = 0 ∧
        S.resSort (e z) = z.1 ∧ FreeSem E (e z) ∧ e z ∉ F) ∧
      ∀ z ∈ D, ∀ w ∈ D, e z = e w → z = w := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨fun _ => c₀, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨e, he, hinj⟩ := ih
    obtain ⟨c, hcpub, hcar, hcsort, hcfree, hcF⟩ :=
      exists_fresh_freeConst hinf (F ∪ s.image e) a.1
    refine ⟨Function.update e a c, fun z hz => ?_, fun z hz w hw hzw => ?_⟩
    · by_cases hza : z = a
      · subst hza
        rw [Function.update_self]
        exact ⟨hcpub, hcar, hcsort, hcfree, fun hc => hcF (Finset.mem_union_left _ hc)⟩
      · rw [Function.update_of_ne hza]
        exact he z ((Finset.mem_insert.mp hz).resolve_left hza)
    · by_cases hza : z = a <;> by_cases hwa : w = a
      · rw [hza, hwa]
      · rw [hza, Function.update_self, Function.update_of_ne hwa] at hzw
        exact absurd (hzw ▸ Finset.mem_union_right F (Finset.mem_image_of_mem e
          ((Finset.mem_insert.mp hw).resolve_left hwa))) hcF
      · rw [hwa, Function.update_self, Function.update_of_ne hza] at hzw
        exact absurd (hzw.symm ▸ Finset.mem_union_right F (Finset.mem_image_of_mem e
          ((Finset.mem_insert.mp hz).resolve_left hza))) hcF
      · rw [Function.update_of_ne hza, Function.update_of_ne hwa] at hzw
        exact hinj z ((Finset.mem_insert.mp hz).resolve_left hza) w
          ((Finset.mem_insert.mp hw).resolve_left hwa) hzw

/-- A public term: neither names nor private symbols occur in it (§3.1.1). -/
def PubTerm {τ : S.Srt} (t : Term S α τ) : Prop := ∀ f, Occurs f t → Kinds.Pub f

/-- Substituting public terms into a public term. -/
theorem PubTerm.subst {τ : S.Srt} {t : Term S α τ} (ht : PubTerm t) {θ : Subst S α α}
    (hθ : ∀ (υ : S.Srt) (w : α υ), PubTerm (θ υ w)) : PubTerm (t.subst θ) := by
  induction t with
  | var x => exact hθ _ x
  | app f hf ts ih =>
    intro h hh
    rw [Term.subst_app] at hh
    rcases hh.app_inv with rfl | ⟨i, hi⟩
    · exact ht _ (Occurs.head hf ts)
    · exact ih i (fun m hm => ht m (Occurs.arg ts i hm)) h hi

/-- A variable is a public term. -/
theorem pubTerm_var {τ : S.Srt} (x : α τ) : PubTerm (Term.var x : Term S α τ) := fun _ hf => by
  cases hf

/-- A public term contains no name. -/
theorem PubTerm.not_occurs_nm {τ : S.Srt} {t : Term S α τ} (ht : PubTerm t) {n : S.Op}
    (hn : Kinds.Nm n) : ¬ Occurs n t := fun hc => Kinds.nm_not_pub n hn (ht n hc)

/-- The names of a term are among `F`. -/
def NamesIn (F : Finset S.Op) {τ : S.Srt} (t : Term S α τ) : Prop :=
  ∀ n, Kinds.Nm n → Occurs n t → n ∈ F

theorem PubTerm.namesIn {τ : S.Srt} {t : Term S α τ} (ht : PubTerm t) (F : Finset S.Op) :
    NamesIn F t := fun _n hn hocc => absurd hocc (ht.not_occurs_nm hn)

/-- It is public as soon as the sort's constant is — a `Kinds` assumption, so a hypothesis. -/
theorem pubTerm_cstTerm {τ : S.Srt} (h : Kinds.Pub (S.cst τ)) :
    PubTerm (cstTerm S α τ) := fun _ hg => by
  rw [eq_of_occurs_constTerm _ _ hg]
  exact h

/-- **The pair the procedure's lemmas read off the rule's record of `c_τ`**: that the recipe it
puts at a hole is public and closed, which is all they ever ask of it. -/
theorem pubClosed_of_pubCst [DecidableEq (Sigma α)] {τ : S.Srt} {M : Term S α τ}
    (h : PubTerm M ∧ M = cstTerm S α τ) : PubTerm M ∧ M.varFinset = ∅ :=
  ⟨h.1, varFinset_eq_empty_of_eq_cstTerm h.2⟩

end Kinds

/-! ## Values -/

/-- A *value*: one term per component. For `ι = Unit` these are the terms of §3.1.1, for
`ι = Bool` the double terms `diff[u₁,u₂]` of §3.1.4. -/
abbrev Val (S : Signature) (α : S.Srt → Type) (ι : Type) (τ : S.Srt) : Type :=
  ι → Term S α τ

namespace Val

/-- `u =ᴱ v`: the components are `E`-equal one by one. This is `=_E` for `ι = Unit` and the
double `=_E` of §3.1.4 for `ι = Bool`. -/
def Eqv (E : Rules S α) {τ : S.Srt} (u v : Val S α ι τ) : Prop := ∀ i, Conv E (u i) (v i)

/-- `u ≠ᴱ v`: *no* component is `E`-equal, which is the double `≠_E` of §3.1.4. -/
def Neqv (E : Rules S α) {τ : S.Srt} (u v : Val S α ι τ) : Prop := ∀ i, ¬ Conv E (u i) (v i)

/-- `u ↑ᴱ v`: neither `=ᴱ` nor `≠ᴱ`, the divergence of §3.1.4. -/
def Div (E : Rules S α) {τ : S.Srt} (u v : Val S α ι τ) : Prop := ¬ Eqv E u v ∧ ¬ Neqv E u v

/-- A public value: every component is a public term. -/
def Pub [Kinds S] {τ : S.Srt} (u : Val S α ι τ) : Prop := ∀ i, PubTerm (u i)

/-- Component `i` has its names among `N i`. -/
def NamesIn [Kinds S] (N : ι → Finset S.Op) {τ : S.Srt} (u : Val S α ι τ) : Prop :=
  ∀ i, Specification.NamesIn (N i) (u i)

/-- No component contains the symbol `f`. -/
def Avoids (f : S.Op) {τ : S.Srt} (u : Val S α ι τ) : Prop := ∀ i, ¬ Occurs f (u i)

/-- A closed value: no component has a variable. -/
def Closed [DecidableEq (Sigma α)] {τ : S.Srt} (u : Val S α ι τ) : Prop :=
  ∀ i, (u i).varFinset = ∅

/-- `u{x ↦ t}`, component by component. -/
noncomputable def substVar [DecidableEq (Sigma α)] {τ : S.Srt} (u : Val S α ι τ)
    {υ₀ : S.Srt} (x : α υ₀) (t : Val S α ι υ₀) : Val S α ι τ :=
  fun i => (u i).subst (Term.substVar x (t i))

/-- Reindexing a value. -/
abbrev map (f : ι' → ι) {τ : S.Srt} (u : Val S α ι τ) : Val S α ι' τ := u ∘ f

@[simp] theorem map_const (f : ι' → ι) {τ : S.Srt} (t : Term S α τ) :
    map f (fun _ : ι => t) = fun _ : ι' => t := rfl

/-- Reindexing preserves `=ᴱ`: a fortiori, so do the projections `fst` and `snd`. -/
theorem Eqv.map {E : Rules S α} {τ : S.Srt} {u v : Val S α ι τ} (h : Eqv E u v)
    (f : ι' → ι) : Eqv E (u.map f) (v.map f) := fun i => h (f i)

/-- Reindexing preserves `≠ᴱ`. -/
theorem Neqv.map {E : Rules S α} {τ : S.Srt} {u v : Val S α ι τ} (h : Neqv E u v)
    (f : ι' → ι) : Neqv E (u.map f) (v.map f) := fun i => h (f i)

/-- With one component, `≠ᴱ` is the negation of `=ᴱ`: divergence needs two components that
disagree, so it cannot happen for the single processes of §3.1.1. -/
theorem not_div [Subsingleton ι] {E : Rules S α} {τ : S.Srt} (u v : Val S α ι τ) :
    ¬ Div E u v := by
  rintro ⟨hne, hnn⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact hne fun i => (hι.false i).elim
  · obtain ⟨i⟩ := hι
    rcases Classical.em (Conv E (u i) (v i)) with h | h
    · exact hne fun j => Subsingleton.elim j i ▸ h
    · exact hnn fun j => Subsingleton.elim j i ▸ h

/-- `=ᴱ` is symmetric, since `=_E` is. -/
theorem Eqv.symm {E : Rules S α} {τ : S.Srt} {u v : Val S α ι τ} (h : Eqv E u v) :
    Eqv E v u := fun i => Relation.EqvGen.symm _ _ (h i)

/-- `≠ᴱ` is symmetric. -/
theorem Neqv.symm {E : Rules S α} {τ : S.Srt} {u v : Val S α ι τ} (h : Neqv E u v) :
    Neqv E v u := fun i hi => h i (Relation.EqvGen.symm _ _ hi)

/-- And so is divergence. -/
theorem Div.symm {E : Rules S α} {τ : S.Srt} {u v : Val S α ι τ} (h : Div E u v) :
    Div E v u := ⟨fun hc => h.1 hc.symm, fun hc => h.2 hc.symm⟩

/-- A value with no free variable, read off a `ClosedIn ∅` hypothesis. -/
theorem closed_of_subset_empty [DecidableEq (Sigma α)] {τ : S.Srt} {u : Val S α ι τ}
    (h : ∀ i, ↑(u i).varFinset ⊆ (∅ : Set (Sigma α))) : u.Closed := fun i => by
  simpa using h i

theorem substVar_map [DecidableEq (Sigma α)] {τ υ₀ : S.Srt} (u : Val S α ι τ) (x : α υ₀)
    (t : Val S α ι υ₀) (f : ι' → ι) :
    (u.substVar x t).map f = (u.map f).substVar x (t.map f) := rfl

end Val

/-! ## Processes -/

/-- The processes of §3.1.1, with `ι`-indexed values: `ι = Unit` gives the processes of the
grammar of §3.1.1 and `ι = Bool` the bi-processes of §3.1.4. -/
inductive Proc (S : Signature) (α : S.Srt → Type) (ι : Type) : Type where
  | /-- The empty process `0`. -/
    nil
  | /-- Parallel composition `P | Q`. -/
    par (P Q : Proc S α ι)
  | /-- Replication `!P`. -/
    repl (P : Proc S α ι)
  | /-- Reception `u(x).P` on the channel `u`. -/
    input {τ υ : S.Srt} (u : Val S α ι τ) (x : α υ) (P : Proc S α ι)
  | /-- Emission `ū⟨v⟩.P` of `v` on the channel `u`. -/
    output {τ υ : S.Srt} (u : Val S α ι τ) (v : Val S α ι υ) (P : Proc S α ι)
  | /-- The equality test `if u = v then P else Q`. -/
    ite {τ : S.Srt} (u v : Val S α ι τ) (P Q : Proc S α ι)
  | /-- Name creation `new x.P`. -/
    new {τ : S.Srt} (x : α τ) (P : Proc S α ι)
  | /-- Waiting for the next phase, `wait.P`. -/
    wait (P : Proc S α ι)

namespace Proc

/-- A process whose values are all transformed in the same way. Reindexing the components
(`Proc.map` below) and replacing constants (§3.2) are both instances, so the inversion
lemmas of `Specification.Projection` are proved once for this operation. -/
def vmap (F : ∀ τ : S.Srt, Val S α ι τ → Val S α ι' τ) : Proc S α ι → Proc S α ι'
  | .nil => .nil
  | .par P Q => .par (P.vmap F) (Q.vmap F)
  | .repl P => .repl (P.vmap F)
  | .input u x P => .input (F _ u) x (P.vmap F)
  | .output u v P => .output (F _ u) (F _ v) (P.vmap F)
  | .ite u v P Q => .ite (F _ u) (F _ v) (P.vmap F) (Q.vmap F)
  | .new x P => .new x (P.vmap F)
  | .wait P => .wait (P.vmap F)

@[simp] theorem vmap_nil (F : ∀ τ : S.Srt, Val S α ι τ → Val S α ι' τ) :
    (Proc.nil : Proc S α ι).vmap F = .nil := rfl

@[simp] theorem vmap_par (F : ∀ τ : S.Srt, Val S α ι τ → Val S α ι' τ) (P Q : Proc S α ι) :
    (P.par Q).vmap F = (P.vmap F).par (Q.vmap F) := rfl

@[simp] theorem vmap_repl (F : ∀ τ : S.Srt, Val S α ι τ → Val S α ι' τ) (P : Proc S α ι) :
    P.repl.vmap F = (P.vmap F).repl := rfl

@[simp] theorem vmap_input (F : ∀ τ : S.Srt, Val S α ι τ → Val S α ι' τ) {τ υ : S.Srt}
    (u : Val S α ι τ) (x : α υ) (P : Proc S α ι) :
    (Proc.input u x P).vmap F = .input (F _ u) x (P.vmap F) := rfl

@[simp] theorem vmap_output (F : ∀ τ : S.Srt, Val S α ι τ → Val S α ι' τ) {τ υ : S.Srt}
    (u : Val S α ι τ) (v : Val S α ι υ) (P : Proc S α ι) :
    (Proc.output u v P).vmap F = .output (F _ u) (F _ v) (P.vmap F) := rfl

@[simp] theorem vmap_ite (F : ∀ τ : S.Srt, Val S α ι τ → Val S α ι' τ) {τ : S.Srt}
    (u v : Val S α ι τ) (P Q : Proc S α ι) :
    (Proc.ite u v P Q).vmap F = .ite (F _ u) (F _ v) (P.vmap F) (Q.vmap F) := rfl

@[simp] theorem vmap_new (F : ∀ τ : S.Srt, Val S α ι τ → Val S α ι' τ) {τ : S.Srt}
    (x : α τ) (P : Proc S α ι) : (Proc.new x P).vmap F = .new x (P.vmap F) := rfl

@[simp] theorem vmap_wait (F : ∀ τ : S.Srt, Val S α ι τ → Val S α ι' τ) (P : Proc S α ι) :
    P.wait.vmap F = (P.vmap F).wait := rfl

/-- Reindexing the components of a process. The projections of §3.1.4 are the two
reindexings along `Unit → Bool`. -/
def map (f : ι' → ι) : Proc S α ι → Proc S α ι'
  | .nil => .nil
  | .par P Q => .par (P.map f) (Q.map f)
  | .repl P => .repl (P.map f)
  | .input u x P => .input (u.map f) x (P.map f)
  | .output u v P => .output (u.map f) (v.map f) (P.map f)
  | .ite u v P Q => .ite (u.map f) (v.map f) (P.map f) (Q.map f)
  | .new x P => .new x (P.map f)
  | .wait P => .wait (P.map f)

theorem map_eq_vmap (f : ι' → ι) (P : Proc S α ι) :
    P.map f = P.vmap (fun _ u => u.map f) := by
  induction P <;> simp_all [map, vmap]

@[simp] theorem map_nil (f : ι' → ι) : (Proc.nil : Proc S α ι).map f = .nil := rfl

@[simp] theorem map_par (f : ι' → ι) (P Q : Proc S α ι) :
    (P.par Q).map f = (P.map f).par (Q.map f) := rfl

@[simp] theorem map_repl (f : ι' → ι) (P : Proc S α ι) :
    P.repl.map f = (P.map f).repl := rfl

@[simp] theorem map_input (f : ι' → ι) {τ υ : S.Srt} (u : Val S α ι τ) (x : α υ)
    (P : Proc S α ι) : (Proc.input u x P).map f = .input (u.map f) x (P.map f) := rfl

@[simp] theorem map_output (f : ι' → ι) {τ υ : S.Srt} (u : Val S α ι τ) (v : Val S α ι υ)
    (P : Proc S α ι) : (Proc.output u v P).map f = .output (u.map f) (v.map f) (P.map f) :=
  rfl

@[simp] theorem map_ite (f : ι' → ι) {τ : S.Srt} (u v : Val S α ι τ) (P Q : Proc S α ι) :
    (Proc.ite u v P Q).map f = .ite (u.map f) (v.map f) (P.map f) (Q.map f) := rfl

@[simp] theorem map_new (f : ι' → ι) {τ : S.Srt} (x : α τ) (P : Proc S α ι) :
    (Proc.new x P).map f = .new x (P.map f) := rfl

@[simp] theorem map_wait (f : ι' → ι) (P : Proc S α ι) :
    P.wait.map f = (P.map f).wait := rfl

@[simp] theorem map_id (P : Proc S α ι) : P.map id = P := by
  induction P <;> simp_all [map]

@[simp] theorem map_map (f : ι' → ι) (g : ι'' → ι') (P : Proc S α ι) :
    (P.map f).map g = P.map (f ∘ g) := by
  induction P <;> simp_all [map, Function.comp_def]

/-- `fst(P)`: the first projection of a bi-process (§3.1.4). -/
abbrev fst (P : Proc S α Bool) : Proc S α Unit := P.map fun _ => true

/-- `snd(P)`: the second projection of a bi-process (§3.1.4). -/
abbrev snd (P : Proc S α Bool) : Proc S α Unit := P.map fun _ => false

/-- `P{x ↦ t}`: substituting the value `t` for the variable `x`. The binders of `input` and
`new` shadow `x`; nothing else has to be renamed because the semantics only substitutes
closed values. -/
noncomputable def substVar [DecidableEq (Sigma α)] {υ₀ : S.Srt} (x : α υ₀)
    (t : Val S α ι υ₀) : Proc S α ι → Proc S α ι
  | .nil => .nil
  | .par P Q => .par (P.substVar x t) (Q.substVar x t)
  | .repl P => .repl (P.substVar x t)
  | .input u y P =>
      .input (u.substVar x t) y
        (if (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α) then P else P.substVar x t)
  | .output u v P => .output (u.substVar x t) (v.substVar x t) (P.substVar x t)
  | .ite u v P Q =>
      .ite (u.substVar x t) (v.substVar x t) (P.substVar x t) (Q.substVar x t)
  | .new y P =>
      .new y (if (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α) then P else P.substVar x t)
  | .wait P => .wait (P.substVar x t)

/-- Substitution commutes with reindexing: this is what makes the projections of §3.1.4
compatible with the rules (comm) and (new). -/
theorem substVar_map [DecidableEq (Sigma α)] {υ₀ : S.Srt} (x : α υ₀) (t : Val S α ι υ₀)
    (P : Proc S α ι) (f : ι' → ι) :
    (P.substVar x t).map f = (P.map f).substVar x (t.map f) := by
  induction P with
  | input u y P ih =>
    by_cases hy : (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α)
    · simp only [substVar, map, ite_eq_left hy, Val.substVar_map]
    · simp only [substVar, map, ite_eq_right hy, Val.substVar_map, ih]
  | new y P ih =>
    by_cases hy : (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α)
    · simp only [substVar, map, ite_eq_left hy]
    · simp only [substVar, map, ite_eq_right hy, ih]
  | _ => simp_all [substVar, map, Val.substVar_map]

/-! ### Free variables and closedness -/

/-- `P` has no free variable outside `V`. -/
def ClosedIn [DecidableEq (Sigma α)] (V : Set (Sigma α)) : Proc S α ι → Prop
  | .nil => True
  | .par P Q => P.ClosedIn V ∧ Q.ClosedIn V
  | .repl P => P.ClosedIn V
  | .input u x P => (∀ i, ↑(u i).varFinset ⊆ V) ∧ P.ClosedIn (insert ⟨_, x⟩ V)
  | .output u v P =>
      (∀ i, ↑(u i).varFinset ⊆ V) ∧ (∀ i, ↑(v i).varFinset ⊆ V) ∧ P.ClosedIn V
  | .ite u v P Q =>
      (∀ i, ↑(u i).varFinset ⊆ V) ∧ (∀ i, ↑(v i).varFinset ⊆ V) ∧
        P.ClosedIn V ∧ Q.ClosedIn V
  | .new x P => P.ClosedIn (insert ⟨_, x⟩ V)
  | .wait P => P.ClosedIn V

/-- A closed process: no free variables (§3.1.1). -/
def Closed [DecidableEq (Sigma α)] (P : Proc S α ι) : Prop := P.ClosedIn ∅

section ClosedIn

variable [DecidableEq (Sigma α)]

theorem ClosedIn.mono {P : Proc S α ι} {V V' : Set (Sigma α)} (hsub : V ⊆ V')
    (h : P.ClosedIn V) : P.ClosedIn V' := by
  induction P generalizing V V' with
  | nil => trivial
  | par P Q ihP ihQ => exact ⟨ihP hsub h.1, ihQ hsub h.2⟩
  | repl P ih => exact ih hsub h
  | input u y P ih =>
    exact ⟨fun i => subset_trans (h.1 i) hsub, ih (Set.insert_subset_insert hsub) h.2⟩
  | output u v P ih =>
    exact ⟨fun i => subset_trans (h.1 i) hsub, fun i => subset_trans (h.2.1 i) hsub,
      ih hsub h.2.2⟩
  | ite u v P Q ihP ihQ =>
    exact ⟨fun i => subset_trans (h.1 i) hsub, fun i => subset_trans (h.2.1 i) hsub,
      ihP hsub h.2.2.1, ihQ hsub h.2.2.2⟩
  | new y P ih => exact ih (Set.insert_subset_insert hsub) h
  | wait P ih => exact ih hsub h

/-- Substituting a closed term removes one variable from those a term may use. -/
theorem varFinset_substVar_subset {υ₀ : S.Srt} {x : α υ₀} {s : Term S α υ₀}
    (hs : s.varFinset = ∅) {τ : S.Srt} {u : Term S α τ} {V : Set (Sigma α)}
    (hu : ↑u.varFinset ⊆ insert (⟨υ₀, x⟩ : Sigma α) V) :
    ↑(u.subst (Term.substVar x s)).varFinset ⊆ V := by
  intro z hz
  simp only [Finset.mem_coe, Term.varFinset_subst, Finset.mem_biUnion] at hz
  obtain ⟨w, hw, hz⟩ := hz
  by_cases hwx : w = (⟨υ₀, x⟩ : Sigma α)
  · subst hwx
    rw [Term.substVar_self] at hz
    simp [hs] at hz
  · rw [Term.substVar_of_ne _ _ _ hwx] at hz
    simp only [Term.varFinset_var, Finset.mem_singleton] at hz
    subst hz
    rcases hu hw with h | h
    · exact absurd h hwx
    · exact h

/-- **Substituting a closed value removes its variable from the free ones.** This is the
half of Definition 3.1 that the rules (comm) and (new) need: a configuration whose processes
are closed stays that way. -/
theorem ClosedIn.substVar {υ₀ : S.Srt} {x : α υ₀} {t : Val S α ι υ₀} (ht : t.Closed)
    {P : Proc S α ι} {V : Set (Sigma α)}
    (h : P.ClosedIn (insert (⟨υ₀, x⟩ : Sigma α) V)) : (P.substVar x t).ClosedIn V := by
  induction P generalizing V with
  | nil => trivial
  | par P Q ihP ihQ => exact ⟨ihP h.1, ihQ h.2⟩
  | repl P ih => exact ih h
  | output u v P ih =>
    exact ⟨fun i => varFinset_substVar_subset (ht i) (h.1 i),
      fun i => varFinset_substVar_subset (ht i) (h.2.1 i), ih h.2.2⟩
  | ite u v P Q ihP ihQ =>
    exact ⟨fun i => varFinset_substVar_subset (ht i) (h.1 i),
      fun i => varFinset_substVar_subset (ht i) (h.2.1 i), ihP h.2.2.1, ihQ h.2.2.2⟩
  | wait P ih => exact ih h
  | input u y P ih =>
    have h2 : P.ClosedIn (insert (⟨_, y⟩ : Sigma α) (insert (⟨υ₀, x⟩ : Sigma α) V)) := h.2
    rw [Proc.substVar]
    refine ⟨fun i => varFinset_substVar_subset (ht i) (h.1 i), ?_⟩
    by_cases hy : (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α)
    · rw [ite_eq_left hy]
      refine ClosedIn.mono ?_ h2
      rw [hy]
      simp
    · rw [ite_eq_right hy]
      exact ih (ClosedIn.mono (Set.insert_comm ..).subset h2)
  | new y P ih =>
    have h2 : P.ClosedIn (insert (⟨_, y⟩ : Sigma α) (insert (⟨υ₀, x⟩ : Sigma α) V)) := h
    rw [Proc.substVar]
    by_cases hy : (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α)
    · rw [ite_eq_left hy]
      change P.ClosedIn (insert (⟨_, y⟩ : Sigma α) V)
      refine ClosedIn.mono ?_ h2
      rw [hy]
      simp
    · rw [ite_eq_right hy]
      change (P.substVar x t).ClosedIn (insert (⟨_, y⟩ : Sigma α) V)
      exact ih (ClosedIn.mono (Set.insert_comm ..).subset h2)

/-- Reindexing the components does not change the free variables. -/
theorem ClosedIn.map (f : ι' → ι) {P : Proc S α ι} {V : Set (Sigma α)} (h : P.ClosedIn V) :
    (P.map f).ClosedIn V := by
  induction P generalizing V with
  | nil => trivial
  | par P Q ihP ihQ => exact ⟨ihP h.1, ihQ h.2⟩
  | repl P ih => exact ih h
  | input u y P ih => exact ⟨fun i => h.1 (f i), ih h.2⟩
  | output u v P ih => exact ⟨fun i => h.1 (f i), fun i => h.2.1 (f i), ih h.2.2⟩
  | ite u v P Q ihP ihQ =>
    exact ⟨fun i => h.1 (f i), fun i => h.2.1 (f i), ihP h.2.2.1, ihQ h.2.2.2⟩
  | new y P ih => exact ih h
  | wait P ih => exact ih h

/-- A closed process stays closed when a closed value is substituted for a variable it does
not have free. -/
theorem Closed.substVar {υ₀ : S.Srt} {x : α υ₀} {t : Val S α ι υ₀} (ht : t.Closed)
    {P : Proc S α ι} (hP : P.ClosedIn {⟨υ₀, x⟩}) : (P.substVar x t).Closed :=
  ClosedIn.substVar ht (by simpa using hP)

end ClosedIn

/-! ### Avoiding a symbol

The may-test of Proposition 3.6 signals on a constant chosen fresh, and what makes that signal
recognisable is that the rest of the system avoids the constant altogether.
-/

section Avoids

variable {f : S.Op}

/-- The symbol `f` occurs nowhere in the process. -/
def Avoids (f : S.Op) : Proc S α ι → Prop
  | .nil => True
  | .par P Q => P.Avoids f ∧ Q.Avoids f
  | .repl P => P.Avoids f
  | .input u _ P => u.Avoids f ∧ P.Avoids f
  | .output u v P => u.Avoids f ∧ v.Avoids f ∧ P.Avoids f
  | .ite u v P Q => u.Avoids f ∧ v.Avoids f ∧ P.Avoids f ∧ Q.Avoids f
  | .new _ P => P.Avoids f
  | .wait P => P.Avoids f

/-- Substituting a value that avoids `f` into a term that avoids `f`. -/
theorem avoids_subst {τ : S.Srt} {t : Term S α τ} (ht : ¬ Occurs f t) {σ : Subst S α α}
    (hσ : ∀ (υ : S.Srt) (x : α υ), ¬ Occurs f (σ υ x)) : ¬ Occurs f (t.subst σ) := by
  intro hocc
  rcases occurs_subst hocc with h | ⟨υ, x, h⟩
  · exact ht h
  · exact hσ υ x h

variable [DecidableEq (Sigma α)]

theorem Val.Avoids.substVar {τ υ₀ : S.Srt} {u : Val S α ι τ} (hu : u.Avoids f) {x : α υ₀}
    {t : Val S α ι υ₀} (ht : t.Avoids f) : (u.substVar x t).Avoids f := by
  intro i
  refine avoids_subst (hu i) fun υ w => ?_
  by_cases hw : (⟨υ, w⟩ : Sigma α) = ⟨υ₀, x⟩
  · obtain ⟨rfl, hw'⟩ := Sigma.mk.injEq .. ▸ hw
    obtain rfl := eq_of_heq hw'
    rw [Term.substVar_self]
    exact ht i
  · rw [Term.substVar_of_ne _ _ _ hw]
    exact fun hc => Occurs.var_inv hc

theorem Avoids.substVar {υ₀ : S.Srt} {x : α υ₀} {t : Val S α ι υ₀} (ht : t.Avoids f)
    {P : Proc S α ι} (hP : P.Avoids f) : (P.substVar x t).Avoids f := by
  induction P with
  | nil => trivial
  | par P Q ihP ihQ => exact ⟨ihP hP.1, ihQ hP.2⟩
  | repl P ih => exact ih hP
  | output u v P ih =>
    exact ⟨Val.Avoids.substVar hP.1 ht, Val.Avoids.substVar hP.2.1 ht, ih hP.2.2⟩
  | ite u v P Q ihP ihQ =>
    exact ⟨Val.Avoids.substVar hP.1 ht, Val.Avoids.substVar hP.2.1 ht, ihP hP.2.2.1, ihQ hP.2.2.2⟩
  | wait P ih => exact ih hP
  | input u y P ih =>
    rw [Proc.substVar]
    refine ⟨Val.Avoids.substVar hP.1 ht, ?_⟩
    by_cases hy : (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α)
    · rw [ite_eq_left hy]
      exact hP.2
    · rw [ite_eq_right hy]
      exact ih hP.2
  | new y P ih =>
    rw [Proc.substVar]
    by_cases hy : (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α)
    · rw [ite_eq_left hy]
      exact hP
    · rw [ite_eq_right hy]
      exact ih hP

end Avoids

/-! ### Public processes and the names of a process -/

section Kinds

variable [Kinds S]

/-- A public process: every term occurring in it is public (§3.1.1). -/
def Public : Proc S α ι → Prop
  | .nil => True
  | .par P Q => P.Public ∧ Q.Public
  | .repl P => P.Public
  | .input u _ P => u.Pub ∧ P.Public
  | .output u v P => u.Pub ∧ v.Pub ∧ P.Public
  | .ite u v P Q => u.Pub ∧ v.Pub ∧ P.Public ∧ Q.Public
  | .new _ P => P.Public
  | .wait P => P.Public

/-- The names of component `i` of `P` are among `N i`. -/
def NamesIn (N : ι → Finset S.Op) : Proc S α ι → Prop
  | .nil => True
  | .par P Q => P.NamesIn N ∧ Q.NamesIn N
  | .repl P => P.NamesIn N
  | .input u _ P => u.NamesIn N ∧ P.NamesIn N
  | .output u v P => u.NamesIn N ∧ v.NamesIn N ∧ P.NamesIn N
  | .ite u v P Q => u.NamesIn N ∧ v.NamesIn N ∧ P.NamesIn N ∧ Q.NamesIn N
  | .new _ P => P.NamesIn N
  | .wait P => P.NamesIn N

/-- Having one's names in `N` is monotone in `N`. -/
theorem NamesIn.mono {N N' : ι → Finset S.Op} (hsub : ∀ i, N i ⊆ N' i) {P : Proc S α ι}
    (h : P.NamesIn N) : P.NamesIn N' := by
  induction P with
  | nil => trivial
  | par P Q ihP ihQ => exact ⟨ihP h.1, ihQ h.2⟩
  | repl P ih => exact ih h
  | input u y P ih => exact ⟨fun i n hn hocc => hsub i (h.1 i n hn hocc), ih h.2⟩
  | output u v P ih =>
    exact ⟨fun i n hn hocc => hsub i (h.1 i n hn hocc),
      fun i n hn hocc => hsub i (h.2.1 i n hn hocc), ih h.2.2⟩
  | ite u v P Q ihP ihQ =>
    exact ⟨fun i n hn hocc => hsub i (h.1 i n hn hocc),
      fun i n hn hocc => hsub i (h.2.1 i n hn hocc), ihP h.2.2.1, ihQ h.2.2.2⟩
  | new y P ih => exact ih h
  | wait P ih => exact ih h

/-- The names of a substituted term come from the term or from the substitution. -/
theorem namesIn_subst {N : Finset S.Op} {τ : S.Srt} {t : Term S α τ}
    (ht : Specification.NamesIn N t) {σ : Subst S α α}
    (hσ : ∀ (υ : S.Srt) (x : α υ), Specification.NamesIn N (σ υ x)) :
    Specification.NamesIn N (t.subst σ) := by
  intro n hn hocc
  rcases occurs_subst hocc with h | ⟨υ, x, h⟩
  · exact ht n hn h
  · exact hσ υ x n hn h

section NamesInSubst

variable [DecidableEq (Sigma α)]

theorem Val.NamesIn.substVar {N : ι → Finset S.Op} {τ υ₀ : S.Srt} {u : Val S α ι τ}
    (hu : u.NamesIn N) {x : α υ₀} {t : Val S α ι υ₀} (ht : t.NamesIn N) :
    (u.substVar x t).NamesIn N := by
  intro i
  refine namesIn_subst (hu i) fun υ w => ?_
  by_cases hw : (⟨υ, w⟩ : Sigma α) = ⟨υ₀, x⟩
  · obtain ⟨rfl, hw'⟩ := Sigma.mk.injEq .. ▸ hw
    obtain rfl := eq_of_heq hw'
    rw [Term.substVar_self]
    exact ht i
  · rw [Term.substVar_of_ne _ _ _ hw]
    intro n _ hc
    cases hc

theorem NamesIn.substVar {N : ι → Finset S.Op} {υ₀ : S.Srt} {x : α υ₀}
    {t : Val S α ι υ₀} (ht : t.NamesIn N) {P : Proc S α ι} (hP : P.NamesIn N) :
    (P.substVar x t).NamesIn N := by
  induction P with
  | nil => trivial
  | par P Q ihP ihQ => exact ⟨ihP hP.1, ihQ hP.2⟩
  | repl P ih => exact ih hP
  | output u v P ih =>
    exact ⟨Val.NamesIn.substVar hP.1 ht, Val.NamesIn.substVar hP.2.1 ht, ih hP.2.2⟩
  | ite u v P Q ihP ihQ =>
    exact ⟨Val.NamesIn.substVar hP.1 ht, Val.NamesIn.substVar hP.2.1 ht,
      ihP hP.2.2.1, ihQ hP.2.2.2⟩
  | wait P ih => exact ih hP
  | input u y P ih =>
    rw [Proc.substVar]
    refine ⟨Val.NamesIn.substVar hP.1 ht, ?_⟩
    by_cases hy : (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α)
    · rw [ite_eq_left hy]
      exact hP.2
    · rw [ite_eq_right hy]
      exact ih hP.2
  | new y P ih =>
    rw [Proc.substVar]
    by_cases hy : (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α)
    · rw [ite_eq_left hy]
      exact hP
    · rw [ite_eq_right hy]
      exact ih hP

end NamesInSubst

/-- A public process has no names, so it lives in every name context. -/
theorem Public.namesIn {P : Proc S α ι} (hP : P.Public) (N : ι → Finset S.Op) :
    P.NamesIn N := by
  induction P with
  | _ =>
    simp_all [Public, NamesIn, Val.NamesIn, Val.Pub,
      fun (u : Term S α _) => PubTerm.namesIn (t := u)]

/-- A restricted process avoids every name the restriction leaves out. -/
theorem NamesIn.avoids {N : ι → Finset S.Op} {P : Proc S α ι} (h : P.NamesIn N) {n : S.Op}
    (hn : Kinds.Nm n) (hnot : ∀ i, n ∉ N i) : P.Avoids n := by
  induction P with
  | nil => trivial
  | par P Q ihP ihQ => exact ⟨ihP h.1, ihQ h.2⟩
  | repl P ih => exact ih h
  | input u y P ih => exact ⟨fun i hocc => hnot i (h.1 i n hn hocc), ih h.2⟩
  | output u v P ih =>
    exact ⟨fun i hocc => hnot i (h.1 i n hn hocc), fun i hocc => hnot i (h.2.1 i n hn hocc),
      ih h.2.2⟩
  | ite u v P Q ihP ihQ =>
    exact ⟨fun i hocc => hnot i (h.1 i n hn hocc), fun i hocc => hnot i (h.2.1 i n hn hocc),
      ihP h.2.2.1, ihQ h.2.2.2⟩
  | new y P ih => exact ih h
  | wait P ih => exact ih h

/-- Reindexing preserves publicness. -/
theorem Public.map {P : Proc S α ι} (hP : P.Public) (f : ι' → ι) : (P.map f).Public := by
  induction P with
  | _ => simp_all [Proc.Public, Proc.map, Val.Pub, Val.map, Function.comp_def]

/-- Reindexing keeps the names of each component where they were. -/
theorem NamesIn.map {N : ι → Finset S.Op} {P : Proc S α ι} (hP : P.NamesIn N) (f : ι' → ι) :
    (P.map f).NamesIn (N ∘ f) := by
  induction P with
  | _ => simp_all [Proc.NamesIn, Proc.map, Val.NamesIn, Val.map, Function.comp_def]

end Kinds

end Proc

end Specification
