import Specification.Equivalences

/-!
# The open semantics (§3.3)

The security properties of §3.1–3.2 all quantify over the *public configurations* running alongside
the process under study. §3.3 removes that quantifier: a configuration is augmented with the set `𝒮`
of messages the attacker knows, and the attacker's moves become rules of the transition relation
itself. What used to be "for some public `ℒ`, `ℒ | 𝒦 ⇑`" becomes the reachability of a divergent
*extended* configuration (`th:cc_sem_ouv`).

This file sets up the machinery:

* `Deducible` is the thesis' `ℱpub[𝒮]`: the double values the attacker can build out of `𝒮`
  by applying public symbols. Its two basic properties are monotonicity and a cut rule
  (`Deducible.mono`, `Deducible.bind`).
* `ExtConfig` is an extended double configuration `𝒦; 𝒮`, and `ExtConfig.of` is `ℐ(𝒦)`.
* `OpenTransition` is `tab:ex_primitives2` and `OpenDiverges` is `tab:sem2`.
* `Proc.exprs` is `expr(P)`, the set of values a process mentions, and `Proc.ExprsIn` is the
  condition `expr(P) ⊆ ℱpub[𝒳¹ ∪ 𝒮]` under which a process is one the attacker could have
  written.
* `dsubst` instantiates a *simple* process or term by a substitution with *double* values —
  the operation the thesis writes `Pσ` in `lem:corr_loc`, where `P` is simple and `σ` double, so
  that `Pσ` is a bi-process and `P` itself is what the attacker runs once `σ` is empty.
  `deducible_img_iff` identifies `ℱpub[im(σ)]` with the values of that form.
-/

namespace Specification

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι ι' : Type}

/-! ## What the attacker knows -/

/-- A message: a double value together with its sort. -/
abbrev Know (S : Signature) (α : S.Srt → Type) (ι : Type) := (τ : S.Srt) × Val S α ι τ

section Deducible

variable [Kinds S]

/-- `ℱpub[𝒮]`: the double values the attacker can build from `𝒮`, applying public symbols
componentwise (§3.3.1). -/
inductive Deducible (D : Set (Know S α ι)) : ∀ {τ : S.Srt}, Val S α ι τ → Prop
  | /-- A known message. -/
    known {τ : S.Srt} {u : Val S α ι τ} (h : (⟨τ, u⟩ : Know S α ι) ∈ D) : Deducible D u
  | /-- A public symbol applied to deducible values, the same symbol in every component. -/
    app {τ : S.Srt} {f : S.Op} (hf : S.resSort f = τ) (hpub : Kinds.Pub f)
      (us : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i))
      (h : ∀ i, Deducible D (us i)) :
      Deducible D (fun j => .app f hf fun i => us i j)

/-- Knowing more can only help. -/
theorem Deducible.mono {D D' : Set (Know S α ι)} (hsub : D ⊆ D') {τ : S.Srt}
    {u : Val S α ι τ} (h : Deducible D u) : Deducible D' u := by
  induction h with
  | known hk => exact .known (hsub hk)
  | app hf hpub us _ ih => exact .app hf hpub us ih

/-- The cut rule: what is deducible from deducible messages is deducible. -/
theorem Deducible.bind {D D' : Set (Know S α ι)} (hD : ∀ k ∈ D, Deducible D' k.2)
    {τ : S.Srt} {u : Val S α ι τ} (h : Deducible D u) : Deducible D' u := by
  induction h with
  | known hk => exact hD _ hk
  | app hf hpub us _ ih => exact .app hf hpub us ih

end Deducible

/-- `𝒳¹`: the simple variables, as diagonal double values. -/
def diagVars (S : Signature) (α : S.Srt → Type) (ι : Type) : Set (Know S α ι) :=
  {k | ∃ (τ : S.Srt) (x : α τ), k = ⟨τ, fun _ => .var x⟩}

theorem mem_diagVars {τ : S.Srt} (x : α τ) :
    (⟨τ, fun _ => .var x⟩ : Know S α ι) ∈ diagVars S α ι := ⟨τ, x, rfl⟩

/-! ## Instantiating a simple term by double values -/

/-- `Mσ` for a simple term `M` and a substitution `σ` with double values. -/
def dsubst (σ : ∀ τ : S.Srt, α τ → Val S α ι τ) {τ : S.Srt} (M : Term S α τ) :
    Val S α ι τ := fun i => M.subst fun υ x => σ υ x i

@[simp] theorem dsubst_var (σ : ∀ τ : S.Srt, α τ → Val S α ι τ) {τ : S.Srt} (x : α τ) :
    dsubst σ (Term.var x) = σ τ x := rfl

@[simp] theorem dsubst_app (σ : ∀ τ : S.Srt, α τ → Val S α ι τ) {τ : S.Srt} (f : S.Op)
    (hf : S.resSort f = τ) (ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) :
    dsubst σ (Term.app f hf ts) = fun j => .app f hf fun i => dsubst σ (ts i) j :=
  funext fun _ => Term.subst_app ..

/-- The substitution naming each variable by itself: `dsubst` along it is the diagonal. -/
def dsubstVars (S : Signature) (α : S.Srt → Type) (ι : Type) :
    ∀ τ : S.Srt, α τ → Val S α ι τ := fun _ x _ => .var x

section Img

variable [Kinds S] [DecidableEq (Sigma α)]

/-- `im(σ)` restricted to the variables of `D`: the messages the attacker holds when it has
named them by those variables. -/
def img (σ : ∀ τ : S.Srt, α τ → Val S α ι τ) (D : Set (Sigma α)) : Set (Know S α ι) :=
  {k | ∃ x ∈ D, k = ⟨x.1, σ x.1 x.2⟩}

/-- Every public term over the named variables is deducible. -/
theorem deducible_dsubst {σ : ∀ τ : S.Srt, α τ → Val S α ι τ} {D : Set (Sigma α)}
    {τ : S.Srt} {M : Term S α τ} (hM : PubTerm M) (hvar : ↑M.varFinset ⊆ D) :
    Deducible (img σ D) (dsubst σ M) := by
  induction M with
  | var x =>
    refine .known ⟨⟨_, x⟩, hvar ?_, rfl⟩
    simp
  | app f hf ts ih =>
    rw [dsubst_app]
    refine .app hf (hM f (Occurs.head hf ts)) _ fun i => ih i ?_ ?_
    · exact fun g hg => hM g (Occurs.arg ts i hg)
    · refine subset_trans ?_ hvar
      intro z hz
      simp only [Finset.mem_coe, Term.varFinset_app, Finset.mem_biUnion] at hz ⊢
      exact ⟨i, Finset.mem_univ i, hz⟩

/-- And conversely: `ℱpub[im(σ)]` is exactly the set of values `Mσ` for `M` a public term
over the named variables. -/
theorem exists_dsubst_of_deducible {σ : ∀ τ : S.Srt, α τ → Val S α ι τ} {D : Set (Sigma α)}
    {τ : S.Srt} {u : Val S α ι τ} (h : Deducible (img σ D) u) :
    ∃ M : Term S α τ, PubTerm M ∧ ↑M.varFinset ⊆ D ∧ u = dsubst σ M := by
  induction h with
  | @known τ' u hk =>
    obtain ⟨⟨υ, x⟩, hxD, hk⟩ := hk
    obtain ⟨rfl, hu⟩ := Sigma.ext_iff.mp hk
    refine ⟨.var x, ?_, ?_, ?_⟩
    · intro f hf
      cases hf
    · simpa using hxD
    · simpa using eq_of_heq hu
  | @app τ' f hf hpub us _ ih =>
    choose Ms hMs hvars hus using ih
    refine ⟨.app f hf Ms, ?_, ?_, ?_⟩
    · intro g hg
      cases hg with
      | head _ _ => exact hpub
      | arg _ i hi => exact hMs i g hi
    · intro z hz
      simp only [Finset.mem_coe, Term.varFinset_app, Finset.mem_biUnion] at hz
      obtain ⟨i, -, hi⟩ := hz
      exact hvars i hi
    · funext j
      simp only [dsubst_app]
      exact congrArg _ (funext fun i => congrFun (hus i) j)

end Img

section DiagVars

variable [Kinds S]

/-- `ℱpub[𝒳¹]` is the set of public terms, read diagonally. -/
theorem deducible_diagVars_iff {τ : S.Srt} {u : Val S α ι τ} :
    Deducible (diagVars S α ι) u ↔
      ∃ M : Term S α τ, PubTerm M ∧ u = dsubst (dsubstVars S α ι) M := by
  classical
  constructor
  · intro h
    obtain ⟨M, hM, -, hu⟩ :=
      exists_dsubst_of_deducible (σ := dsubstVars S α ι) (D := Set.univ)
        (h.mono fun k hk => by obtain ⟨τ', x, rfl⟩ := hk; exact ⟨⟨τ', x⟩, trivial, rfl⟩)
    exact ⟨M, hM, hu⟩
  · rintro ⟨M, hM, rfl⟩
    exact (deducible_dsubst (σ := dsubstVars S α ι) (D := Set.univ) hM (by simp)).mono
      fun k hk => by obtain ⟨⟨τ', x⟩, -, rfl⟩ := hk; exact mem_diagVars x

end DiagVars

/-! ## Closed terms and closed values -/

section Closed

variable [DecidableEq (Sigma α)]

/-- A closed term is unaffected by substitution. -/
theorem Term.subst_eq_self_of_closed {τ : S.Srt} {t : Term S α τ} (ht : t.varFinset = ∅)
    (σ : Subst S α α) : t.subst σ = t := by
  induction t with
  | var x => simp at ht
  | app f hf ts ih =>
    rw [Term.subst_app]
    refine congrArg _ (funext fun i => ih i ?_)
    rw [Term.varFinset_app] at ht
    have := Finset.eq_empty_of_forall_notMem (s := (ts i).varFinset) fun z hz =>
      (Finset.notMem_empty z) (ht ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz⟩)
    exact this

/-- A closed value is unaffected by substitution. -/
theorem Val.substVar_eq_self {τ υ₀ : S.Srt} {u : Val S α ι τ} (hu : u.Closed) (x : α υ₀)
    (t : Val S α ι υ₀) : u.substVar x t = u :=
  funext fun i => Term.subst_eq_self_of_closed (hu i) _

end Closed

/-! ## Instantiating a simple process by the attacker's history -/

/-- The variables a process binds. The thesis works up to renaming of bound variables; here the
processes the attacker runs are built with bound variables outside the domain of the history, and
`Proc.boundVars` is what records that. -/
def Proc.boundVars : Proc S α ι → Set (Sigma α)
  | .nil => ∅
  | .par P Q => P.boundVars ∪ Q.boundVars
  | .repl P => P.boundVars
  | .input _ x P => insert ⟨_, x⟩ P.boundVars
  | .output _ _ P => P.boundVars
  | .ite _ _ P Q => P.boundVars ∪ Q.boundVars
  | .new x P => insert ⟨_, x⟩ P.boundVars
  | .wait P => P.boundVars

section BoundVars

variable [DecidableEq (Sigma α)]

/-- Substituting does not change which variables a process binds. -/
theorem Proc.boundVars_substVar {υ : S.Srt} (y : α υ) (t : Val S α ι υ) (P : Proc S α ι) :
    (P.substVar y t).boundVars = P.boundVars := by
  induction P with
  | nil => rfl
  | par P Q ihP ihQ => rw [Proc.substVar, boundVars, boundVars, ihP, ihQ]
  | repl P ih => rw [Proc.substVar, boundVars, boundVars, ih]
  | output u v P ih => rw [Proc.substVar, boundVars, boundVars, ih]
  | ite u v P Q ihP ihQ => rw [Proc.substVar, boundVars, boundVars, ihP, ihQ]
  | wait P ih => rw [Proc.substVar, boundVars, boundVars, ih]
  | input u z P ih =>
    rw [Proc.substVar]
    by_cases hz : (⟨_, z⟩ : Sigma α) = (⟨υ, y⟩ : Sigma α)
    · rw [ite_eq_left hz]
      rfl
    · rw [ite_eq_right hz, boundVars, boundVars, ih]
  | new z P ih =>
    rw [Proc.substVar]
    by_cases hz : (⟨_, z⟩ : Sigma α) = (⟨υ, y⟩ : Sigma α)
    · rw [ite_eq_left hz]
    · rw [ite_eq_right hz, boundVars, boundVars, ih]

end BoundVars

/-- `Pσ`: a *simple* process instantiated by a substitution with double values. This is the thesis'
`Pσ` of `lem:corr_loc`: `P` is what the attacker runs, `σ` records the messages it has received, and
`Pσ` is the bi-process actually alongside `𝒦`. -/
def Proc.dinst (σ : ∀ τ : S.Srt, α τ → Val S α ι τ) (P : Proc S α Unit) : Proc S α ι :=
  P.vmap fun _ u => dsubst σ (u ())

section Dinst

variable (σ : ∀ τ : S.Srt, α τ → Val S α ι τ)

@[simp] theorem Proc.dinst_nil : (Proc.nil : Proc S α Unit).dinst σ = .nil := rfl

@[simp] theorem Proc.dinst_par (P Q : Proc S α Unit) :
    (P.par Q).dinst σ = (P.dinst σ).par (Q.dinst σ) := rfl

@[simp] theorem Proc.dinst_repl (P : Proc S α Unit) :
    P.repl.dinst σ = (P.dinst σ).repl := rfl

@[simp] theorem Proc.dinst_input {τ υ : S.Srt} (u : Val S α Unit τ) (x : α υ)
    (P : Proc S α Unit) :
    (Proc.input u x P).dinst σ = .input (dsubst σ (u ())) x (P.dinst σ) := rfl

@[simp] theorem Proc.dinst_output {τ υ : S.Srt} (u : Val S α Unit τ) (v : Val S α Unit υ)
    (P : Proc S α Unit) :
    (Proc.output u v P).dinst σ = .output (dsubst σ (u ())) (dsubst σ (v ())) (P.dinst σ) := rfl

@[simp] theorem Proc.dinst_ite {τ : S.Srt} (u v : Val S α Unit τ) (P Q : Proc S α Unit) :
    (Proc.ite u v P Q).dinst σ
      = .ite (dsubst σ (u ())) (dsubst σ (v ())) (P.dinst σ) (Q.dinst σ) := rfl

@[simp] theorem Proc.dinst_new {τ : S.Srt} (x : α τ) (P : Proc S α Unit) :
    (Proc.new x P).dinst σ = .new x (P.dinst σ) := rfl

@[simp] theorem Proc.dinst_wait (P : Proc S α Unit) :
    P.wait.dinst σ = (P.dinst σ).wait := rfl

end Dinst

/-- The history extended by naming the newly received message `t` with the variable `y`. -/
noncomputable def extend (σ : ∀ τ : S.Srt, α τ → Val S α ι τ) {υ : S.Srt} (y : α υ)
    (t : Val S α ι υ) [DecidableEq (Sigma α)] : ∀ τ : S.Srt, α τ → Val S α ι τ :=
  fun τ x i => (σ τ x i).subst (Term.substVar y (t i))

section Extend

variable [DecidableEq (Sigma α)]

theorem dsubst_substVar (σ : ∀ τ : S.Srt, α τ → Val S α ι τ) {υ : S.Srt} (y : α υ)
    (t : Val S α ι υ) {τ : S.Srt} (M : Term S α τ) :
    (dsubst σ M).substVar y t = dsubst (extend σ y t) M := by
  funext i
  simp only [Val.substVar, dsubst, extend, Term.subst_subst]

/-- **Letting the semantics substitute the received message is the same as extending the history**:
this is what makes the (send) case of `lem:corr_loc` compose. -/
theorem Proc.substVar_dinst (σ : ∀ τ : S.Srt, α τ → Val S α ι τ) {υ : S.Srt} {y : α υ}
    (t : Val S α ι υ) {P : Proc S α Unit} (hP : (⟨υ, y⟩ : Sigma α) ∉ P.boundVars) :
    (P.dinst σ).substVar y t = P.dinst (extend σ y t) := by
  induction P with
  | nil => rfl
  | par P Q ihP ihQ =>
    rw [boundVars, Set.mem_union, not_or] at hP
    simp only [dinst_par, Proc.substVar, ihP hP.1, ihQ hP.2]
  | repl P ih => simp only [dinst_repl, Proc.substVar, ih hP]
  | output u v P ih =>
    simp only [dinst_output, Proc.substVar, dsubst_substVar, ih hP]
  | ite u v P Q ihP ihQ =>
    rw [boundVars, Set.mem_union, not_or] at hP
    simp only [dinst_ite, Proc.substVar, dsubst_substVar, ihP hP.1, ihQ hP.2]
  | wait P ih => simp only [dinst_wait, Proc.substVar, ih hP]
  | input u x P ih =>
    rw [boundVars, Set.mem_insert_iff, not_or] at hP
    simp only [dinst_input, Proc.substVar, dsubst_substVar, ite_eq_right (Ne.symm hP.1),
      ih hP.2]
  | new x P ih =>
    rw [boundVars, Set.mem_insert_iff, not_or] at hP
    simp only [dinst_new, Proc.substVar, ite_eq_right (Ne.symm hP.1), ih hP.2]

end Extend

/-- Along the empty history, instantiating a simple process is just reading it diagonally. -/
theorem Proc.dinst_dsubstVars (P : Proc S α Unit) :
    P.dinst (dsubstVars S α ι) = P.map fun _ => () := by
  rw [Proc.map_eq_vmap, Proc.dinst]
  refine congrArg (fun F => P.vmap F) (funext fun τ => funext fun u => ?_)
  funext i
  exact Term.subst_id (u ())

/-! ## The history of the attacker's knowledge -/

section Hist

variable [DecidableEq (Sigma α)]

/-- The invariant the thesis' `σ` satisfies: it names closed messages, and leaves every other
variable alone. -/
structure Hist (σ : ∀ τ : S.Srt, α τ → Val S α ι τ) (Dv : Finset (Sigma α)) : Prop where
  /-- Outside its domain the history does nothing. -/
  id_outside : ∀ (τ : S.Srt) (x : α τ), (⟨τ, x⟩ : Sigma α) ∉ Dv → σ τ x = fun _ => .var x
  /-- The messages it names are closed. -/
  closed : ∀ (τ : S.Srt) (x : α τ), (⟨τ, x⟩ : Sigma α) ∈ Dv → (σ τ x).Closed

/-- The empty history. -/
theorem hist_dsubstVars : Hist (dsubstVars S α ι) (∅ : Finset (Sigma α)) where
  id_outside _ _ _ := rfl
  closed _ _ h := absurd h (by simp)

/-- A public term over the domain of the history is instantiated to a closed value. -/
theorem dsubst_closed {σ : ∀ τ : S.Srt, α τ → Val S α ι τ} {Dv : Finset (Sigma α)}
    (hσ : Hist σ Dv) {τ : S.Srt} {M : Term S α τ} (hM : ↑M.varFinset ⊆ (↑Dv : Set (Sigma α))) :
    (dsubst σ M).Closed := by
  intro i
  refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
  simp only [dsubst, Term.varFinset_subst, Finset.mem_biUnion] at hz
  obtain ⟨w, hw, hz⟩ := hz
  have := hσ.closed w.1 w.2 (by simpa using hM (by simpa using hw))
  rw [this i] at hz
  simp at hz

/-- Extending the history at a fresh variable keeps the invariant. -/
theorem Hist.extend {σ : ∀ τ : S.Srt, α τ → Val S α ι τ} {Dv : Finset (Sigma α)}
    (hσ : Hist σ Dv) {υ : S.Srt} {y : α υ} (hy : (⟨υ, y⟩ : Sigma α) ∉ Dv)
    {t : Val S α ι υ} (ht : t.Closed) :
    Hist (Specification.extend σ y t) (insert (⟨υ, y⟩ : Sigma α) Dv) where
  id_outside τ x hx := by
    have hxD : (⟨τ, x⟩ : Sigma α) ∉ Dv := fun hc => hx (Finset.mem_insert_of_mem hc)
    have hxy : (⟨τ, x⟩ : Sigma α) ≠ ⟨υ, y⟩ := fun hc => hx (hc ▸ Finset.mem_insert_self _ _)
    funext i
    simp only [Specification.extend, hσ.id_outside τ x hxD, Term.subst_var,
      Term.substVar_of_ne _ _ _ hxy]
  closed τ x hx := by
    rcases Finset.mem_insert.mp hx with hx' | hx'
    · obtain ⟨rfl, hxy⟩ := Sigma.ext_iff.mp hx'
      obtain rfl := eq_of_heq hxy
      intro i
      simp only [Specification.extend, hσ.id_outside τ x hy, Term.subst_var,
        Term.substVar_self]
      exact ht i
    · intro i
      have := hσ.closed τ x hx'
      simp only [Specification.extend]
      rw [Term.subst_eq_self_of_closed (this i)]
      exact this i

theorem Hist.extend_self {σ : ∀ τ : S.Srt, α τ → Val S α ι τ} {Dv : Finset (Sigma α)}
    (hσ : Hist σ Dv) {υ : S.Srt} {y : α υ} (hy : (⟨υ, y⟩ : Sigma α) ∉ Dv)
    (t : Val S α ι υ) : Specification.extend σ y t υ y = t := by
  funext i
  simp only [Specification.extend, hσ.id_outside υ y hy, Term.subst_var, Term.substVar_self]

theorem Hist.extend_of_mem {σ : ∀ τ : S.Srt, α τ → Val S α ι τ} {Dv : Finset (Sigma α)}
    (hσ : Hist σ Dv) {υ : S.Srt} {y : α υ} {t : Val S α ι υ} {τ : S.Srt} {x : α τ}
    (hx : (⟨τ, x⟩ : Sigma α) ∈ Dv) : Specification.extend σ y t τ x = σ τ x := by
  funext i
  simpa only [Specification.extend] using Term.subst_eq_self_of_closed (hσ.closed τ x hx i) _

end Hist

/-! ## The expressions of a process -/

namespace Proc

/-- `expr(P)`: the values `P` mentions (§3.3.2). -/
def exprs : Proc S α ι → Set (Know S α ι)
  | .nil => ∅
  | .par P Q => P.exprs ∪ Q.exprs
  | .repl P => P.exprs
  | .input u _ P => insert ⟨_, u⟩ P.exprs
  | .output u v P => insert ⟨_, u⟩ (insert ⟨_, v⟩ P.exprs)
  | .ite u v P Q => insert ⟨_, u⟩ (insert ⟨_, v⟩ (P.exprs ∪ Q.exprs))
  | .new _ P => P.exprs
  | .wait P => P.exprs

variable [Kinds S]

/-- `expr(P) ⊆ ℱpub[𝒳¹ ∪ 𝒮]`: every value of `P` is one the attacker can build from what it
knows and from its own variables. -/
def ExprsIn (D : Set (Know S α ι)) (P : Proc S α ι) : Prop :=
  ∀ k ∈ P.exprs, Deducible (diagVars S α ι ∪ D) k.2

theorem ExprsIn.mono {D D' : Set (Know S α ι)} (hsub : D ⊆ D') {P : Proc S α ι}
    (h : P.ExprsIn D) : P.ExprsIn D' :=
  fun k hk => (h k hk).mono (Set.union_subset_union_right _ hsub)

end Proc

/-- `expr(𝒫e, 𝒫a)` for a whole configuration. -/
def PreConfig.exprs (K : PreConfig S α ι) : Set (Know S α ι) :=
  {k | ∃ P, (P ∈ K.running ∨ P ∈ K.waiting) ∧ k ∈ P.exprs}

/-- Every process of the configuration is one the attacker could have written. -/
def PreConfig.ExprsIn [Kinds S] (D : Set (Know S α ι)) (K : PreConfig S α ι) : Prop :=
  (∀ P ∈ K.running, P.ExprsIn D) ∧ ∀ P ∈ K.waiting, P.ExprsIn D

/-! ## Extended configurations -/

/-- An *extended double configuration* `ℐ = 𝒦; 𝒮` (§3.3.1). -/
structure ExtConfig (S : Signature) (α : S.Srt → Type) (ι : Type) where
  /-- The underlying double configuration. -/
  config : PreConfig S α ι
  /-- The messages the attacker knows. -/
  knows : Set (Know S α ι)

/-- `ℐ(𝒦) = 𝒦; ∅`: a configuration seen as an extended one, the attacker knowing nothing. -/
abbrev ExtConfig.of (K : PreConfig S α ι) : ExtConfig S α ι := ⟨K, ∅⟩

section Open

variable [Kinds S] {E : Rules S α}

section Transitions

variable [DecidableEq (Sigma α)] [DecidableEq S.Op]

/-! ## `tab:ex_primitives2`: the open transitions -/

/-- The open semantics `→o` of `tab:ex_primitives2`: the ordinary transitions, plus the attacker
sending a message it can build on a channel it knows, and receiving one on a channel it knows. -/
inductive OpenTransition (E : Rules S α) : ExtConfig S α ι → ExtConfig S α ι → Prop
  | /-- (→): an ordinary transition. -/
    step {K K' : PreConfig S α ι} {D : Set (Know S α ι)} (h : Transition E K K') :
      OpenTransition E ⟨K, D⟩ ⟨K', D⟩
  | /-- (recv): the attacker sends `t` on the channel `u`, both deducible. -/
    recv {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {D : Set (Know S α ι)}
      {τ υ : S.Srt} {u v : Val S α ι τ} {x : α υ} {t : Val S α ι υ} {P : Proc S α ι}
      (ht : Deducible D t) (hv : Deducible D v) (huv : Val.Eqv E u v) :
      OpenTransition E ⟨⟨N, .input u x P ::ₘ Pe, Pa⟩, D⟩
        ⟨⟨N, P.substVar x t ::ₘ Pe, Pa⟩, D⟩
  | /-- (send): the attacker receives `t` on the channel `u`, and learns it. -/
    send {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {D : Set (Know S α ι)}
      {τ υ : S.Srt} {u v : Val S α ι τ} {t : Val S α ι υ} {Q : Proc S α ι}
      (hv : Deducible D v) (huv : Val.Eqv E u v) :
      OpenTransition E ⟨⟨N, .output u t Q ::ₘ Pe, Pa⟩, D⟩
        ⟨⟨N, Q ::ₘ Pe, Pa⟩, insert ⟨υ, t⟩ D⟩

/-- `→o*`. -/
abbrev OpenTransitions (E : Rules S α) : ExtConfig S α ι → ExtConfig S α ι → Prop :=
  Relation.ReflTransGen (OpenTransition E)

end Transitions

/-! ## `tab:sem2`: the divergent extended configurations -/

/-- The divergences `↑o` of `tab:sem2`: those of `tab:ex_primitives1`, those due to a communication
with the attacker, and those the attacker can produce off-line from what it knows. -/
inductive OpenDiverges (E : Rules S α) : ExtConfig S α ι → Prop
  | /-- (div-comm) and (div-test): the configuration diverges on its own. -/
    inner {K : PreConfig S α ι} {D : Set (Know S α ι)} (h : Diverges E K) :
      OpenDiverges E ⟨K, D⟩
  | /-- (div-recv): a reception whose channel the attacker's channel disagrees with. -/
    recv {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {D : Set (Know S α ι)}
      {τ υ : S.Srt} {u v : Val S α ι τ} {x : α υ} {P : Proc S α ι}
      (hv : Deducible D v) (hdiv : Val.Div E u v) :
      OpenDiverges E ⟨⟨N, .input u x P ::ₘ Pe, Pa⟩, D⟩
  | /-- (div-send): the same for an emission. -/
    send {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {D : Set (Know S α ι)}
      {τ υ : S.Srt} {u v : Val S α ι τ} {t : Val S α ι υ} {P : Proc S α ι}
      (hv : Deducible D v) (hdiv : Val.Div E u v) :
      OpenDiverges E ⟨⟨N, .output u t P ::ₘ Pe, Pa⟩, D⟩
  | /-- (div-static): two deducible values on which the components disagree. This is the
    failure of static equivalence of the two projections of what the attacker knows. -/
    static {K : PreConfig S α ι} {D : Set (Know S α ι)} {τ : S.Srt} {u v : Val S α ι τ}
      (hu : Deducible D u) (hv : Deducible D v) (hdiv : Val.Div E u v) :
      OpenDiverges E ⟨K, D⟩

section Transitions

variable [DecidableEq (Sigma α)] [DecidableEq S.Op]

/-- `⇑o = →o* ↑o`. -/
def OpenDivergesStar (E : Rules S α) (I : ExtConfig S α ι) : Prop :=
  ∃ I', OpenTransitions E I I' ∧ OpenDiverges E I'

theorem OpenDivergesStar.of_transitions {I I' : ExtConfig S α ι}
    (h : OpenTransitions E I I') (hdiv : OpenDivergesStar E I') : OpenDivergesStar E I := by
  obtain ⟨I'', hsteps, hd⟩ := hdiv
  exact ⟨I'', h.trans hsteps, hd⟩

end Transitions

/-- Knowing more can only help the attacker: the open semantics is monotone in `𝒮`. -/
theorem OpenDiverges.mono {K : PreConfig S α ι} {D D' : Set (Know S α ι)} (hsub : D ⊆ D')
    (h : OpenDiverges E ⟨K, D⟩) : OpenDiverges E ⟨K, D'⟩ := by
  cases h with
  | inner hd => exact .inner hd
  | recv hv hdiv => exact .recv (hv.mono hsub) hdiv
  | send hv hdiv => exact .send (hv.mono hsub) hdiv
  | static hu hv hdiv => exact .static (hu.mono hsub) (hv.mono hsub) hdiv

/-- With one component nothing diverges off-line either, so the open semantics of a *simple*
configuration never diverges. -/
theorem not_openDiverges [Subsingleton ι] (I : ExtConfig S α ι) : ¬ OpenDiverges E I := by
  intro h
  cases h with
  | inner hd => exact not_diverges _ hd
  | recv _ hdiv => exact Val.not_div _ _ hdiv
  | send _ hdiv => exact Val.not_div _ _ hdiv
  | static _ _ hdiv => exact Val.not_div _ _ hdiv

end Open

end Specification
