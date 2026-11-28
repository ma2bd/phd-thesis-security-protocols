import Procedure.ContextStep
import Procedure.Fail
import Procedure.PreTerm

/-!
# The pre-resolution phase of a standard derivation

§4.1.3's termination (`Procedure/PreTerm.lean`) says the pre-resolution rules cannot run forever;
§4.4's three lemmas (`comp_coalesce`, `comp_imitate`, `comp_project`) say each of them keeps a
solution and does not raise the measure; and `lem:preres_sat` (`xPreResolved_iff`) says a system no
rule applies to is pre-resolved. Put together: **a satisfied system reaches a pre-resolved one by a
run of the pre-resolution rules, keeping a solution and without raising the measure** — which is the
second half of every phase of a standard derivation, and what `lem:comp_prio` adds to the main rule
it opens with.

The per-step input is left as a hypothesis, as `exists_resolved_of_phase` leaves the phase: an
invariant `Inv` the step must carry, which is where the three lemmas' remaining conditions (the
system's well-formedness, the records' finiteness, the levels) will go once they are known to be
preserved. What this file contributes is the induction, on §4.1.3's measure rather than on `>_c` —
the pre-resolution rules do not lower `>_c`, which is exactly why the thesis measures them
separately.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section Spec

variable [Kinds S] [DecidableEq (Sigma α)]

/-! ## What a pre-resolution step reports

The search's completeness asks each step of a run to be one the enumerator makes, and the three
rules that can fire here need different things of the caller to say so. `Project` unifies, so the
record list it keeps is slack the rule leaves open and an enumerator fixes, and the caller has to
supply the unifier and say what it asks of it (`QP`); `Coalesce` and `Imitate` invent no list, so
their clauses ask for nothing but the step's own data. One bundle carries all four, and the dispatch
below passes it down unread.
-/

/-- **What a pre-resolution step reports, and what reporting it buys.** -/
structure PreCovSpec (Γ : XSystem S α ι) (lvv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (QP : ∀ {τ : S.Srt}, Val S α ι τ → Val S α ι τ → Subst S α α → List (Sigma α) → Prop)
    (Cov : XSystem S α ι → XSystem S α ι → Prop) : Prop where
  /-- The unifier `Project` records, with what the caller asks of it. -/
  unifier : ∀ {τ : S.Srt} {t t₀ : Val S α ι τ}, Val.isubst lvv t = Val.isubst lvv t₀ →
    ∃ (μ : Subst S α α) (xs : List (Sigma α)), QP t t₀ μ xs ∧
      Val.isubst (diag μ) t = Val.isubst (diag μ) t₀ ∧
      (∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2) ∧
      (∀ p ∈ xs, p ∈ Val.vars t ∪ Val.vars t₀) ∧ xs.Nodup ∧
      (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs) ∧
      (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ Val.vars t ∪ Val.vars t₀) ∧
      compFo μ lvv = lvv ∧ ∀ i : ι, Mgu μ [(⟨τ, t i, t₀ i⟩ : Rule S α)]
  /-- `Project`'s step is covered. -/
  project : ∀ {τ : S.Srt} {X : α τ} {Γ₁ Γ₂ : XSystem S α ι} {t₀ t : Val S α ι τ}
    {M : Term S α τ} {μ : Subst S α α} {xs : List (Sigma α)},
    Γ = Γ₁ ++ XItem.ded X t₀ :: Γ₂ →
    (∃ (f : S.Op) (hf : S.resSort f = τ) (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)),
      t₀ = fun j => Term.app f hf fun i => ts i j) →
    QP t t₀ μ xs → XRule Γ M t → XRecipeOpen Γ₁ M →
    (⟨τ, X⟩ : Sigma α) ∉ M.varFinset → Val.vars t ⊆ xCovered Γ₁ →
    (∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2) →
    (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs) →
    (∀ p ∈ xs, p ∉ xIntro Γ) →
    (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xSolved Γ) →
    FoOk μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) →
    Cov Γ (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
      ++ xRecordsFo xs μ)
  /-- `Imitate`'s is. -/
  imitate : ∀ {τ : S.Srt} {X : α τ} {Γ₁ Γ₂ : XSystem S α ι} {f : S.Op} {hf : S.resSort f = τ}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)},
    Γ = Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂ → Kinds.Pub f →
    (∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉ xVars Γ) →
    (∀ i j, (⟨S.argSort f i, Xs i⟩ : Sigma α) = ⟨S.argSort f j, Xs j⟩ → i = j) →
    Cov Γ (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
      (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂))
  /-- And `Coalesce`'s. -/
  coalesce : ∀ {τ : S.Srt} {X₁ X₂ : α τ} {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {t : Val S α ι τ},
    Γ = Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) →
    (⟨τ, X₁⟩ : Sigma α) ≠ ⟨τ, X₂⟩ →
    Cov Γ (xSubstSo (oneSubst X₂ (Term.var X₁))
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)))

/-- **The trivial reading of the bundle**: the unifier is the abstract one `exists_mgu` builds and
nothing is reported. This is what the chapter's own callers pass, so that §4.4's statements stay as
they were. -/
theorem preCovSpec_trivial [Nonempty ι] [Subsingleton ι] (Γ : XSystem S α ι)
    (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    PreCovSpec Γ lv (fun _ _ _ _ => True) (fun _ _ => True) where
  unifier heq := by
    obtain ⟨μ, xs, h⟩ := exists_unifier_of_isubst_eq heq
    exact ⟨μ, xs, trivial, h⟩
  project _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  imitate _ _ _ _ := trivial
  coalesce _ _ := trivial

/-- **Position-scoped coverage for a single application constraint**: the three clauses
`exists_pre_step_of_app` actually consumes, read at one fixed split `Γ₁ ++ ded X (f ts) :: Γ₂`.
`PreCovSpec.atApp` projects the global bundle onto any split, while the pending-set sweep
(`Procedure/PreSweep.lean`) supplies it at the leftmost pending constraint only. -/
structure PreCovAt (Γ₁ Γ₂ : XSystem S α ι) {τ : S.Srt} (X : α τ) {f : S.Op}
    (hf : S.resSort f = τ) (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i))
    (lvv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop)
    (Cov : XSystem S α ι → XSystem S α ι → Prop) : Prop where
  /-- The unifier `Project` records, with what the caller asks of it. -/
  unifier : ∀ {υ : S.Srt} {t t₀ : Val S α ι υ}, Val.isubst lvv t = Val.isubst lvv t₀ →
    ∃ (μ : Subst S α α) (xs : List (Sigma α)), QP t t₀ μ xs ∧
      Val.isubst (diag μ) t = Val.isubst (diag μ) t₀ ∧
      (∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2) ∧
      (∀ p ∈ xs, p ∈ Val.vars t ∪ Val.vars t₀) ∧ xs.Nodup ∧
      (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs) ∧
      (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ Val.vars t ∪ Val.vars t₀) ∧
      compFo μ lvv = lvv ∧ ∀ i : ι, Mgu μ [(⟨υ, t i, t₀ i⟩ : Rule S α)]
  /-- `Project`'s step at this split is covered. -/
  project : ∀ {t : Val S α ι τ} {M : Term S α τ} {μ : Subst S α α} {xs : List (Sigma α)},
    QP t (fun j => Term.app f hf fun i => ts i j) μ xs →
    XRule (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) M t →
    XRecipeOpen Γ₁ M → (⟨τ, X⟩ : Sigma α) ∉ M.varFinset → Val.vars t ⊆ xCovered Γ₁ →
    (∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2) →
    (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs) →
    (∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)) →
    (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∉ xSolved (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)) →
    FoOk μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) →
    Cov (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
      (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++ xRecordsFo xs μ)
  /-- `Imitate`'s step at this split is covered. -/
  imitate : ∀ {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}, Kinds.Pub f →
    (∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉
      xVars (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)) →
    (∀ i j, (⟨S.argSort f i, Xs i⟩ : Sigma α) = ⟨S.argSort f j, Xs j⟩ → i = j) →
    Cov (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
      (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂))

/-- Projecting the global coverage bundle onto one split. -/
theorem PreCovSpec.atApp {Γ Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    {lvv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    {QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop}
    {Cov : XSystem S α ι → XSystem S α ι → Prop}
    (hspec : PreCovSpec Γ lvv QP Cov)
    (hdec : Γ = Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) :
    PreCovAt Γ₁ Γ₂ X hf ts lvv QP Cov where
  unifier := hspec.unifier
  project hQ hrule hleg hXM hcovt hsupp himgdom hintro himgsol hμ :=
    hdec ▸ hspec.project hdec ⟨f, hf, ts, rfl⟩ hQ (hdec ▸ hrule) hleg hXM hcovt hsupp himgdom
      (hdec ▸ hintro) (hdec ▸ himgsol) hμ
  imitate hpub hXs hXsnd :=
    hdec ▸ hspec.imitate hdec hpub (hdec ▸ hXs) hXsnd

end Spec

section Pieces

/-- **An equation of a system a unifier has gone through is one of its equations**, with the same
bound variables: what `Project` appends records no equation. -/
theorem exists_eqn_of_mem_project {Δ : XSystem S α ι} {μ : Subst S α α} {xs : List (Sigma α)}
    {Zs : List (Sigma α)} {τ : S.Srt} {A B : Term S α τ}
    (h : (XItem.eqn Zs A B : XItem S α ι) ∈ xSubstFo μ Δ ++ xRecordsFo xs μ) :
    ∃ (A₁ B₁ : Term S α τ), (XItem.eqn Zs A₁ B₁ : XItem S α ι) ∈ Δ := by
  rcases List.mem_append.mp h with hmem | hmem
  · obtain ⟨jt, hjt, hje⟩ := List.mem_map.mp hmem
    cases jt with
    | eqn Zs₁ A₁ B₁ =>
      rw [XItem.substFo, XItem.eqn.injEq] at hje
      obtain ⟨hτ, hZs, -, -⟩ := hje
      subst hτ
      subst hZs
      exact ⟨A₁, B₁, hjt⟩
    | _ => exact absurd hje (by simp [XItem.substFo])
  · obtain ⟨q, -, hq⟩ := List.mem_map.mp hmem
    exact absurd hq (by simp)

/-- **The constraint `lem:preres_sat` names is a constraint of the system.** -/
theorem mem_ded_of_dec {Γ Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hdec : Γ = Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) :
    XItem.ded X (fun j => Term.app f hf fun i => ts i j) ∈ Γ := by
  rw [hdec]
  exact List.mem_append_right _ (List.mem_cons_self ..)

/-- **And the value it asks for is one the system leaves not pre-resolved**, an application being
no variable. This is the one thing the dispatch needs of the shape in order to read off the
restricted derivation that decides which rule fires. -/
theorem nps_of_dec (i₀ : ι) {Γ Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hdec : Γ = Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) :
    (⟨τ, fun j => Term.app f hf fun i => ts i j⟩ : XVal S α ι) ∈ xNps Γ :=
  Or.inl ⟨X, mem_ded_of_dec hdec, fun x hc => by simpa using congrFun hc i₀⟩

variable [DecidableEq (Sigma α)]

/-- **The assignment `Imitate` extends still avoids an equation's bound variables**: it moves only
at the fresh variables, and what it puts there are the arguments of a recipe it already read, whose
variables the old assignment kept away from the binders. -/
theorem soAvoids_imitate {τ : S.Srt} {X : α τ} {f : S.Op} {hf : S.resSort f = τ}
    {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)} {rc rc₁ : Subst S α α}
    {Zs : List (Sigma α)}
    (hmove : ∀ p : Sigma α, (∀ i, p ≠ (⟨S.argSort f i, Xs i⟩ : Sigma α)) →
      rc₁ p.1 p.2 = rc p.1 p.2)
    (hX : rc₁ τ X = Term.app f hf fun i => rc₁ (S.argSort f i) (Xs i))
    (hrcX : rc₁ τ X = rc τ X) (hXZ : (⟨τ, X⟩ : Sigma α) ∉ Zs)
    (hfresh : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉ Zs) (h : SoAvoids rc Zs) :
    SoAvoids rc₁ Zs := by
  -- the arguments' recipes are read inside the one the resolved variable had
  have hargs : ∀ (i : Fin (S.arity f)) (q : Sigma α),
      q ∈ (rc₁ (S.argSort f i) (Xs i)).varFinset → q ∈ (rc τ X).varFinset := by
    intro i q hq
    rw [← hrcX, hX, Term.varFinset_app, Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i, hq⟩
  refine ⟨fun p hp => ?_, fun υ y hy q hq => ?_⟩
  · rw [hmove p fun i hc => hfresh i (hc ▸ hp)]
    exact h.1 p hp
  · by_cases hyX : ∃ i, (⟨υ, y⟩ : Sigma α) = (⟨S.argSort f i, Xs i⟩ : Sigma α)
    · obtain ⟨i, hi⟩ := hyX
      obtain ⟨rfl, hv⟩ := Sigma.mk.injEq .. ▸ hi
      obtain rfl : y = Xs i := by simpa using hv
      exact h.2 τ X hXZ q (hargs i q hq)
    · rw [hmove ⟨υ, y⟩ fun i hc => hyX ⟨i, hc⟩] at hq
      exact h.2 υ y hy q hq

end Pieces

section WellFormed

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **And a constraint the step leaves is one the old system had, not the one it resolved.** -/
theorem mem_xDed_project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {t₀ : Val S α ι τ}
    {M : Term S α τ} {μ : Subst S α α} {xs : List (Sigma α)}
    (hwf : XSysWF (Γ₁ ++ XItem.ded X t₀ :: Γ₂)) {p : Sigma α}
    (hp : p ∈ xDed (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
      ++ xRecordsFo xs μ)) :
    p ∈ xDed (Γ₁ ++ XItem.ded X t₀ :: Γ₂) ∧ p ≠ (⟨τ, X⟩ : Sigma α) := by
  rw [xDed_append, xDed_substFo, xDed_substSo,
    xDed_eq_of_dedVar_none (it := XItem.solSo X M) rfl Γ₁ Γ₂] at hp
  have hrec : p ∉ xDed (xRecordsFo (ι := ι) xs μ) := by
    intro hc
    obtain ⟨jt, hjt, hdv⟩ := List.mem_map.mp hc
    exact (dedVar_ne_of_mem_records p jt hjt).2 hdv
  have hp' : p ∈ xDed (Γ₁ ++ Γ₂) := hp.elim id fun hc => absurd hc hrec
  obtain ⟨h1, h2⟩ := not_mem_xDed_of_dedVar (it := XItem.ded X t₀) hwf rfl
  rw [xDed_append] at hp'
  refine ⟨?_, ?_⟩
  · rw [xDed_append]
    exact hp'.elim Or.inl fun hc => Or.inr (List.mem_cons_of_mem _ hc)
  · rintro rfl
    exact hp'.elim h1 h2

/-- **A constraint `Imitate` leaves is an old one or one of the step's own.** -/
theorem mem_xDed_imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hwf : XSysWF (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    {p : Sigma α} (hp : p ∈ xDed (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
      (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂))) :
    (p ∈ xDed (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) ∧
        p ≠ (⟨τ, X⟩ : Sigma α)) ∨
      ∃ i, p = (⟨S.argSort f i, Xs i⟩ : Sigma α) := by
  rw [xDed_substSo] at hp
  obtain ⟨jt, hjt, hdv⟩ := List.mem_map.mp hp
  have hXnot : p = (⟨τ, X⟩ : Sigma α) →
      jt ∈ Γ₁ ++ Γ₂ → False := by
    intro hpX hmem
    obtain ⟨h1, h2⟩ := not_mem_xDed_of_dedVar
      (it := XItem.ded X (fun j => Term.app f hf fun i => ts i j)) hwf rfl
    rcases List.mem_append.mp hmem with h | h
    · exact h1 (List.mem_map.mpr ⟨jt, h, hpX ▸ hdv⟩)
    · exact h2 (List.mem_map.mpr ⟨jt, h, hpX ▸ hdv⟩)
  rcases List.mem_append.mp hjt with hj | hj
  · rcases List.mem_append.mp hj with hj | hj
    · exact Or.inl ⟨List.mem_map.mpr ⟨jt, List.mem_append_left _ hj, hdv⟩,
        fun hc => hXnot hc (List.mem_append_left _ hj)⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
      rw [XItem.dedVar, Option.some.injEq] at hdv
      exact Or.inr ⟨i, hdv.symm⟩
  · rcases List.mem_cons.mp hj with rfl | hj
    · exact absurd hdv (by simp [XItem.dedVar])
    · exact Or.inl ⟨List.mem_map.mpr ⟨jt, List.mem_append_right _ (List.mem_cons_of_mem _ hj), hdv⟩,
        fun hc => hXnot hc (List.mem_append_right _ hj)⟩

/-- **A constraint's variable is not an equation's bound variable**: a well-formed system
introduces each variable once. -/
theorem not_mem_binders_of_bound {Γ₁ Γ₂ : XSystem S α ι} {it : XItem S α ι} {p : Sigma α}
    (hwf : XSysWF (Γ₁ ++ it :: Γ₂)) (hb : XItem.bound it = some p) {Zs : List (Sigma α)}
    {υ : S.Srt} {A B : Term S α υ} (hit : (XItem.eqn Zs A B : XItem S α ι) ∈ Γ₁ ++ it :: Γ₂) :
    p ∉ Zs := by
  obtain ⟨h1, h2⟩ := not_mem_xIntro_of_intro hwf (XItem.mem_intro_of_bound hb)
  intro hpZ
  rcases List.mem_append.mp hit with h | h
  · exact h1 (mem_xIntro_of_mem h hpZ)
  · rcases List.mem_cons.mp h with heq | h
    · rw [← heq] at hb
      exact absurd hb (by simp [XItem.bound])
    · exact h2 (mem_xIntro_of_mem h hpZ)

end WellFormed

section Restrict

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The third conclusion of `cor:appl_relate` to `cor:appl_narrowing`, its first half**: a
constraint is derivable from the rules whose recipes need at most `ar(X)` parameters. With the
corollary's *second* conclusion — which bounds `ar(X)` by `k'` for every variable the run leaves
unresolved — this is the thesis' `Xλ' ⊢_{(Φ₁σ')λ'} tλ'` but for the exclusion of the rule the step
published. It is the whole of the third conclusion for `cor:appl_relate` and `cor:appl_narrowing`,
whose steps publish no recipe; `Context-1`'s needs the exclusion too, which is
`exists_xDed_restricted_ne`. -/
theorem exists_xDed_restricted {Λ : XSystem S α ι} {k : ℕ} (hstrat : XTotStratSys Λ)
    (hrc : RcOk rc Λ) (hsat : XSatBy E R false rc lv Λ)
    (hlevels : ∀ p ∈ xDed Λ, maxpar Λ (rc p.1 p.2) ≤ dedLevel Λ p)
    {υ : S.Srt} {Y : α υ} {u : Val S α ι υ} (hit : XItem.ded Y u ∈ Λ)
    (hbound : dedLevel Λ (⟨υ, Y⟩ : Sigma α) ≤ k) :
    ∃ (N : Term S α υ) (w : Val S α ι υ), N.subst rc = rc υ Y ∧
      Val.isubst lv w = Val.isubst lv u ∧
      XDed (xFactsBelow Λ k) N w := by
  obtain ⟨N, w, hN, hw, hded⟩ := exists_syn_strat_of_sat hstrat hrc hsat hit
  have hmono : {q : XFact S α ι | q ∈ xFactsStrat Λ ∧ maxpar Λ q.2.1 ≤ k} ⊆ xFactsBelow Λ k :=
    fun r hr => ⟨hr.1, hr.2, by simp⟩
  refine ⟨N, w, hN, hw, XDed.mono hmono (xDed_restrict_maxpar k hded ?_)⟩
  -- the recipe as written needs no more parameters than its instance, which the arity bounds
  refine le_trans (maxpar_le_maxpar_subst hrc N) ?_
  rw [hN]
  exact le_trans (hlevels ⟨υ, Y⟩ (List.mem_map.mpr ⟨_, hit, rfl⟩)) hbound

/-- **The third conclusion of `cor:appl_relate` to `cor:appl_narrowing`**, in full: in the middle of
a pre-resolution phase a constraint on a value that is not pre-resolved is derivable from the rules
whose recipes need at most `k` parameters **and are not the one the step published**. The second
half is the thesis' own argument: the rules the derivation reads are nodes of the constraint's own
recipe, and `lem:ordering`(5) (`not_mem_subterms_subst_of_xPrec`) says the published recipe is not
one of those, `X ⪯ M'σ'` holding and `M'` not being `X`.

What this is *for* is that it asks of `prop:total_strat_regles` only the **excused** form
(`XTotStratBut Λ (some ⟨τ₀, M₀⟩)`): the derivation is read first over the system's rules as written,
where nothing is asked of them, then restricted, and only then are the rules it keeps shown to be
totally stratified — which they are, the excused one being exactly the one the restriction has
dropped. That is what makes the dispatch available in the middle of a phase opened by
`Context-1`. -/
theorem exists_xDed_restricted_ne {Λ : XSystem S α ι} {k : ℕ} {τ₀ : S.Srt} {M₀ : Term S α τ₀}
    (hbut : XTotStratBut Λ (some ⟨τ₀, M₀⟩))
    (hrc : RcOk rc Λ) (hsat : XSatBy E R false rc lv Λ)
    (hlevels : ∀ p ∈ xDed Λ, maxpar Λ (rc p.1 p.2) ≤ dedLevel Λ p)
    {υ : S.Srt} {Y : α υ} {u : Val S α ι υ} (hit : XItem.ded Y u ∈ Λ)
    (hbound : dedLevel Λ (⟨υ, Y⟩ : Sigma α) ≤ k)
    (hprec : XPrec Λ (Term.var Y : Term S α υ) M₀)
    (hne : ∀ y : α τ₀, M₀ = Term.var y → (⟨τ₀, y⟩ : Sigma α) ≠ ⟨υ, Y⟩)
    (hpar₀ : ∀ y : α τ₀, M₀ = Term.var y → (⟨τ₀, y⟩ : Sigma α) ∈ xPars Λ) :
    ∃ (N : Term S α υ) (w : Val S α ι υ), N.subst rc = rc υ Y ∧
      Val.isubst lv w = Val.isubst lv u ∧
      XDed (xFactsAway Λ k (some (⟨τ₀, M₀⟩ : (ν : S.Srt) × Term S α ν))) N w := by
  have hYd : (⟨υ, Y⟩ : Sigma α) ∈ xDed Λ := List.mem_map.mpr ⟨_, hit, rfl⟩
  -- the derivation as written, over the system's own rules
  obtain ⟨N, w, hN, hw, hded⟩ := exists_syn_of_xDed hrc (xDed_of_xSatBy hsat hit)
  -- the published recipe is no node of the constraint's own, by `lem:ordering`(5)
  have hout : (⟨τ₀, M₀.subst rc⟩ : (ν : S.Srt) × Term S α ν) ∉ (rc υ Y).subterms := by
    refine not_mem_subterms_subst_of_xPrec hprec (fun y hy hc => hne y hy ?_) hpar₀ hrc
      (fun p hp _ => ?_) (⟨υ, Y⟩ : Sigma α) (by simp)
    · rw [Term.varFinset_var, Finset.mem_singleton] at hc
      exact hc
    · rw [Term.varFinset_var, Finset.mem_singleton] at hp
      subst hp
      exact hlevels _ hYd
  -- restrict it by the parameters the recipe allows, then to its own nodes
  have hle : maxpar Λ N ≤ k := by
    refine le_trans (maxpar_le_maxpar_subst hrc N) ?_
    rw [hN]
    exact le_trans (hlevels _ hYd) hbound
  have h2 := xDed_restrict_sub (Q := N) (xDed_restrict_maxpar k hded hle)
    (Term.self_mem_subterms _)
  refine ⟨N, w, hN, hw, h2.mono ?_⟩
  rintro q ⟨⟨hqsyn, hqmax⟩, hqsub⟩
  -- a node of the recipe is not the published one
  have hqne : (⟨q.1, q.2.1⟩ : (ν : S.Srt) × Term S α ν) ≠ ⟨τ₀, M₀⟩ := by
    intro hc
    refine hout ?_
    rw [← hN]
    have h3 := Term.mem_subterms_subst rc hqsub
    rw [hc] at h3
    exact h3
  -- and the rule it comes from is one the excused form stratifies
  obtain ⟨it, hit', hfact⟩ := List.mem_map.mp hqsyn
  refine ⟨⟨it, hit', hbut it hit' ?_, hfact⟩, hqmax, fun hc => hqne (by simpa using hc)⟩
  intro hc
  cases it with
  | know M t =>
    rw [XItem.knowRecipe, Option.some.injEq] at hc
    refine hqne ?_
    rw [XItem.fact, Option.some.injEq] at hfact
    rw [← hfact, Term.subst_id]
    exact hc
  | _ => exact absurd hc (by simp [XItem.knowRecipe])

/-- **And so the dispatch has its restricted derivations.** With the corollaries' *second*
conclusion in hand — every variable the run leaves unresolved is `⪯ M₀`, which is what
`xPrec_xVnps_step` composes along the run and `XAwayOk` is the phase's record of — this is the
hypothesis `exists_pre_step_of_not_preResolved` asks for, over the thesis' `Φ₁`: the rules of arity
at most `k` other than the one the step published. The arity bound is the phase's own
(`XPreData.arity`), not read off `M₀`: the corollary's two readings of `X ⪯ M₀` bound the
constraint's arity by `maxpar M₀` in one case and `maxar M₀` in the other, and both of those are
what the phase's bound `k` already stands for — which matters because a record can only *raise*
`maxpar M₀`, so a bound read off `M₀` would not survive a step. -/
theorem exists_dedF_of_xVnps {Λ : XSystem S α ι} {k : ℕ} {τ₀ : S.Srt} {M₀ : Term S α τ₀}
    (hwf : XSysWF Λ) (hbut : XTotStratBut Λ (some ⟨τ₀, M₀⟩)) (hrc : RcOk rc Λ)
    (hsat : XSatBy E R false rc lv Λ)
    (hlevels : ∀ p ∈ xDed Λ, maxpar Λ (rc p.1 p.2) ≤ dedLevel Λ p)
    (haway : XAwayOk Λ (some (⟨τ₀, M₀⟩ : (ν : S.Srt) × Term S α ν)))
    (harity : ∀ p ∈ xVnps Λ, dedLevel Λ p ≤ k) :
    ∀ (υ : S.Srt) (Y : α υ) (u : Val S α ι υ), XItem.ded Y u ∈ Λ →
      (⟨υ, u⟩ : XVal S α ι) ∈ xNps Λ →
      ∃ (N : Term S α υ) (w : Val S α ι υ), N.subst rc = rc υ Y ∧
        Val.isubst lv w = Val.isubst lv u ∧
        XDed (xFactsAway Λ k (some (⟨τ₀, M₀⟩ : (ν : S.Srt) × Term S α ν))) N w := by
  obtain ⟨hprec, hpar₀⟩ := haway _ rfl
  intro υ Y u hit hnps
  have hYd : (⟨υ, Y⟩ : Sigma α) ∈ xDed Λ := List.mem_map.mpr ⟨_, hit, rfl⟩
  -- the constraint's variable is one the run leaves unresolved, so it is `⪯ M₀`
  have hYv : (⟨υ, Y⟩ : Sigma α) ∈ xVnps Λ := mem_xVnps.mpr ⟨u, hit, Or.inl hnps⟩
  have hcase := hprec _ hYv
  have hbound : dedLevel Λ (⟨υ, Y⟩ : Sigma α) ≤ k := harity _ hYv
  -- and `⪯` itself, the constraint's variable being no parameter
  have hpar : parLevel Λ (⟨υ, Y⟩ : Sigma α) = 0 := by
    by_contra hc
    exact hwf.not_mem_xDed ((parLevel_pos_iff Λ _).mp (by omega)) hYd
  have hprec' : XPrec Λ (Term.var Y : Term S α υ) M₀ := by
    refine ⟨?_, fun p hp => ?_⟩
    · rw [maxpar_var, hpar]
      exact Nat.zero_le _
    · rw [Term.varFinset_var, Finset.mem_singleton] at hp
      subst hp
      exact hcase
  refine exists_xDed_restricted_ne hbut hrc hsat hlevels hit hbound hprec' ?_ hpar₀
  exact fun y hy hc => hwf.not_mem_xDed (hpar₀ y hy) (hc ▸ hYd)

end Restrict

section DiscardData

variable [Kinds S] [DecidableEq (Sigma α)] [Nonempty ι]

/-- **The data `Discard` needs, from a rule whose value is a variable.** This is `lem:comp_prio`'s
property (a) read as a step: if an environment rule asks for a bare variable, the stratification
invariant (`prop:inv_strat`) hands over a constraint `X ▷? x` with `X ⪯ M`, which is exactly what
`Discard` reads — so no *saturated* system has such a rule.

Where the two readings of the invariant meet is pre-resolvedness: well-formedness puts a constraint
covering `x` in the prefix, and `prop:inv_strat` puts one with `X ⪯ M` somewhere; a pre-resolved
system has at most one constraint covering `x`, so they are the same. -/
theorem exists_discard_data {Γ Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {M₀ : Term S α τ₀} {x₀ : α τ₀}
    (hdec : Γ = Γ₁ ++ XItem.know M₀ (fun _ => Term.var x₀) :: Γ₂)
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (hpre : XPreResolved Γ) :
    ∃ X : α τ₀, XItem.ded X (fun _ => Term.var x₀) ∈ Γ₁ ∧
      XRecipeOpen Γ₁ (Term.var X : Term S α τ₀) ∧
      XPrec Γ (Term.var X : Term S α τ₀) M₀ ∧
      ∀ y : α τ₀, M₀ = Term.var y → (⟨τ₀, y⟩ : Sigma α) ∉ (Term.var X : Term S α τ₀).varFinset := by
  subst hdec
  have hit : XItem.know M₀ (fun _ => Term.var x₀ : Val S α ι τ₀)
      ∈ Γ₁ ++ XItem.know M₀ (fun _ => Term.var x₀) :: Γ₂ :=
    List.mem_append_right _ (List.mem_cons_self ..)
  have hx₀ : (⟨τ₀, x₀⟩ : Sigma α) ∈ Val.vars (fun _ => Term.var x₀ : Val S α ι τ₀) :=
    Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, by simp⟩
  -- well-formedness puts a constraint covering `x₀` in the prefix
  obtain ⟨-, hv, -⟩ := hwf.at_pos (Γ₁ := Γ₁) (Γ₂ := Γ₂) rfl
  obtain ⟨jt, hjt, hcov⟩ := Set.mem_iUnion₂.mp (hv hx₀)
  -- `prop:inv_strat` puts one whose variable is `⪯ M₀`
  obtain ⟨-, hrule⟩ := hstrat _ hit
  obtain ⟨p, ⟨kt, hkt, hkd, hkcov⟩, hprec⟩ := hrule _ hx₀
  -- and a pre-resolved system has only one constraint covering it, so they agree
  have hsame : jt = kt := by
    by_contra hne
    obtain ⟨A, B, C, hsplit⟩ := exists_split (List.mem_append_left _ hjt) hkt hne
    rcases hsplit with ⟨hsplit⟩ | ⟨hsplit⟩
    · exact Set.disjoint_left.mp (hpre.disj A B C jt kt hsplit) hcov hkcov
    · exact Set.disjoint_left.mp (hpre.disj A B C kt jt hsplit) hkcov hcov
  subst hsame
  -- the constraint is on a variable, so it asks for `x₀` itself
  obtain ⟨X, hX⟩ : ∃ X : α τ₀, jt = XItem.ded X (fun _ => Term.var x₀) := by
    cases jt with
    | ded Y u =>
      obtain ⟨y, rfl⟩ := hpre.varRhs _ (List.mem_append_left _ hjt)
      have hy : (⟨τ₀, x₀⟩ : Sigma α) = ⟨_, y⟩ := by
        simpa [XItem.covered, Val.vars] using hcov
      obtain ⟨rfl, hyv⟩ := Sigma.mk.injEq .. ▸ hy
      obtain rfl : y = x₀ := by simpa using hyv.symm
      exact ⟨Y, rfl⟩
    | _ => exact absurd hcov (by simp [XItem.covered])
  subst hX
  obtain rfl : p = (⟨τ₀, X⟩ : Sigma α) := by simpa [XItem.dedVar] using hkd.symm
  refine ⟨X, hjt, ⟨pubTerm_var X, ?_⟩, ⟨?_, fun q hq => ?_⟩, fun y hy => ?_⟩
  · intro q hq
    rw [Finset.mem_coe, Term.varFinset_var, Finset.mem_singleton] at hq
    exact Or.inr (hq ▸ List.mem_map.mpr ⟨_, hjt, rfl⟩)
  · -- the constraint's variable is no parameter, so it needs none
    rw [maxpar_var]
    have hnp : (⟨τ₀, X⟩ : Sigma α)
        ∉ xPars (Γ₁ ++ XItem.know M₀ (fun _ => Term.var x₀) :: Γ₂) := by
      refine fun hc => hwf.not_mem_xDed hc ?_
      exact List.mem_map.mpr ⟨_, List.mem_append_left _ hjt, hkd⟩
    have h0 : parLevel (Γ₁ ++ XItem.know M₀ (fun _ => Term.var x₀) :: Γ₂)
        (⟨τ₀, X⟩ : Sigma α) = 0 := by
      by_contra hc
      exact hnp ((parLevel_pos_iff _ (⟨τ₀, X⟩ : Sigma α)).mp (by omega))
    rw [h0]
    exact Nat.zero_le _
  · rw [Term.varFinset_var, Finset.mem_singleton] at hq
    exact hq ▸ hprec
  · -- and a rule's recipe that is a variable is a parameter, which `X` is not
    refine fun hc => hwf.not_mem_xDed ((hstrat _ hit).1 y hy) ?_
    rw [Term.varFinset_var, Finset.mem_singleton] at hc
    exact hc ▸ List.mem_map.mpr ⟨_, List.mem_append_left _ hjt, hkd⟩

end DiscardData

section Below

variable {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The class of values the pre-resolution phase runs in**: closed under passing to a subterm,
read at the one index the encoding reads values at. The thesis names two of these and never the
notion — *every* value, when no quadruple anywhere is missing an equation, and `sst(t₀)`, the strict
subterms of the value a `Relate` step fired at, when the quadruples are missing one only above it.
Only `Coalesce` reads the class, and all it reads is that the arguments of a value in it are in
it. -/
def SubClosed (i₀ : ι) (P : SVal S α ι → Prop) : Prop :=
  ∀ (υ ν : S.Srt) (v : Val S α ι υ) (u : Val S α ι ν), SubOrSelf (u i₀) (v i₀) → P ⟨υ, v⟩ →
    P ⟨ν, u⟩

/-- **Every value is a class**, which is the one the progression lemma's second and third cases
run in. -/
theorem subClosed_true (i₀ : ι) : SubClosed i₀ (fun _ : SVal S α ι => True) :=
  fun _ _ _ _ _ _ => trivial

/-- **And the strict subterms of one value are a class**, which is the one its first case runs in:
the thesis' `sst(t₀)`. -/
theorem subClosed_properSubterm (i₀ : ι) {τ₀ : S.Srt} (w : Val S α ι τ₀) :
    SubClosed i₀ fun q : SVal S α ι => IsProperSubterm (q.2 i₀) (w i₀) :=
  fun _ _ _ _ hsub hv => IsProperSubterm.of_subOrSelf hsub hv

/-- **And the `R`-reduced values are a class**, which is the one the thesis reads `Rfun` at
throughout: "pour tout `t` clos `R`-réduit". A subterm of a reduced term is reduced
(`Normal.of_isProperSubterm`). -/
theorem subClosed_normal [Subsingleton ι] (i₀ : ι) (R : Rules S α) :
    SubClosed i₀ fun q : SVal S α ι => ∀ i, Normal R (q.2 i) := by
  intro _ _ v u hsub hv i
  rw [Subsingleton.elim i i₀]
  exact normal_of_mem_subterms (hv i₀) (mem_subterms_of_subOrSelf hsub)

/-- **An intersection of classes is a class.** -/
theorem SubClosed.and {i₀ : ι} {P Q : SVal S α ι → Prop} (hP : SubClosed i₀ P)
    (hQ : SubClosed i₀ Q) : SubClosed i₀ fun q => P q ∧ Q q :=
  fun υ ν v u hsub h => ⟨hP υ ν v u hsub h.1, hQ υ ν v u hsub h.2⟩

/-- **An argument of a value of the class is one too**, which is the form the dispatch of the three
rules asks for it in. -/
theorem SubClosed.arg {i₀ : ι} {P : SVal S α ι → Prop} (h : SubClosed i₀ P) :
    ∀ (υ : S.Srt) (f : S.Op) (hf : S.resSort f = υ)
      (us : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)),
      P ⟨υ, fun j => Term.app f hf fun i => us i j⟩ → ∀ i, P ⟨S.argSort f i, us i⟩ :=
  fun υ _f hf us hP i =>
    h υ _ _ _ (SubOrSelf.proper (IsProperSubterm.direct hf (fun k => us k i₀) i)) hP

variable [Subsingleton ι]

/-- **The class travels along a step's `nps` transfer.** `lem:nps`(i) says a pre-resolution step
leaves not pre-resolved only *instances* of what was not pre-resolved before, so a class the old
values lie in holds of the new ones too — the step's unifier costing nothing, the assignment
absorbing it. -/
theorem SubClosed.valsIn {i₀ : ι} {P : SVal S α ι → Prop} (hP : SubClosed i₀ P)
    {μ : Subst S α α} {T T' : Set (XVal S α ι)} (hlv : compFo μ lv = lv)
    (h : ValsIn T (valImg μ T'))
    (hbound : ∀ q ∈ T', P ⟨q.1, Val.isubst lv q.2⟩) :
    ∀ q ∈ T, P ⟨q.1, Val.isubst lv q.2⟩ := by
  intro q hq
  obtain ⟨t, ht, i', hmem⟩ := h q hq i₀
  obtain ⟨p, hp, rfl⟩ := ht
  rw [Subsingleton.elim i' i₀] at hmem
  -- the new value is a node of the old one's image, which the assignment reads as the old one
  have hsub := SubOrSelf.subst (subOrSelf_of_mem_subterms hmem) (fun υ y => lv υ y i₀)
  have hval : Val.isubst lv (Val.isubst (diag μ) p.2) i₀ = Val.isubst lv p.2 i₀ := by
    rw [isubst_diag, hlv]
  rw [show (Val.isubst (diag μ) p.2 i₀).subst (fun υ y => lv υ y i₀)
      = Val.isubst lv (Val.isubst (diag μ) p.2) i₀ from rfl, hval] at hsub
  exact hP p.1 q.1 _ _ hsub (hbound p hp)

end Below


section BelowEmpty

variable [Kinds S] [DecidableEq (Sigma α)] {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **And so does the emptiness of the sets below it**: the inequality of the third component is
pointwise, so a set that was empty stays empty — which is how the thesis' `Rfun* ⊆ Rfun*` is read
here. -/
theorem rSet_eq_empty_of_rFun_le {Γ Δ : XSystem S α ι} {rc' : Subst S α α}
    (hfin : RFinite Γ rc lv) (hfin' : RFinite Δ rc' lv) (hle : rFun Δ rc' lv ≤ rFun Γ rc lv)
    {ν : S.Srt} {u : Val S α ι ν} (h : rSet Γ rc lv u = ∅) : rSet Δ rc' lv u = ∅ := by
  have hcard : rFun Δ rc' lv ⟨ν, u⟩ ≤ rFun Γ rc lv ⟨ν, u⟩ := Finsupp.le_def.mp hle ⟨ν, u⟩
  rw [rFun_apply Δ hfin', rFun_apply Γ hfin, h] at hcard
  simp only [Set.ncard_empty, Nat.le_zero] at hcard
  exact (Set.ncard_eq_zero (hfin'.sets ⟨ν, u⟩)).mp hcard

/-- **What the pre-resolution phase needs beyond the invariant**: a list of equations it reads
`Rfun*` over, no quadruple at a value of the class missing one of them, and the class holding of
every value the system leaves not pre-resolved. The thesis states the triple twice over — once with
`Ψ` the system's own equations and the class everything, where `Relate` has been run to exhaustion,
and once with `Ψ` the equations from before the `Relate` step and the class `sst(t₀)`, where the two
last conditions are `eq:rfun_zero_relate` and `cor:appl_relate`. -/
structure XPreData (P : SVal S α ι → Prop) (k : ℕ) (Ψ Γ : XSystem S α ι)
    (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (exc : Option ((ν : S.Srt) × Term S α ν)) : Prop where
  /-- The equations are the system's own, and totally stratified. -/
  eqns : XEqnsOk Ψ Γ
  /-- `prop:total_strat_regles` in its excused form, at the recipe the frame keeps out: this is
  where it lives, because the recipe moves by each step's record just as the equations do. -/
  tot : XTotStratBut Γ exc
  /-- And what the phase knows about that recipe itself — `cor:appl_relate`'s second conclusion read
  at it, which is what turns into the restricted derivations the dispatch inverts. -/
  away : XAwayOk Γ exc
  /-- Every constraint the system leaves unresolved has arity at most `k`, which is the second
  conclusion of `cor:appl_context` and `cor:appl_narrowing` and what makes the restricted frame
  enough. -/
  arity : ∀ p ∈ xVnps Γ, dedLevel Γ p ≤ k
  /-- No quadruple at a value of the class is missing one of the equations, read over the frame
  restricted to the rules of at most `k` parameters other than the excused one — the thesis' `Φ₁`.
  It is asked only while a pre-resolution rule can still fire: on a pre-resolved system nothing
  reads it, and the bound `k` `cor:appl_narrowing` gives is vacuous there (`xVnps` being empty, the
  corollary says nothing about the arities of the rules whose value held the redex). -/
  empty : ¬ XPreResolved Γ →
    ∀ q : SVal S α ι, P q → rStar Γ rc lv (xFactsAway Γ k exc) Ψ q.2 = ∅
  /-- And everything the system leaves not pre-resolved is in the class. -/
  nps : ∀ q ∈ xNps Γ, P ⟨q.1, Val.isubst lv q.2⟩

/-- **The same with the equations and the excused recipe left to the phase to choose**, which is
what the run carries: each step replaces both by their own image. The bound `k` does not move.

The flag `b` is what the excused rule costs: where it holds nothing is excused, and then — and only
then — the run keeps the measure. A phase a `Context-1` step opens runs at `b := False` and is
carried by the first component alone. -/
def XPreRun (P : SVal S α ι → Prop) (k : ℕ) (Γ : XSystem S α ι) (rc : Subst S α α)
    (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (b : Prop) : Prop :=
  ∃ (Ψ : XSystem S α ι) (exc : Option ((ν : S.Srt) × Term S α ν)),
    XPreData P k Ψ Γ rc lv exc ∧ (b → exc = none)

end BelowEmpty

section Coalesced

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  {E R : Rules S α} {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **And two constraints asking for one value are settled by `Coalesce`**: the recipe that needs
more parameters is replaced by the other, which the equations the system already has identify it
with. The semantic condition is `hempty` — no quadruple is missing an equation — and it is where
this reading is coarser than the thesis', whose `Rfun(λ,Σ,t) = ∅` is asked only of the subterms of
one value.

Everything is read on the **away-frame**: the rules of at most `k` parameters other than the one a
`Context-1` step has published, with `prop:total_strat_regles` asked only of those (`XTotStratBut Γ
exc`). That is the one reading all three cases of `lem:comp_prio` share, and it is what lets the
phase run in the middle of a `Context-1` phase. The price: with a rule excused the measure's own
components are not comparable, so `MeasLe` and the `rFun` inequality come out only where nothing is
excused, and the step hands on the excused recipe its record leaves. -/
theorem exists_pre_step_of_same (i₀ : ι) {Γ Γ₁ Γ₂ Γ₃ Ψ : XSystem S α ι} {τ : S.Srt}
    {X₁ X₂ : α τ} {t : Val S α ι τ} {k : ℕ}
    {exc : Option ((ν : S.Srt) × Term S α ν)}
    (hdec : Γ = Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))
    (hne : (⟨τ, X₁⟩ : Sigma α) ≠ ⟨τ, X₂⟩)
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (hrc : RcOk rc Γ) (hbut : XTotStratBut Γ exc)
    (haway : XAwayOk Γ exc) (heqn : XEqnsOk Ψ Γ)
    (hwfrc : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → SoAvoids rc Zs)
    {P : SVal S α ι → Prop}
    (hPclosed : ∀ (υ : S.Srt) (f : S.Op) (hf : S.resSort f = υ)
      (us : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)),
      P ⟨υ, fun j => Term.app f hf fun i => us i j⟩ → ∀ i, P ⟨S.argSort f i, us i⟩)
    (hempty : ∀ q : SVal S α ι, P q → rStar Γ rc lv (xFactsAway Γ k exc) Ψ q.2 = ∅)
    (hPt : P ⟨τ, Val.isubst lv t⟩)
    (hdedF : ∀ (υ : S.Srt) (Y : α υ) (u : Val S α ι υ), XItem.ded Y u ∈ Γ →
      (⟨υ, u⟩ : XVal S α ι) ∈ xNps Γ →
      ∃ (N : Term S α υ) (w : Val S α ι υ), N.subst rc = rc υ Y ∧
        Val.isubst lv w = Val.isubst lv u ∧ XDed (xFactsAway Γ k exc) N w)
    (hsat : XSatBy E R false rc lv Γ)
    {Cov : XSystem S α ι → XSystem S α ι → Prop}
    (hcov : Cov Γ (xSubstSo (oneSubst X₂ (Term.var X₁))
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)))) :
    ∃ (Δ : XSystem S α ι) (rc' : Subst S α α), XStep Γ (some Δ) ∧ Cov Γ Δ ∧ RcOk rc' Δ ∧
      XSatBy E R false rc' lv Δ ∧
      (exc = none → MeasLe R (measOf R rc' lv Δ) (measOf R rc lv Γ) ∧
        rFun Δ rc' lv ≤ rFun Γ rc lv) ∧ MultiLe R (tMulti R lv Δ) (tMulti R lv Γ) ∧
      (∀ p ∈ xDed Δ, maxpar Δ (rc' p.1 p.2) ≤ dedLevel Δ p) ∧
      (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
        (XItem.eqn Zs A B : XItem S α ι) ∈ Δ → SoAvoids rc' Zs) ∧
      (∃ μ : Subst S α α, ValsIn (xNps Δ) (valImg μ (xNps Γ)) ∧ compFo μ lv = lv) ∧
      XLinkStep rc Γ rc' Δ ∧
      ∃ (Ψ' : XSystem S α ι) (exc' : Option ((ν : S.Srt) × Term S α ν)), XEqnsOk Ψ' Δ ∧
        XTotStratBut Δ exc' ∧ XAwayOk Δ exc' ∧ (exc = none → exc' = none) ∧
        ∀ (υ : S.Srt) (u : Val S α ι υ), rStar Γ rc lv (xFactsAway Γ k exc) Ψ u = ∅ →
          rStar Δ rc' lv (xFactsAway Δ k exc') Ψ' u = ∅ := by
  subst hdec
  have hitX₁ : XItem.ded X₁ t ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) :=
    List.mem_append_right _ (List.mem_cons_self ..)
  have hitX₂ : XItem.ded X₂ t ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) :=
    List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_cons_self ..)))
  -- the two constraints make the value one the rules can fire at
  have hnps : (⟨τ, t⟩ : XVal S α ι) ∈ xNps (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) :=
    Or.inr ⟨X₁, X₂, hitX₁, hitX₂, fun hc => hne (by rw [hc])⟩
  have hdedt : ∀ Y : α τ, XItem.ded Y t ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) →
      ∃ (N : Term S α τ) (w : Val S α ι τ), N.subst rc = rc τ Y ∧
        Val.isubst lv w = Val.isubst lv t ∧
          XDed (xFactsAway (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) k exc) N w :=
    fun Y hit => hdedF τ Y t hit hnps
  have hstep : XStep (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))
      (some (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)))) := .coalesce hne
  have htot' : exc = none → XTotStratSys (xSubstSo (oneSubst X₂ (Term.var X₁))
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) := fun hnone =>
    xTotStratSys_of_step hwf (xSysWF_of_step hwf hstep) hstrat hstep
      (xTotStratSys_of_but_none hwf (hnone ▸ hbut))
  have hveqn : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) →
      ∀ p ∈ A.varFinset ∪ B.varFinset, p ∉ Zs →
        p ∈ xPars (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) ∨
          p ∈ xDed (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) :=
    fun _ _ _ _ hit p hp hZ => mem_pars_or_ded_of_mem_eqn hwf hit hp hZ
  obtain ⟨-, rc', hrc', hsat', hmeas, hmaxpar, havoid', hlink, hrstar₀⟩ :=
    comp_coalesce rfl hne hwf hstrat hrc (e := exc) hbut heqn.mem heqn.tot
    hwfrc hveqn havoid hPclosed hempty hPt hdedt
    (fun _ hq => varFinset_subset_of_mem_xFactsStrat hwf hq) (rFinite_all i₀ _ rc lv)
    (fun rc'' => rFinite_all i₀ _ rc'' lv) htot' (xLevelsOk_coalesce hwf) hsat
  have hrstar := hrstar₀
  have hlev := xLevelsOk_coalesce (ι := ι) (X₁ := X₁) (X₂ := X₂) (t := t) hwf
  refine ⟨_, rc', hstep, hcov, hrc', hsat', hmeas,
    MultiLe.of_le tMulti_le_coalesce, ?_, ?_,
    ⟨Term.idSubst, ?_, compFo_id lv⟩, hlink, xSubstSo (oneSubst X₂ (Term.var X₁)) Ψ,
    eSubst (oneSubst X₂ (Term.var X₁)) exc, ⟨isEqn_substSo heqn.isEqn, ?_, ?_⟩,
    xTotStratBut_coalesce' hwf (xSysWF_of_step hwf hstep) hbut,
    xAwayOk_coalesce' hwf (xSysWF_of_step hwf hstep) haway,
    fun hnone => by simp [hnone], fun υ u h₀ => ?_⟩
  · -- the levels are the old ones, and the recipes need no more parameters than before
    intro p hp
    obtain ⟨hpΓ, hpX₂⟩ := mem_xDed_coalesce hwf hp
    rw [maxpar_congr_levels hlev, dedLevel_coalesce hpX₂]
    exact le_trans (hmaxpar p) (hwfrc p hpΓ)
  · -- and the equations are the old ones, their bound variables included
    intro Zs υ A B hmem
    obtain ⟨A₁, B₁, hmem₁, -, -⟩ := exists_eqn_of_mem_xSubstSo hmem
    refine havoid' Zs υ A₁ B₁ ?_
    rcases List.mem_append.mp hmem₁ with h | h
    · exact List.mem_append_left _ h
    · rcases List.mem_cons.mp h with heq | h
      · exact absurd heq (by simp)
      · rcases List.mem_append.mp h with h | h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))
        · rcases List.mem_cons.mp h with heq | h
          · exact absurd heq (by simp)
          · exact List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (List.mem_cons_of_mem _ h)))
  · rw [valImg_id]
    exact ValsIn.of_subset xNps_coalesce
  · -- the equations the phase carries travel to the system the step leaves
    intro Zs υ A B hmem
    obtain ⟨A₁, B₁, hmem₁, rfl, rfl⟩ := exists_eqn_of_mem_xSubstSo hmem
    exact eqn_mem_coalesce (List.mem_map.mpr ⟨_, heqn.mem Zs υ A₁ B₁ hmem₁, rfl⟩)
  · -- and stay totally stratified, the record being legal at the arities
    intro Zs υ A B hmem
    obtain ⟨A₁, B₁, hmem₁, rfl, rfl⟩ := exists_eqn_of_mem_xSubstSo hmem
    have hmemΓ := heqn.mem Zs υ A₁ B₁ hmem₁
    have hZs : Zs ∈ xBinders (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) :=
      ⟨υ, A₁, B₁, hmemΓ⟩
    refine xTotStratEqn_subst (xSysWF_of_step hwf hstep) hlev (xRecordOk_coalesce' hwf)
      (soAvoids_oneSubst hwf (mem_xDed_of_mem hitX₂) hZs fun q hq => ?_) (fun q hq => ?_)
      (heqn.tot Zs υ A₁ B₁ hmem₁)
    · rw [Term.varFinset_var, Finset.mem_singleton] at hq
      subst hq
      exact fun hc => not_mem_xDed_of_binder hwf hZs hc (mem_xDed_of_mem hitX₁)
    · by_cases hqZ : q ∈ Zs
      · exact Or.inr (Or.inr hqZ)
      · exact (hveqn Zs υ A₁ B₁ hmemΓ q hq hqZ).imp id Or.inl
  · -- and the quadruples they leave missing are the images of the old ones, so none
    refine Set.subset_eq_empty (hrstar k υ u) ?_
    rw [h₀]
    exact Set.image_empty _

end Coalesced

section Dispatch

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}



/-- **A constraint whose right-hand side is an application is settled by `Imitate` or `Project`**,
and which of the two is read off the solution (`xDed_away_cases`): the constraint's derivation
either reads a rule of the frame, and then `Project` unifies the constraint's value with **that**
rule's; or it applies the symbol to recipes deriving the arguments' values, and then `Imitate` hands
those recipes to fresh variables. `Fail` is the third possibility, which `comp_fail` excludes, so
nothing else can happen. The assignment of recipes moves only in the second case, and only at the
fresh variables — which is why the measure is read at the old one through `measOf_congr_rc`.

The derivation is **given**, over the away-frame — the rules of at most `k` parameters other than
the one a `Context-1` step published (`exists_dedF_of_xVnps`) — rather than computed from the
solution. That is what makes the dispatch available in the middle of a `Context-1` phase, where
total stratification holds only in its excused form; it also makes the step `Project` fires at a
rule the frame *keeps*, which is the whole point of excluding one. The price, again: the measure's
own readings come out only where nothing is excused. -/
theorem exists_pre_step_of_app (i₀ : ι) {Γ Γ₁ Γ₂ Ψ : XSystem S α ι} {k : ℕ} {τ : S.Srt}
    {X : α τ} {f : S.Op} {hf : S.resSort f = τ}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    {exc : Option ((ν : S.Srt) × Term S α ν)}
    (hdec : Γ = Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (hbut : XTotStratBut Γ exc) (haway : XAwayOk Γ exc)
    (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ)
    (hwfrc : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → SoAvoids rc Zs)
    (heqn : XEqnsOk Ψ Γ)
    (hdedF : ∃ (N : Term S α τ) (w : Val S α ι τ), N.subst rc = rc τ X ∧
      Val.isubst lv w = Val.isubst lv (fun j => Term.app f hf fun i => ts i j) ∧
      XDed (xFactsAway Γ k exc) N w)
    {QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop}
    {Cov : XSystem S α ι → XSystem S α ι → Prop}
    (hspec : PreCovAt Γ₁ Γ₂ X hf ts lv QP Cov) :
    ∃ (Δ : XSystem S α ι) (rc' : Subst S α α), XStep Γ (some Δ) ∧ Cov Γ Δ ∧ RcOk rc' Δ ∧
      XSatBy E R false rc' lv Δ ∧
      (exc = none → MeasLe R (measOf R rc' lv Δ) (measOf R rc lv Γ) ∧
        rFun Δ rc' lv ≤ rFun Γ rc lv) ∧ MultiLe R (tMulti R lv Δ) (tMulti R lv Γ) ∧
      (∀ p ∈ xDed Δ, maxpar Δ (rc' p.1 p.2) ≤ dedLevel Δ p) ∧
      (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
        (XItem.eqn Zs A B : XItem S α ι) ∈ Δ → SoAvoids rc' Zs) ∧
      (∃ μ : Subst S α α, ValsIn (xNps Δ) (valImg μ (xNps Γ)) ∧ compFo μ lv = lv ∧
        ∀ (τ₀ : S.Srt) (t₀ : Val S α ι τ₀),
          (∀ p ∈ xNps Γ, p = (⟨τ₀, t₀⟩ : XVal S α ι)) →
          (∀ Y Z : α τ₀, XItem.ded Y t₀ ∈ Γ → XItem.ded Z t₀ ∈ Γ → Y = Z) →
          (∀ (υ : S.Srt) (N : Term S α υ) (u : Val S α ι υ), XRule Γ N u →
            ∀ (i : ι) (y : α υ), u i ≠ Term.var y) →
          ValsInStrict (xNps Δ) (valImg μ {(⟨τ₀, t₀⟩ : XVal S α ι)})) ∧
      XLinkStep rc Γ rc' Δ ∧
      ∃ (Ψ' : XSystem S α ι) (exc' : Option ((ν : S.Srt) × Term S α ν)), XEqnsOk Ψ' Δ ∧
        XTotStratBut Δ exc' ∧ XAwayOk Δ exc' ∧ (exc = none → exc' = none) ∧
        ∀ (υ : S.Srt) (u : Val S α ι υ), rStar Γ rc lv (xFactsAway Γ k exc) Ψ u = ∅ →
          rStar Δ rc' lv (xFactsAway Δ k exc') Ψ' u = ∅ := by
  subst hdec
  have htotn : exc = none →
      XTotStratSys (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) :=
    fun hnone => xTotStratSys_of_but_none hwf (hnone ▸ hbut)
  obtain ⟨N₀, w₀, hN₀, hw₀, hded₀⟩ := hdedF
  rcases xDed_away_cases hN₀ hw₀ hded₀ with ⟨M, t, hmem, hXrc, heq⟩ |
    ⟨hpub, Ns, hNs, ss, hss, hdeds⟩
  · -- the derivation reads a rule of the frame: `Project`, at that rule
    have hrule : XRule (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) M t :=
      xRule_of_mem_xFactsStrat hmem.1
    obtain ⟨μ, xs, hQ, hunif, hsupp, hxs, hnd, himg, hvars, hlv, hmgu⟩ := hspec.unifier heq
    obtain ⟨hleg, hXM, hcovt, hμ, hfresh, himgsol⟩ :=
      project_data_of_unifier hwf hstrat hrc hsat hsep hrule
        (xTotStrat_of_mem_xFactsStrat hmem.1) hXrc hsupp hxs himg hvars
    have hstep : XStep (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
        (some (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
          ++ xRecordsFo xs μ)) :=
      .project hf ts hrule hleg hXM hcovt hunif hμ hsupp hxs hnd hfresh himgsol hvars hmgu
    obtain ⟨-, hsat', hmeas, hrstar₀⟩ := comp_project hf ts hwf hrule hleg hXM hcovt hunif hμ
      hsupp hxs hnd hfresh himgsol hvars hmgu hXrc hlv (rFinite_all i₀ _ rc lv)
      (rFinite_all i₀ _ rc lv)
      (e := exc) hbut
      (fun hnone => xTotStratSys_of_step hwf (xSysWF_of_step hwf hstep) hstrat hstep
        (htotn hnone))
      (xLevelsOk_project hwf) hsat
    have hrstar := hrstar₀
    have hXd : (⟨τ, X⟩ : Sigma α)
        ∈ xDed (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) :=
      List.mem_map.mpr ⟨_, List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
    refine ⟨_, rc, hstep,
      hspec.project hQ hrule hleg hXM hcovt hsupp himg hfresh
        (fun p hp q hq => (himgsol p hp q hq).2) hμ,
      ?_, hsat', hmeas, MultiLe.of_le (tMulti_le_project hlv), ?_, ?_,
      ⟨μ, xNps_project hunif hsupp hxs, hlv, fun _ _ hsingle hone hΦ =>
        xNps_strict_project rfl hwf hsingle hone hΦ hrule hunif hsupp hxs⟩,
      xLinkStep_project hXrc, xSubstSo (oneSubst X M) Ψ, eSubst (oneSubst X M) exc,
      ⟨isEqn_substSo heqn.isEqn, ?_, ?_⟩,
      xTotStratBut_project hwf (xSysWF_of_step hwf hstep) hleg (xLevelsOk_project hwf) hbut,
      xAwayOk_of_record (xLevelsOk_project hwf)
        (xRecordOk_project hwf (xSysWF_of_step hwf hstep) hleg (xLevelsOk_project hwf))
        (xPrecOf_xVnps_project hwf (xSysWF_of_step hwf hstep) hstrat hrule hsupp hxs hvars)
        haway,
      fun hnone => by simp [hnone], fun υ u h₀ => ?_⟩
    · intro p hp
      rw [xPars_project (t₀ := fun j => Term.app f hf fun i => ts i j)] at hp
      exact hrc p hp
    · -- the levels are the old ones, and the assignment has not moved
      intro p hp
      obtain ⟨hpΓ, hpX⟩ := mem_xDed_project hwf hp
      rw [maxpar_project (t₀ := fun j => Term.app f hf fun i => ts i j) (xs := xs),
        dedLevel_project (t₀ := fun j => Term.app f hf fun i => ts i j) hpX]
      exact hwfrc p hpΓ
    · -- and the equations are the images of the old ones, bound variables and all
      intro Zs υ A B hmem
      obtain ⟨A₁, B₁, hmem₁⟩ := exists_eqn_of_mem_project hmem
      obtain ⟨A₂, B₂, hmem₂, -, -⟩ := exists_eqn_of_mem_xSubstSo hmem₁
      refine havoid Zs υ A₂ B₂ ?_
      rcases List.mem_append.mp hmem₂ with h | h
      · exact List.mem_append_left _ h
      · rcases List.mem_cons.mp h with heq | h
        · exact absurd heq (by simp)
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    · -- the equations the phase carries travel to the system the step leaves
      intro Zs υ A B hmem
      obtain ⟨A₁, B₁, hmem₁, rfl, rfl⟩ := exists_eqn_of_mem_xSubstSo hmem
      exact eqn_mem_project (List.mem_map.mpr ⟨_, heqn.mem Zs υ A₁ B₁ hmem₁, rfl⟩)
    · -- and stay totally stratified, the recipe the step records being legal at its position
      intro Zs υ A B hmem
      obtain ⟨A₁, B₁, hmem₁, rfl, rfl⟩ := exists_eqn_of_mem_xSubstSo hmem
      have hmemΓ := heqn.mem Zs υ A₁ B₁ hmem₁
      have hZs : Zs ∈
          xBinders (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) :=
        ⟨υ, A₁, B₁, hmemΓ⟩
      refine xTotStratEqn_subst (xSysWF_of_step hwf hstep) (xLevelsOk_project hwf)
        (xRecordOk_project hwf (xSysWF_of_step hwf hstep) hleg (xLevelsOk_project hwf))
        (soAvoids_oneSubst hwf hXd hZs fun q hq => ?_) (fun q hq => ?_)
        (heqn.tot Zs υ A₁ B₁ hmem₁)
      · rcases hleg.2 (Finset.mem_coe.mpr hq) with hqp | hqd
        · exact fun hc => not_mem_xPars_of_binder hwf hZs hc
            (by rw [xPars_append]; exact Or.inl hqp)
        · exact fun hc => not_mem_xDed_of_binder hwf hZs hc
            (by rw [xDed_append]; exact Or.inl hqd)
      · by_cases hqZ : q ∈ Zs
        · exact Or.inr (Or.inr hqZ)
        · exact (mem_pars_or_ded_of_mem_eqn hwf hmemΓ hq hqZ).imp id Or.inl
    · -- and the quadruples they leave missing are the images of the old ones, so none
      refine Set.subset_eq_empty (hrstar k Ψ υ u) ?_
      rw [h₀]
      exact Set.image_empty _
  · -- the derivation applies the symbol: `Imitate`, the arguments' recipes going to fresh variables
    obtain ⟨Xs, hXs, hXsnd⟩ := exists_fresh_family (fun i => S.argSort f i)
      (xVars_finite (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    -- the sub-derivations are over the away-frame: read them under the assignment
    have hsub : xFactsAway (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
        k exc ⊆ xFacts Term.idSubst (dsubstVars S α ι)
          (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) := by
      rintro q ⟨⟨it, hit, -, hfact⟩, -, -⟩
      exact List.mem_map.mpr ⟨it, hit, hfact⟩
    have hded : ∀ i, XDed (xFacts rc lv
        (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
        ((Ns i).subst rc) (Val.isubst lv (ts i)) := by
      intro i
      rw [← hss i]
      exact xDed_inst_of_syn hrc ((hdeds i).mono hsub)
    obtain ⟨rc₁, hagree, hmove, hrc₁, hX, hnew⟩ :=
      exists_imitate_data hrc hsat hXs hXsnd hNs hded
    have hstep : XStep (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
        (some (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
          (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
            XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂))) :=
      .imitate hf hpub Xs ts hXs hXsnd
    obtain ⟨-, hsat', hmeas, hrstar₀⟩ := comp_imitate hf hpub Xs hwf hXs hXsnd hX hnew
      (rFinite_all i₀ _ rc₁ lv) (rFinite_all i₀ _ rc₁ lv) (e := exc) hbut
      (fun hnone => xTotStratSys_of_step hwf (xSysWF_of_step hwf hstep) hstrat hstep
        (htotn hnone))
      (xLevelsOk_imitate hwf hXs) (hsat.congr_rc hagree)
    have hrstar := hrstar₀
    have hlev := xLevelsOk_imitate (ι := ι) hwf hXs
    have hXd : (⟨τ, X⟩ : Sigma α)
        ∈ xDed (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) :=
      List.mem_map.mpr ⟨_, List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
    refine ⟨_, rc₁, hstep, hspec.imitate hpub hXs hXsnd, ?_, hsat', ?_, tMulti_le_imitate,
      ?_, ?_,
      ⟨Term.idSubst, ?_, compFo_id lv,
        fun _ _ hsingle hone _ => xNps_strict_imitate rfl hwf hsingle hone⟩,
      xLinkStep_imitate hf Xs (fun p hp => hagree p (mem_xVars_of_mem_xRcDom hp)) hX,
      xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i))) Ψ,
      eSubst (oneSubst X (Term.app f hf fun i => Term.var (Xs i))) exc,
      ⟨isEqn_substSo heqn.isEqn, ?_, ?_⟩,
      xTotStratBut_imitate hwf (xSysWF_of_step hwf hstep) hXs (xLevelsOk_imitate hwf hXs) hbut,
      xAwayOk_of_record (xLevelsOk_imitate hwf hXs)
        (xRecordOk_imitate hwf hXs (xLevelsOk_imitate hwf hXs))
        (xPrecOf_xVnps_imitate hwf (xSysWF_of_step hwf hstep)) haway,
      fun hnone => by simp [hnone], fun υ u h₀ => ?_⟩
    · intro p hp
      rw [xPars_substSo, xPars_imitate] at hp
      exact hrc₁ p hp
    · -- the measure is read at the old assignment, which the step has not moved on the frame
      intro hnone
      obtain ⟨hle, hr⟩ := hmeas hnone
      refine ⟨?_, ?_⟩
      · rw [← measOf_congr_rc (fun _ hq => varFinset_subset_of_mem_xFactsStrat hwf hq)
          (fun p hp => hagree p (mem_xVars_of_mem_xRcDom hp))]
        exact hle
      · rw [← rFun_congr_rc (fun _ hq => varFinset_subset_of_mem_xFactsStrat hwf hq)
          (fun p hp => hagree p (mem_xVars_of_mem_xRcDom hp))]
        exact hr
    · -- the old constraints keep their arity, and the fresh ones get the resolved one's
      intro p hp
      rw [maxpar_congr_levels hlev]
      rcases mem_xDed_imitate hwf hp with ⟨hpΓ, hpX⟩ | ⟨i, rfl⟩
      · have hpv : p ∈ xVars (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) :=
          mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ hpΓ))
        rw [hagree p hpv, dedLevel_imitate hpX fun i hc => hXs i (hc ▸ hpv)]
        exact hwfrc p hpΓ
      · rw [dedLevel_imitate_fresh hwf hXs i]
        refine le_trans ?_ (hwfrc _ hXd)
        rw [← hagree _ (mem_xVars_of_mem_xIntro
          (xBound_subset_xIntro _ (xDed_subset_xBound _ hXd))), hX]
        refine maxpar_le_of_mem_subterms (q := ⟨S.argSort f i, rc₁ (S.argSort f i) (Xs i)⟩) ?_
        rw [Term.subterms_app]
        exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, Term.self_mem_subterms _⟩)
    · -- and the equations are the old ones, read under an assignment that has not moved on them
      intro Zs υ A B hmem
      obtain ⟨A₁, B₁, hmem₁, -, -⟩ := exists_eqn_of_mem_xSubstSo hmem
      have hold : (XItem.eqn Zs A₁ B₁ : XItem S α ι)
          ∈ Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂ := by
        rcases List.mem_append.mp hmem₁ with h | h
        · rcases List.mem_append.mp h with h | h
          · exact List.mem_append_left _ h
          · obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
            exact absurd hi (by simp)
        · rcases List.mem_cons.mp h with heq | h
          · exact absurd heq (by simp)
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
      refine soAvoids_imitate hmove hX
        (hagree _ (mem_xVars_of_mem_xIntro
          (xBound_subset_xIntro _ (xDed_subset_xBound _ hXd))))
        (not_mem_binders_of_bound hwf rfl hold)
        (fun i hc => hXs i (mem_xVars_of_mem_xIntro (mem_xIntro_of_mem hold hc)))
        (havoid Zs υ A₁ B₁ hold)
    · rw [valImg_id]
      exact xNps_imitate
    · -- the equations the phase carries travel to the system the step leaves
      intro Zs υ A B hmem
      obtain ⟨A₁, B₁, hmem₁, rfl, rfl⟩ := exists_eqn_of_mem_xSubstSo hmem
      exact eqn_mem_imitate (List.mem_map.mpr ⟨_, heqn.mem Zs υ A₁ B₁ hmem₁, rfl⟩)
    · -- and stay totally stratified, the fresh variables carrying the resolved one's arity
      intro Zs υ A B hmem
      obtain ⟨A₁, B₁, hmem₁, rfl, rfl⟩ := exists_eqn_of_mem_xSubstSo hmem
      have hmemΓ := heqn.mem Zs υ A₁ B₁ hmem₁
      have hZs : Zs ∈
          xBinders (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) :=
        ⟨υ, A₁, B₁, hmemΓ⟩
      refine xTotStratEqn_subst (xSysWF_of_step hwf hstep) hlev
        (xRecordOk_imitate hwf hXs hlev)
        (soAvoids_oneSubst hwf hXd hZs fun q hq => ?_) (fun q hq => ?_)
        (heqn.tot Zs υ A₁ B₁ hmem₁)
      · rw [Term.varFinset_app, Finset.mem_biUnion] at hq
        obtain ⟨i, -, hq⟩ := hq
        rw [Term.varFinset_var, Finset.mem_singleton] at hq
        subst hq
        exact fun hc => hXs i (mem_xVars_of_mem_xIntro (mem_xIntro_of_mem hmemΓ hc))
      · by_cases hqZ : q ∈ Zs
        · exact Or.inr (Or.inr hqZ)
        · exact (mem_pars_or_ded_of_mem_eqn hwf hmemΓ hq hqZ).imp id Or.inl
    · -- and the quadruples they leave missing are the images of the old ones, so none
      refine Set.subset_eq_empty (hrstar k Ψ υ u) ?_
      rw [rStar_congr_rc (F := xFactsAway
          (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) k exc) heqn.sub
        (fun _ hq => varFinset_subset_of_mem_xFactsStrat hwf hq.1)
        (fun p hp => hagree p (mem_xVars_of_mem_xRcDom hp)), h₀]
      exact Set.image_empty _

/-- **A satisfied system that is not pre-resolved admits a pre-resolution step**, keeping a solution
and without raising the measure: `lem:preres_sat` says which shape the system has, and the three
lemmas settle each shape. This is the dispatch `lem:comp_prio` runs the priority phase on, and it
runs it with one rule excused as well — the restricted derivations `hdedF` are what decides the
shape, and on the away-frame the `Project` case lands at a rule the frame keeps. -/
theorem exists_pre_step_of_not_preResolved (i₀ : ι) {Γ Ψ : XSystem S α ι} {k : ℕ}
    {exc : Option ((ν : S.Srt) × Term S α ν)}
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (hbut : XTotStratBut Γ exc) (haway : XAwayOk Γ exc)
    (heqn : XEqnsOk Ψ Γ)
    (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ)
    (hwfrc : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → SoAvoids rc Zs)
    {P : SVal S α ι → Prop}
    (hPclosed : ∀ (υ : S.Srt) (f : S.Op) (hf : S.resSort f = υ)
      (us : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)),
      P ⟨υ, fun j => Term.app f hf fun i => us i j⟩ → ∀ i, P ⟨S.argSort f i, us i⟩)
    (hempty : ∀ q : SVal S α ι, P q → rStar Γ rc lv (xFactsAway Γ k exc) Ψ q.2 = ∅)
    (hPnps : ∀ q ∈ xNps Γ, P ⟨q.1, Val.isubst lv q.2⟩)
    (hdedF : ∀ (υ : S.Srt) (Y : α υ) (u : Val S α ι υ), XItem.ded Y u ∈ Γ →
      (⟨υ, u⟩ : XVal S α ι) ∈ xNps Γ →
      ∃ (N : Term S α υ) (w : Val S α ι υ), N.subst rc = rc υ Y ∧
        Val.isubst lv w = Val.isubst lv u ∧ XDed (xFactsAway Γ k exc) N w)
    (hres : ¬ XPreResolved Γ)
    {QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop}
    {Cov : XSystem S α ι → XSystem S α ι → Prop}
    (hspec : PreCovSpec Γ lv QP Cov) :
    ∃ (Δ : XSystem S α ι) (rc' : Subst S α α), XStep Γ (some Δ) ∧ Cov Γ Δ ∧ RcOk rc' Δ ∧
      XSatBy E R false rc' lv Δ ∧
      (exc = none → MeasLe R (measOf R rc' lv Δ) (measOf R rc lv Γ) ∧
        rFun Δ rc' lv ≤ rFun Γ rc lv) ∧ MultiLe R (tMulti R lv Δ) (tMulti R lv Γ) ∧
      (∀ p ∈ xDed Δ, maxpar Δ (rc' p.1 p.2) ≤ dedLevel Δ p) ∧
      (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
        (XItem.eqn Zs A B : XItem S α ι) ∈ Δ → SoAvoids rc' Zs) ∧
      (∃ μ : Subst S α α, ValsIn (xNps Δ) (valImg μ (xNps Γ)) ∧ compFo μ lv = lv) ∧
      XLinkStep rc Γ rc' Δ ∧
      ∃ (Ψ' : XSystem S α ι) (exc' : Option ((ν : S.Srt) × Term S α ν)), XEqnsOk Ψ' Δ ∧
        XTotStratBut Δ exc' ∧ XAwayOk Δ exc' ∧ (exc = none → exc' = none) ∧
        ∀ (υ : S.Srt) (u : Val S α ι υ), rStar Γ rc lv (xFactsAway Γ k exc) Ψ u = ∅ →
          rStar Δ rc' lv (xFactsAway Δ k exc') Ψ' u = ∅ := by
  rcases exists_dec_of_not_preResolved hwf hres with
    ⟨Γ₁, Γ₂, τ, X, f, hf, ts, hdec⟩ | ⟨Γ₁, Γ₂, Γ₃, τ, X₁, X₂, t, hdec, hne⟩
  · -- a constraint asking for an application, whose own derivation decides the rule
    obtain ⟨Δ, rc', hstep, hcov, hrc', hsat', hmeas, ht, hlevels, havoids, hvals, hlink, hΨ'⟩ :=
      exists_pre_step_of_app i₀ hdec hwf hstrat hbut haway hrc hsat hsep hwfrc havoid heqn
        (hdedF τ X _ (mem_ded_of_dec hdec) (nps_of_dec i₀ hdec)) (hspec.atApp hdec)
    exact ⟨Δ, rc', hstep, hcov, hrc', hsat', hmeas, ht, hlevels, havoids,
      ⟨hvals.imp fun μ h => ⟨h.1, h.2.1⟩, hlink, hΨ'⟩⟩
  · have hPt : P ⟨τ, Val.isubst lv t⟩ := by
      refine hPnps ⟨τ, t⟩ (Or.inr ⟨X₁, X₂, ?_, ?_, fun hc => hne (by rw [hc])⟩)
      · rw [hdec]
        exact List.mem_append_right _ (List.mem_cons_self ..)
      · rw [hdec]
        exact List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..)))
    exact exists_pre_step_of_same i₀ hdec hne hwf hstrat hrc hbut haway heqn hwfrc
      havoid hPclosed hempty hPt hdedF hsat (hspec.coalesce hdec hne)

/-- **The first pre-resolution step of the phase a `Relate` step opens.** `Relate` leaves exactly
one value not pre-resolved and exactly one constraint asking for it, so `Coalesce` — the one rule
that reads the class — cannot fire, and the step asks nothing of the quadruples at all. What it
leaves not pre-resolved is *strictly* below that value, which is `lem:nps`(ii), so the rest of the
phase runs in the class `sst(t₀)`, where `eq:rfun_zero_relate` is what the thesis has. That is the
step the thesis never writes down: `cor:appl_relate` is stated for a run of **one or more** rules,
and this is why the first of them needs no hypothesis. -/
theorem exists_pre_step_of_single (i₀ : ι) {Γ Ψ : XSystem S α ι} {k : ℕ} {τ₀ : S.Srt}
    {t₀ : Val S α ι τ₀}
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (htot : XTotStratSys Γ) (heqn : XEqnsOk Ψ Γ)
    (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ)
    (hwfrc : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → SoAvoids rc Zs)
    (harity : ∀ p ∈ xVnps Γ, dedLevel Γ p ≤ k)
    (hsingle : ∀ p ∈ xNps Γ, p = (⟨τ₀, t₀⟩ : XVal S α ι))
    (hone : ∀ Y Z : α τ₀, XItem.ded Y t₀ ∈ Γ → XItem.ded Z t₀ ∈ Γ → Y = Z)
    (hΦ : ∀ (υ : S.Srt) (N : Term S α υ) (u : Val S α ι υ), XRule Γ N u →
      ∀ (i : ι) (y : α υ), u i ≠ Term.var y)
    (hres : ¬ XPreResolved Γ)
    {QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop}
    {Cov : XSystem S α ι → XSystem S α ι → Prop}
    (hspec : PreCovSpec Γ lv QP Cov) :
    ∃ (Δ : XSystem S α ι) (rc' : Subst S α α), XStep Γ (some Δ) ∧ Cov Γ Δ ∧ RcOk rc' Δ ∧
      XSatBy E R false rc' lv Δ ∧ MeasLe R (measOf R rc' lv Δ) (measOf R rc lv Γ) ∧
      rFun Δ rc' lv ≤ rFun Γ rc lv ∧ MultiLe R (tMulti R lv Δ) (tMulti R lv Γ) ∧
      (∀ p ∈ xDed Δ, maxpar Δ (rc' p.1 p.2) ≤ dedLevel Δ p) ∧
      (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
        (XItem.eqn Zs A B : XItem S α ι) ∈ Δ → SoAvoids rc' Zs) ∧
      (∀ q ∈ xNps Δ, IsProperSubterm (Val.isubst lv q.2 i₀) (Val.isubst lv t₀ i₀)) ∧
      XLinkStep rc Γ rc' Δ ∧
      ∃ Ψ' : XSystem S α ι, XEqnsOk Ψ' Δ ∧
        ∀ (υ : S.Srt) (u : Val S α ι υ), rStar Γ rc lv (xFactsBelow Γ k) Ψ u = ∅ →
          rStar Δ rc' lv (xFactsBelow Δ k) Ψ' u = ∅ := by
  rcases exists_dec_of_not_preResolved hwf hres with
    ⟨Γ₁, Γ₂, τ, X, f, hf, ts, hdec⟩ | ⟨Γ₁, Γ₂, Γ₃, τ, X₁, X₂, t, hdec, hne⟩
  · have hit := mem_ded_of_dec hdec
    have hnps := nps_of_dec i₀ hdec
    obtain ⟨Δ, rc', hstep, hcov, hrc', hsat', hmeas, ht, hlevels, havoids,
      ⟨μ, -, hlv, hstrict⟩, hlink, Ψ', exc', heqn', -, -, hnone', htr⟩ :=
      exists_pre_step_of_app i₀ (exc := none) hdec hwf hstrat htot.but (by simp [XAwayOk]) hrc
        hsat hsep hwfrc havoid heqn
        (exists_xDed_restricted htot hrc hsat hwfrc hit
          (harity ⟨τ, X⟩ (mem_xVnps.mpr ⟨_, hit, Or.inl hnps⟩))) (hspec.atApp hdec)
    obtain ⟨hle, hr⟩ := hmeas rfl
    obtain rfl : exc' = none := hnone' rfl
    refine ⟨Δ, rc', hstep, hcov, hrc', hsat', hle, hr, ht, hlevels, havoids, fun q hq => ?_,
      hlink, Ψ', heqn', htr⟩
    obtain ⟨j, hj⟩ := isProperSubterm_of_valsInStrict hlv (hstrict τ₀ t₀ hsingle hone hΦ) hq i₀
    rwa [Subsingleton.elim j i₀] at hj
  · -- `Coalesce`'s shape is two constraints on one value, and only one constraint asks for `t₀`
    exfalso
    subst hdec
    have hmem₁ : XItem.ded X₁ t ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) :=
      List.mem_append_right _ (List.mem_cons_self ..)
    have hmem₂ : XItem.ded X₂ t ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) :=
      List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_cons_self ..)))
    have hnps : (⟨τ, t⟩ : XVal S α ι) ∈
        xNps (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) :=
      Or.inr ⟨X₁, X₂, hmem₁, hmem₂, fun hc => hne (by rw [hc])⟩
    have heq := hsingle _ hnps
    rw [Sigma.mk.injEq] at heq
    obtain ⟨rfl, heq2⟩ := heq
    have ht : t = t₀ := eq_of_heq heq2
    subst ht
    exact hne (by rw [hone X₁ X₂ hmem₁ hmem₂])

end Dispatch

section Invariant

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **What the three lemmas ask of the system and of the assignment, bar
`prop:total_strat_equations`**, gathered: this is the invariant the pre-resolution phase carries.
Six of the eight conditions are about the system alone and two are about the pair — the arity bound
on the recipes and their avoidance of the equations' bound variables, which the thesis never states
because its `θ, λ ⊨ Σ` is a solution of a *reachable* system.

`prop:total_strat_equations` is **not** here, and the reason is this: the equation a `Relate` or a
`Context` step records is not totally stratified until the constraint it created is resolved, so the
phase those steps open cannot carry it. What it carries instead is the list of equations it reads
`Rfun*` over (`XEqnsOk`), and `prop:total_strat_equations` comes back at the pre-resolved end.

`prop:total_strat_regles` is **not** here either, for the same reason: the rule a `Context-1` step
publishes is not totally stratified until the same moment. What the phase carries is its *excused*
form, at the recipe it keeps out of its frame — and because that recipe moves by each step's record,
it belongs with the frame data the phase carries (`XPreData.tot`), not with the conditions on the
system alone. -/
structure XPhaseOkBut (Γ : XSystem S α ι) (rc : Subst S α α) : Prop where
  /-- The system is well formed, which is §4.3's stratification invariant. -/
  wf : XSysWF Γ
  /-- And stratified in the sense of `prop:inv_strat`. -/
  strat : XStrat Γ
  /-- §4.1's kinds of variable are separated. -/
  sep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ
  /-- And what the system leaves not pre-resolved sits inside what it normalises (`lem:nps`). -/
  nps : XNpsOk Γ
  /-- No value mentions a variable the records have resolved, which with well-formedness is all
  `XSigmaOk` asks (`xSigmaOk_of_vals`). -/
  vals : XValsOk Γ
  /-- Each recipe needs no more parameters than its constraint's arity. -/
  levels : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p
  /-- And none of them mentions an equation's bound variables. -/
  avoids : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
    (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → SoAvoids rc Zs

/-- **And with `prop:total_strat_regles` and `prop:total_strat_equations` as well**: this is what
`Discard` needs, and what a phase opened by a rule that publishes no recipe and records no equation
keeps throughout. -/
structure XPhaseOk (Γ : XSystem S α ι) (rc : Subst S α α) : Prop extends
    XPhaseOkBut Γ rc where
  /-- Its environment rules are totally stratified (`prop:total_strat_regles`). -/
  tot : XTotStratSys Γ
  /-- The system's equations are totally stratified (`prop:total_strat_equations`). -/
  toteqn : XTotStratEqns Γ

/-- **And `σ` is well formed**, which is what `XSigmaOk` says: its other conditions are
well-formedness read at the item (`xSigmaOk_of_vals`). -/
theorem XPhaseOkBut.sigma {Γ : XSystem S α ι} {rc : Subst S α α} (h : XPhaseOkBut Γ rc) :
    XSigmaOk Γ := xSigmaOk_of_vals h.wf h.vals

theorem XPhaseOk.sigma {Γ : XSystem S α ι} {rc : Subst S α α} (h : XPhaseOk Γ rc) :
    XSigmaOk Γ := h.toXPhaseOkBut.sigma

/-- **`Discard` keeps it too**, which is what lets the priority phase run the four rules: the rule
it reads becomes an equation, so the levels do not move (`xLevelsOk_discard`), no value appears, and
the equation it records binds nothing — `SoAvoids θ []` holding of any assignment. -/
theorem XPhaseOk.discard {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M N : Term S α τ}
    {t : Val S α ι τ} {rc rc' : Subst S α α} (h : XPhaseOk (Γ₁ ++ XItem.know M t :: Γ₂) rc)
    (hded : XDed (xFactsSyn (Γ₁ ++ Γ₂)) N t) (hN : XRecipeOpen Γ₁ N)
    (hprec : XPrec (Γ₁ ++ XItem.know M t :: Γ₂) N M)
    (hmaxpar : ∀ p : Sigma α, maxpar (Γ₁ ++ XItem.eqn [] N M :: Γ₂) (rc' p.1 p.2)
      ≤ maxpar (Γ₁ ++ XItem.eqn [] N M :: Γ₂) (rc p.1 p.2))
    (havoid' : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ (Γ₁ ++ XItem.know M t :: Γ₂) → SoAvoids rc' Zs) :
    XPhaseOk (Γ₁ ++ XItem.eqn [] N M :: Γ₂) rc' := by
  have hwf' : XSysWF (Γ₁ ++ XItem.eqn [] N M :: Γ₂) := h.wf.discard hN
  refine ⟨⟨hwf', h.strat.discard, ?_, xNpsOk_discard h.nps,
    xValsOk_of_step h.vals (XTrans.main (R := (∅ : Rules S α)) (.discard hded hN hprec)),
    ?_, ?_⟩, xTotStratSys_discard h.wf hwf' h.tot,
    xTotStratEqns_discard h.wf hwf' hprec h.tot h.toteqn⟩
  · -- the rule it reads carries the only value that disappears
    refine sep_of_items (fun jt hjt => ?_) (fun jt hjt p hp => Or.inl ?_) h.sep
    · rcases List.mem_append.mp hjt with hj | hj
      · exact valVars_subset_xValVars (List.mem_append_left _ hj)
      · rcases List.mem_cons.mp hj with rfl | hj
        · simp [XItem.valVars]
        · exact valVars_subset_xValVars (List.mem_append_right _ (List.mem_cons_of_mem _ hj))
    · rcases List.mem_append.mp hjt with hj | hj
      · exact mem_xIntro_of_mem (List.mem_append_left _ hj) hp
      · rcases List.mem_cons.mp hj with rfl | hj
        · rw [XItem.intro_eqn] at hp
          exact absurd hp (by simp)
        · exact mem_xIntro_of_mem (List.mem_append_right _ (List.mem_cons_of_mem _ hj)) hp
  · -- the levels are the old ones, item for item
    intro p hp
    have hf := forall₂_replace (Γ₁ := Γ₁) (Γ₂ := Γ₂) (it := XItem.know (ι := ι) M t)
      (it' := XItem.eqn [] N M) rfl rfl
    have hdedlev : dedLevel (Γ₁ ++ XItem.eqn [] N M :: Γ₂) p
        = dedLevel (Γ₁ ++ XItem.know M t :: Γ₂) p := dedLevel_forall₂ hf p
    have hpold : p ∈ xDed (Γ₁ ++ XItem.know (ι := ι) M t :: Γ₂) := by
      rw [xDed_eq_of_dedVar_none (it := XItem.know (ι := ι) M t) rfl Γ₁ Γ₂]
      rwa [xDed_eq_of_dedVar_none (it := XItem.eqn (ι := ι) [] N M) rfl Γ₁ Γ₂] at hp
    refine le_trans (hmaxpar p) ?_
    rw [maxpar_congr_levels (xLevelsOk_discard (ι := ι) (M := M) (N := N) (t := t)), hdedlev]
    exact h.levels p hpold
  · -- and the equation it records binds nothing
    intro Zs υ A B hmem
    rcases List.mem_append.mp hmem with hj | hj
    · exact havoid' Zs υ A B (List.mem_append_left _ hj)
    · rcases List.mem_cons.mp hj with heq | hj
      · obtain ⟨rfl, hZs, -, -⟩ := XItem.eqn.injEq .. ▸ heq
        subst hZs
        exact ⟨fun p hp => absurd hp (by simp), fun υ y _ p _ => by simp⟩
      · exact havoid' Zs υ A B (List.mem_append_right _ (List.mem_cons_of_mem _ hj))

/-- **`Constrain` keeps the whole invariant**, `prop:total_strat_equations` included: it records no
equation, only the first-order solution of the equality it solves, so the equations are the old ones
read under a unifier the assignment absorbs. The arities do not move either — the item it removes is
an equality constraint, which has neither a parameter nor a constraint variable
(`dedLevel_constrain`) — and the assignment of recipes does not move at all, so the avoidance is the
old one read at the old equations. -/
theorem XPhaseOk.constrain {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {u v : Val S α ι τ}
    {μ : Subst S α α} {xs : List (Sigma α)} {rc : Subst S α α}
    (h : XPhaseOk (Γ₁ ++ XItem.eq u v :: Γ₂) rc)
    (hunif : Val.isubst (diag μ) u = Val.isubst (diag μ) v)
    (hμ : FoOk μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ Val.vars u ∪ Val.vars v) (hxsnd : xs.Nodup)
    (hxsfresh : ∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ XItem.eq u v :: Γ₂))
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧
      q ∉ xSolved (Γ₁ ++ XItem.eq u v :: Γ₂))
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ Val.vars u ∪ Val.vars v)
    (hmgu : ∀ i : ι, Mgu μ [(⟨τ, u i, v i⟩ : Rule S α)]) :
    XPhaseOk (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) rc := by
  have hwf' := h.wf.constrain (μ := μ) hxsnd hxsfresh
  refine ⟨⟨hwf', xStrat_constrain h.strat,
    sep_constrain hsupp hxs (fun p hp q hq => (hμimg p hp q hq).1) hμvars h.sep,
    xNpsOk_constrain hunif hsupp hxs h.nps,
    xValsOk_of_step h.vals (XTrans.main (R := (∅ : Rules S α))
      (.constrain hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars hmgu)), ?_, ?_⟩,
    xTotStratSys_constrain h.wf hwf' h.tot, xTotStratEqns_constrain h.wf hwf' h.toteqn⟩
  · -- the constraints and their arities are the old ones
    intro p hp
    have hpΓ := mem_xDed_constrain (u := u) hp
    have hpΓ' : p ∈ xDed (Γ₁ ++ XItem.eq u v :: Γ₂) := by
      obtain ⟨jt, hjt, hjd⟩ := List.mem_map.mp hpΓ
      rcases List.mem_append.mp hjt with hk | hk
      · exact List.mem_map.mpr ⟨jt, List.mem_append_left _ hk, hjd⟩
      · exact List.mem_map.mpr ⟨jt, List.mem_append_right _ (List.mem_cons_of_mem _ hk), hjd⟩
    rw [maxpar_congr_levels xLevelsOk_constrain, dedLevel_constrain (v := v) hpΓ]
    exact h.levels p hpΓ'
  · -- and the equations are the old ones, read under an assignment that has not moved
    intro Zs υ A B hmem
    rcases List.mem_append.mp hmem with hj | hj
    · have hj' := mem_eqn_of_mem_xSubstFo hj
      rcases List.mem_append.mp hj' with hk | hk
      · rcases List.mem_append.mp hk with hk | hk
        · exact h.avoids Zs υ A B (List.mem_append_left _ hk)
        · exact h.avoids Zs υ A B (List.mem_append_right _ (List.mem_cons_of_mem _ hk))
      · simp at hk
    · obtain ⟨q, -, heq⟩ := List.mem_map.mp hj
      exact absurd heq (by simp)

/-- **And the equations it inherits are the ones it reads `Rfun*` over**: the step appends, so the
levels do not move at any variable an old equation mentions — the one it introduces is fresh — and
`prop:total_strat_equations` travels to each of them. The equation the step *records* is not among
them, which is the point. -/
theorem xEqnsOk_relate {Γ : XSystem S α ι} {τ : S.Srt} {X₀ : α τ} {M₀ : Term S α τ}
    {t₀ : Val S α ι τ} (hwf : XSysWF Γ) (hX₀ : (⟨τ, X₀⟩ : Sigma α) ∉ xVars Γ)
    (htot : XTotStratEqns Γ) :
    XEqnsOk (Γ.filter XItem.isEqn)
      (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) := by
  refine ⟨fun it hit => (List.mem_filter.mp hit).2,
    fun Zs υ A B hit => List.mem_append_left _ (List.mem_filter.mp hit).1,
    fun Zs υ A B hit p hp hpZ => ?_⟩
  have hmem := (List.mem_filter.mp hit).1
  have hvars := mem_pars_or_ded_of_mem_eqn hwf hmem hp hpZ
  have hpne : p ≠ (⟨τ, X₀⟩ : Sigma α) := by
    refine fun hc => hX₀ (hc ▸ mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ ?_))
    rcases hvars with hpp | hpd
    · exact xPars_subset_xBound _ hpp
    · exact xDed_subset_xBound _ hpd
  have hd : dedLevel (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) p
      = dedLevel Γ p := by
    rcases hvars with hpp | hpd
    · rw [dedLevel_eq_zero_of_not_mem ?_, dedLevel_eq_zero_of_not_mem (hwf.not_mem_xDed hpp)]
      rw [xDed_append]
      rintro (hc | hc)
      · exact hwf.not_mem_xDed hpp hc
      · obtain ⟨jt, hjt, hb⟩ := List.mem_map.mp hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hjt
        rcases hjt with rfl | rfl | rfl
        · exact hpne (by simpa [XItem.dedVar] using hb.symm)
        · exact absurd hb (by simp [XItem.dedVar])
        · exact absurd hb (by simp [XItem.dedVar])
    · exact dedLevel_append_of_mem _ _ _ hpd
  rw [hd, maxpar_congr_levels xLevelsOk_relate, maxpar_congr_levels xLevelsOk_relate]
  exact htot _ hmem p hp hpZ

/-- **`Relate` keeps the invariant bar `prop:total_strat_equations`** — which it breaks, by design:
the equation it records relates the constraint it has just introduced, whose arity is the largest in
the system, to the recipe of the rule it fired at, so that arity is not *below* the parameters the
two sides need. Everything else travels: the three system-side conditions by their own per-rule
lemmas, the kinds' separation because the value it publishes is one the system already had and the
variable it introduces is fresh, the arity bound because the recipe the assignment gives that
variable is a recipe at the end of the system, and the avoidance because the assignment moves only
there. -/
theorem XPhaseOkBut.relate {Γ : XSystem S α ι} {rc rc' : Subst S α α} {τ : S.Srt}
    {X₀ : α τ} {M₀ : Term S α τ} {t₀ : Val S α ι τ} (h : XPhaseOkBut Γ rc)
    (hrule : XRule Γ M₀ t₀) (hX₀ : (⟨τ, X₀⟩ : Sigma α) ∉ xVars Γ)
    (hrcne : ∀ p : Sigma α, p ≠ (⟨τ, X₀⟩ : Sigma α) → rc' p.1 p.2 = rc p.1 p.2)
    (hopen : XRecipeOpen Γ (rc' τ X₀)) :
    XPhaseOkBut (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) rc' := by
  have hwf' := h.wf.relate hrule fun hc => hX₀ (mem_xVars_of_mem_xIntro hc)
  -- the value the step publishes is the rule's own, so it adds no first-order variable
  have hvalt₀ : Val.vars t₀ ⊆ xValVars Γ := by
    exact fun q hq => Set.mem_biUnion hrule hq
  have hval : ∀ jt ∈ Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀],
      XItem.valVars jt ⊆ xValVars Γ := by
    intro jt hjt
    rcases List.mem_append.mp hjt with hj | hj
    · exact fun q hq => Set.mem_biUnion hj hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl
      exacts [hvalt₀, by simp [XItem.valVars], hvalt₀]
  refine ⟨hwf', h.strat.relate X₀ M₀ t₀, ?_, xNpsOk_relate h.nps,
    xValsOk_of_step h.vals (XTrans.main (R := (∅ : Rules S α)) (.relate X₀ hrule hX₀)), ?_, ?_⟩
  · -- the only variable the step introduces is the fresh one, which no value mentions
    refine sep_of_items hval (fun jt hjt p hp => ?_) h.sep
    rcases List.mem_append.mp hjt with hj | hj
    · exact Or.inl (mem_xIntro_of_mem hj hp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl
      · obtain rfl : p = (⟨τ, X₀⟩ : Sigma α) := by simpa [XItem.intro, XItem.bound] using hp
        exact Or.inr fun hc => hX₀ (Or.inl (Or.inl (xValVars_subset_of_items hval hc)))
      · exact absurd hp (by simp [XItem.intro])
      · exact absurd hp (by simp [XItem.intro, XItem.bound])
  · -- the levels do not move, and the fresh constraint takes the whole system for its arity
    intro p hp
    rw [xDed_append] at hp
    rcases hp with hpΓ | hp
    · have hpne : p ≠ (⟨τ, X₀⟩ : Sigma α) := fun hc => hX₀ (hc ▸
        mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ hpΓ)))
      rw [hrcne p hpne, maxpar_congr_levels xLevelsOk_relate,
        dedLevel_append_of_mem _ _ _ hpΓ]
      exact h.levels p hpΓ
    · obtain ⟨jt, hjt, hb⟩ := List.mem_map.mp hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hjt
      rcases hjt with rfl | rfl | rfl
      · obtain rfl : p = (⟨τ, X₀⟩ : Sigma α) := by simpa [XItem.dedVar] using hb.symm
        exact maxpar_le_dedLevel_of_recipeOpen hwf' hopen
      · exact absurd hb (by simp [XItem.dedVar])
      · exact absurd hb (by simp [XItem.dedVar])
  · -- and the equation it records binds nothing, while the old ones are read as before
    intro Zs υ A B hmem
    rcases List.mem_append.mp hmem with hj | hj
    · refine ⟨fun p hp => ?_, fun ν y hy q hq => ?_⟩
      · rw [hrcne p fun hc => hX₀ (hc ▸ mem_xVars_of_mem_xIntro (mem_xIntro_of_mem hj hp))]
        exact (h.avoids Zs υ A B hj).1 p hp
      · by_cases hyX : (⟨ν, y⟩ : Sigma α) = (⟨τ, X₀⟩ : Sigma α)
        · obtain ⟨rfl, hy'⟩ := Sigma.mk.injEq .. ▸ hyX
          obtain rfl : y = X₀ := eq_of_heq hy'
          intro hcq
          rcases hopen.2 (Finset.mem_coe.mpr hq) with hqp | hqd
          · exact not_mem_xPars_of_binder h.wf ⟨υ, A, B, hj⟩ hcq hqp
          · exact not_mem_xDed_of_binder h.wf ⟨υ, A, B, hj⟩ hcq hqd
        · rw [hrcne ⟨ν, y⟩ hyX] at hq
          exact (h.avoids Zs υ A B hj).2 ν y hy q hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with heq | heq | heq
      · exact absurd heq (by simp)
      · obtain ⟨rfl, hZs, -, -⟩ := XItem.eqn.injEq .. ▸ heq
        subst hZs
        exact ⟨fun p hp => absurd hp (by simp), fun υ y _ p _ => by simp⟩
      · exact absurd heq (by simp)

/-- **The equations a `Context` step carries**: the ones the system had. Its substitution is
first-order, so it leaves them where they are, and the block it inserts publishes no parameter and
binds only fresh variables, so no level moves and they stay totally stratified. The equation the
step *records* is not among them, and that is why the phase reads `Rfun*` over a named list rather
than over the system's own equations.

Read at the block abstractly, because the two `Context` rules insert different ones and the
argument sees neither: all it asks is that the block publish no parameter and bind nothing the
system already constrains. -/
theorem xEqnsOk_block {Γ₁ Γ₂ Δ : XSystem S α ι} {μ : Subst S α α} {xs : List (Sigma α)}
    (hwf : XSysWF (Γ₁ ++ Γ₂))
    (hwf' : XSysWF (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂) ++ xRecordsFo xs μ))
    (hpar : ∀ jt ∈ Δ, XItem.par jt = none)
    (hfr : ∀ jt ∈ Δ, ∀ p : Sigma α, XItem.dedVar jt = some p → p ∉ xDed (Γ₁ ++ Γ₂))
    (htot : XTotStratEqns (Γ₁ ++ Γ₂)) :
    XEqnsOk ((Γ₁ ++ Γ₂).filter XItem.isEqn)
      (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂) ++ xRecordsFo xs μ) := by
  have hlev : XLevelsOk (Γ₁ ++ Γ₂)
      (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂) ++ xRecordsFo xs μ) := xLevelsOk_block hpar hfr
  refine ⟨fun it hit => (List.mem_filter.mp hit).2, fun Zs υ A B hit => ?_,
    fun Zs υ A B hit => ?_⟩
  · refine List.mem_append_left _ (List.mem_map.mpr ⟨XItem.eqn Zs A B, ?_, rfl⟩)
    rcases List.mem_append.mp (List.mem_filter.mp hit).1 with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · exact List.mem_append_right _ h
  · have hmem := (List.mem_filter.mp hit).1
    have h := xTotStratEqn_subst hwf' hlev (xRecordOk_idSubst hwf hlev) (soAvoids_id Zs)
      (fun p hp => ?_) (htot _ hmem)
    · simp only [Term.subst_id] at h
      exact h
    · rcases Finset.mem_union.mp hp with hp | hp
      · rcases (hwf.recipeIn_of_eqn hmem).1.2 (Finset.mem_coe.mpr hp) with (hr | hr) | hr
        exacts [Or.inl hr, Or.inr (Or.inl hr), Or.inr (Or.inr hr)]
      · rcases (hwf.recipeIn_of_eqn hmem).2.2 (Finset.mem_coe.mpr hp) with (hr | hr) | hr
        exacts [Or.inl hr, Or.inr (Or.inl hr), Or.inr (Or.inr hr)]

/-- **At `Context-2`'s block.** -/
theorem xEqnsOk_context₂ {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {ctx' : Term S (Hole S α) τ₀} {rcp : Subst S (Hole S α) α}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {μ : Subst S α α} {xs : List (Sigma α)}
    (hwf : XSysWF (Γ₁ ++ Γ₂))
    (hwf' : XSysWF (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ))
    (hfr : ∀ jt ∈ d.block₂ (ι := ι) Ys rcp ctx', ∀ p : Sigma α,
      XItem.dedVar jt = some p → p ∉ xDed (Γ₁ ++ Γ₂))
    (htot : XTotStratEqns (Γ₁ ++ Γ₂)) :
    XEqnsOk ((Γ₁ ++ Γ₂).filter XItem.isEqn)
      (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) :=
  xEqnsOk_block hwf hwf' (par_eq_none_of_mem_block₂ d) hfr htot

/-- **And at `Context-1`'s**, which has the published rule and its equation in it besides. -/
theorem xEqnsOk_context₁ {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l)
    {rcp rcp' : Subst S (Hole S α) α}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {μ : Subst S α α} {xs : List (Sigma α)}
    (hwf : XSysWF (Γ₁ ++ Γ₂))
    (hwf' : XSysWF (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ))
    (hfr : ∀ jt ∈ d.block₁ (ι := ι) Ys rcp rcp' r, ∀ p : Sigma α,
      XItem.dedVar jt = some p → p ∉ xDed (Γ₁ ++ Γ₂))
    (htot : XTotStratEqns (Γ₁ ++ Γ₂)) :
    XEqnsOk ((Γ₁ ++ Γ₂).filter XItem.isEqn)
      (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) :=
  xEqnsOk_block hwf hwf' (par_eq_none_of_mem_block₁ d) hfr htot

/-- **A `Context-1` step keeps the invariant bar `prop:total_strat_regles` and
`prop:total_strat_equations`.** The seven conditions are the `*_context₁` lemmas of §4.3 and §4.1
read at the block it inserts, with the arity bound and the avoidance read off the step's own account
of the assignment. Both propositions are exceptions — the rule it publishes and the equation it
records are stratified only once the phase that follows has reached a pre-resolved system — and that
is exactly why they are not fields here. -/
theorem XPhaseOkBut.context₁ {R : Rules S α} {Γ Δ : XSystem S α ι} {rc rc' : Subst S α α}
    (h : XPhaseOkBut Γ rc) (hstep : XContext₁Step R Γ Δ)
    (hlevels : ∀ p ∈ xDed Δ, maxpar Δ (rc' p.1 p.2) ≤ dedLevel Δ p)
    (havoids : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Δ → SoAvoids rc' Zs) : XPhaseOkBut Δ rc' := by
  cases hstep with
  | @mk Γ₁ Γ₂ τ₀ l r hR d hproper hr rcp rcp' zc tv Ys hrules hfresh hsame hzpub hzc hzfix
      μ xs hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh
      hμvars hmgu hμfix =>
    have hrvars : ∀ p ∈ r.varFinset, ∃ q ∈ d.ls, p ∈ (q.2).varFinset := by
      obtain ⟨q, hq, hsub, -⟩ := hr
      exact fun p hp => ⟨q, hq, Term.varFinset_subset_of_mem_subterms hsub hp⟩
    have hYnew' : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
        xIntro (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs} := by
      intro q hq hc
      rcases hc with hc | hc
      · exact hYnew q hq (Or.inl (Or.inl (mem_xVars_of_mem_xIntro hc)))
      · exact hYnew q hq (Or.inl (Or.inr hc))
    refine ⟨xSysWF_context₁ h.wf hrvars hsame hfresh
        (fun q hq => pubClosed_of_pubCst (hzpub q hq)) hleg hunif hcovls hYnew' hYinj
        hxsnd hxsfresh,
      xStrat_context₁ d hproper ?_ hrules hsame hunif hYnew' h.strat,
      sep_context₁ d ?_ hrules hsupp hxs (fun p hp q hq => (hμimg p hp q hq).1) hμvars hYnew
        hqfresh h.sep,
      xNpsOk_context₁ hunif hsupp hxs h.nps,
      xValsOk_of_step h.vals (XTrans.main (.context₁ hR d hproper hr rcp rcp' zc Ys hrules
        hfresh hsame hzpub hzc hzfix hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd
        hxsfresh hμimg hqfo hqfresh hμvars hmgu hμfix)),
      hlevels, havoids⟩
    · obtain ⟨q, hq, hsub, -⟩ := hr
      exact ⟨q, hq, hsub⟩
    · intro p hp
      obtain ⟨q, hq, hpq⟩ := hrvars p (Finset.mem_coe.mp hp)
      exact Set.mem_biUnion hq (Finset.mem_coe.mpr hpq)

/-- **A `Context-2` step keeps the invariant bar `prop:total_strat_equations`.** It adds no
environment rule, so `prop:total_strat_regles` survives it (`xTotStratSys_context₂`) and the phase
it opens is the one the other branches run — which is why `Context-2` costs none of the excused
machinery `Context-1` asks for. `prop:total_strat_equations` is the exception, the step recording an
equation between the two readings of its decomposition; `xEqnsOk_context₂` is what the phase carries
instead. -/
theorem XPhaseOkBut.context₂ {R : Rules S α} {Γ Δ : XSystem S α ι} {rc rc' : Subst S α α}
    (h : XPhaseOkBut Γ rc) (hstep : XContext₂Step R Γ Δ)
    (hlevels : ∀ p ∈ xDed Δ, maxpar Δ (rc' p.1 p.2) ≤ dedLevel Δ p)
    (havoids : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Δ → SoAvoids rc' Zs) : XPhaseOkBut Δ rc' := by
  cases hstep with
  | @mk Γ₁ Γ₂ τ₀ l r hR d hproper ctx' hpub' hinst' hvars' rcp tv Ys hrules hfresh μ xs
      hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars hmgu
      hμfix =>
    have hYnew' : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
        xIntro (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs} := by
      intro q hq hc
      rcases hc with hc | hc
      · exact hYnew q hq (Or.inl (Or.inl (mem_xVars_of_mem_xIntro hc)))
      · exact hYnew q hq (Or.inl (Or.inr hc))
    have hwf' := xSysWF_context₂ (μ := μ) h.wf hpub' hvars' hfresh hleg hYnew' hYinj hxsnd
      hxsfresh
    exact ⟨hwf', xStrat_context₂ d hYnew' h.strat,
      sep_context₂ d hrules hsupp hxs (fun p hp q hq => (hμimg p hp q hq).1) hμvars hYnew
        hqfresh h.sep,
      xNpsOk_context₂ hunif hsupp hxs h.nps,
      xValsOk_of_step h.vals (XTrans.main (.context₂ hR d hproper ctx' hpub' hinst' hvars' rcp
        Ys hrules hfresh hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo
        hqfresh hμvars hmgu hμfix)),
      hlevels, havoids⟩

/-- **And they are fresh**, which is what the levels and the equations of the system a `Context-1`
step builds are read with. -/
theorem dedVar_block₁_fresh {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀}
    (d : Decomp l) {rcp rcp' : Subst S (Hole S α) α}
    {Ys : (q : Sigma (Hole S α)) → α q.1}
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xIntro (Γ₁ ++ Γ₂)) :
    ∀ jt ∈ d.block₁ (ι := ι) Ys rcp rcp' r, ∀ p : Sigma α,
      XItem.dedVar jt = some p → p ∉ xDed (Γ₁ ++ Γ₂) := by
  intro jt hjt p hp hc
  obtain ⟨q, hq, rfl⟩ := dedVar_of_mem_block₁ d jt hjt p hp
  exact hYnew q (List.mem_append_left _ hq)
    (xBound_subset_xIntro _ (xDed_subset_xBound _ hc))

/-- **The block's own constraints are fresh**, which is what the levels and the equations of the
system a `Context-2` step builds are read with. -/
theorem dedVar_block₂_fresh {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l : Term S α τ₀}
    (d : Decomp l) {ctx' : Term S (Hole S α) τ₀} {rcp : Subst S (Hole S α) α}
    {Ys : (q : Sigma (Hole S α)) → α q.1}
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xIntro (Γ₁ ++ Γ₂)) :
    ∀ jt ∈ d.block₂ (ι := ι) Ys rcp ctx', ∀ p : Sigma α,
      XItem.dedVar jt = some p → p ∉ xDed (Γ₁ ++ Γ₂) := by
  intro jt hjt p hp
  rw [Decomp.block₂] at hjt
  rcases List.mem_append.mp hjt with hj | hj
  · rcases List.mem_append.mp hj with hj | hj
    · rw [Decomp.constraints] at hj
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hj
      obtain rfl : (⟨q.1, Ys q⟩ : Sigma α) = p := by simpa [XItem.dedVar] using hp
      exact fun hc => hYnew q (List.mem_append_left _ hq)
        (xBound_subset_xIntro _ (xDed_subset_xBound _ hc))
    · rw [Decomp.norms] at hj
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hj
      exact absurd hp (by simp [XItem.dedVar])
  · obtain rfl : jt = XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (ctx'.subst rcp) := by
      simpa using hj
    exact absurd hp (by simp [XItem.dedVar])

/-- **And the equations the phase a `Context-2` step opens carries are the ones the system had**,
which is what it reads `Rfun*` over: the step's substitution is first-order, so it leaves them where
they are, and the one it records is not among them. -/
theorem XContext₂Step.eqnsOk {R : Rules S α} {Γ Δ : XSystem S α ι}
    (hstep : XContext₂Step R Γ Δ) (hwf : XSysWF Γ) (htot : XTotStratEqns Γ) :
    XEqnsOk (Γ.filter XItem.isEqn) Δ := by
  cases hstep with
  | @mk Γ₁ Γ₂ τ₀ l r hR d hproper ctx' hpub' hinst' hvars' rcp tv Ys hrules hfresh μ xs
      hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars =>
    have hYnew' : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
        xIntro (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs} := by
      intro q hq hc
      rcases hc with hc | hc
      · exact hYnew q hq (Or.inl (Or.inl (mem_xVars_of_mem_xIntro hc)))
      · exact hYnew q hq (Or.inl (Or.inr hc))
    exact xEqnsOk_context₂ d hwf
      (xSysWF_context₂ (μ := μ) hwf hpub' hvars' hfresh hleg hYnew' hYinj hxsnd hxsfresh)
      (dedVar_block₂_fresh d fun q hq hc => hYnew' q hq (Or.inl hc)) htot

/-- **The equations the phase a `Context-1` step opens carries are the ones the system had.** -/
theorem XContext₁Step.eqnsOk {R : Rules S α} {Γ Δ : XSystem S α ι}
    (hstep : XContext₁Step R Γ Δ) (hwf : XSysWF Γ) (htot : XTotStratEqns Γ) :
    XEqnsOk (Γ.filter XItem.isEqn) Δ := by
  cases hstep with
  | @mk Γ₁ Γ₂ τ₀ l r hR d hproper hr rcp rcp' zc tv Ys hrules hfresh hsame hzpub hzc hzfix
      μ xs hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh
      hμvars =>
    have hrvars : ∀ p ∈ r.varFinset, ∃ q ∈ d.ls, p ∈ (q.2).varFinset := by
      obtain ⟨q, hq, hsub, -⟩ := hr
      exact fun p hp => ⟨q, hq, Term.varFinset_subset_of_mem_subterms hsub hp⟩
    have hYnew' : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
        xIntro (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs} := by
      intro q hq hc
      rcases hc with hc | hc
      · exact hYnew q hq (Or.inl (Or.inl (mem_xVars_of_mem_xIntro hc)))
      · exact hYnew q hq (Or.inl (Or.inr hc))
    exact xEqnsOk_context₁ d hwf
      (xSysWF_context₁ hwf hrvars hsame hfresh (fun q hq => pubClosed_of_pubCst (hzpub q hq))
        hleg hunif hcovls hYnew' hYinj hxsnd hxsfresh)
      (dedVar_block₁_fresh d fun q hq hc => hYnew' q hq (Or.inl hc)) htot

/-- **A pre-resolution step keeps all of it.** `prop:total_strat_regles` is not among the fields any
more, so nothing here reads it: what the step does to the excused form is the dispatch's business,
which knows the record. -/
theorem XPhaseOkBut.step {Γ Δ : XSystem S α ι}
    {rc rc' : Subst S α α} (h : XPhaseOkBut Γ rc) (hstep : XStep Γ (some Δ))
    (hlevels : ∀ p ∈ xDed Δ, maxpar Δ (rc' p.1 p.2) ≤ dedLevel Δ p)
    (havoids : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Δ → SoAvoids rc' Zs) : XPhaseOkBut Δ rc' :=
  ⟨xSysWF_of_step h.wf hstep, xStrat_of_step h.wf h.strat hstep,
    sep_of_step hstep h.sep, xNpsOk_of_step hstep h.nps,
    xValsOk_of_step h.vals (XTrans.pre (R := (∅ : Rules S α)) hstep), hlevels, havoids⟩

variable [Nonempty ι]

/-- **And `prop:total_strat_equations` comes back at the pre-resolved end of the phase it opens**,
the equation it records being totally stratified once the constraints it created are resolved. -/
theorem XContext₂Step.totStratEqns {R : Rules S α} {Γ Δ Θ : XSystem S α ι}
    (hstep : XContext₂Step R Γ Δ) (hwf : XSysWF Γ) (hstrat : XStrat Γ)
    (htot : XTotStratSys Γ) (htote : XTotStratEqns Γ)
    (hrun : XPreStar Δ Θ) (hpre : XPreResolved Θ) : XTotStratEqns Θ := by
  cases hstep with
  | @mk Γ₁ Γ₂ τ₀ l r hR d hproper ctx' hpub' hinst' hvars' rcp tv Ys hrules hfresh μ xs
      hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars =>
    have hYnew' : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
        xIntro (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs} := by
      intro q hq hc
      rcases hc with hc | hc
      · exact hYnew q hq (Or.inl (Or.inl (mem_xVars_of_mem_xIntro hc)))
      · exact hYnew q hq (Or.inl (Or.inr hc))
    have hwf' := xSysWF_context₂ (μ := μ) hwf hpub' hvars' hfresh hleg hYnew' hYinj hxsnd hxsfresh
    exact xTotStratEqns_context₂ d hproper hrules hfresh hunif hvars' hYnew' hwf htot htote hwf'
      (xStrat_context₂ d hYnew' hstrat) hrun hpre

/-- **And so does `prop:total_strat_regles`**, which a `Context-2` step keeps throughout — it
publishes no recipe, so nothing has to be excused of it (`XTotStratBut Δ none`); the statement is
read at the pre-resolved end only because that is where the `Discard` phase that follows wants it.
-/
theorem XContext₂Step.totStratSys {R : Rules S α} {Γ Δ Θ : XSystem S α ι}
    (hstep : XContext₂Step R Γ Δ) (hwf : XSysWF Γ) (hstrat : XStrat Γ)
    (htot : XTotStratSys Γ) (hrun : XPreStar Δ Θ) : XTotStratSys Θ := by
  cases hstep with
  | @mk Γ₁ Γ₂ τ₀ l r hR d hproper ctx' hpub' hinst' hvars' rcp tv Ys hrules hfresh μ xs
      hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars =>
    have hYnew' : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
        xIntro (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs} := by
      intro q hq hc
      rcases hc with hc | hc
      · exact hYnew q hq (Or.inl (Or.inl (mem_xVars_of_mem_xIntro hc)))
      · exact hYnew q hq (Or.inl (Or.inr hc))
    have hwf' := xSysWF_context₂ (μ := μ) hwf hpub' hvars' hfresh hleg hYnew' hYinj hxsnd hxsfresh
    exact xTotStratSys_of_preStar hwf' (xStrat_context₂ d hYnew' hstrat) hrun
      (xTotStratSys_context₂ d hYnew' hwf hwf' htot)

/-! ### What a `Context-1` step hands the phase it opens

The step publishes a rule and records an equation, neither of which is totally stratified yet, so
the phase that follows runs with both **excused** — the rule out of its frame and the equation out
of the list it reads `Rfun*` over. What the step has to supply beyond the invariant is therefore the
excused form of `prop:total_strat_regles` at the recipe it published (`xTotStratBut_context₁`) and
what `cor:appl_relate` says about that recipe (`xPrec_xVnps_context`); both propositions then come
back at the pre-resolved end. -/

/-- **And `prop:total_strat_regles` comes back at the pre-resolved end of the phase it opens**, the
rule it published becoming totally stratified as soon as the constraints it created are resolved —
which is the reason the phase can run with it excused at all. -/
theorem XContext₁Step.totStratSys {R : Rules S α} {Γ Δ Θ : XSystem S α ι}
    (hstep : XContext₁Step R Γ Δ) (hwf : XSysWF Γ) (hstrat : XStrat Γ)
    (htot : XTotStratSys Γ) (hrun : XPreStar Δ Θ) (hpre : XPreResolved Θ) :
    XTotStratSys Θ := by
  cases hstep with
  | @mk Γ₁ Γ₂ τ₀ l r hR d hproper hr rcp rcp' zc tv Ys hrules hfresh hsame hzpub hzc hzfix
      μ xs hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh
      hμvars =>
    have hrvars : ∀ p ∈ r.varFinset, ∃ q ∈ d.ls, p ∈ (q.2).varFinset := by
      obtain ⟨q, hq, hsub, -⟩ := hr
      exact fun p hp => ⟨q, hq, Term.varFinset_subset_of_mem_subterms hsub hp⟩
    have hYnew' : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
        xIntro (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs} := by
      intro q hq hc
      rcases hc with hc | hc
      · exact hYnew q hq (Or.inl (Or.inl (mem_xVars_of_mem_xIntro hc)))
      · exact hYnew q hq (Or.inl (Or.inr hc))
    have hwf' := xSysWF_context₁ hwf hrvars hsame hfresh
      (fun q hq => pubClosed_of_pubCst (hzpub q hq)) hleg hunif hcovls hYnew' hYinj
      hxsnd hxsfresh
    refine xTotStratSys_context₁ d hproper hrules hsame hfresh
      (fun q hq => varFinset_eq_empty_of_eq_cstTerm (hzpub q hq).2)
      hunif hYnew' hwf htot hwf' ?_ hrun hpre
    refine xStrat_context₁ d hproper ?_ hrules hsame hunif hYnew' hstrat
    obtain ⟨q, hq, hsub, -⟩ := hr
    exact ⟨q, hq, hsub⟩

/-- **And so does `prop:total_strat_equations`**, the equation it records between the two readings
of its decomposition. -/
theorem XContext₁Step.totStratEqns {R : Rules S α} {Γ Δ Θ : XSystem S α ι}
    (hstep : XContext₁Step R Γ Δ) (hwf : XSysWF Γ) (hstrat : XStrat Γ)
    (htot : XTotStratSys Γ) (htote : XTotStratEqns Γ)
    (hrun : XPreStar Δ Θ) (hpre : XPreResolved Θ) : XTotStratEqns Θ := by
  cases hstep with
  | @mk Γ₁ Γ₂ τ₀ l r hR d hproper hr rcp rcp' zc tv Ys hrules hfresh hsame hzpub hzc hzfix
      μ xs hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh
      hμvars =>
    have hrvars : ∀ p ∈ r.varFinset, ∃ q ∈ d.ls, p ∈ (q.2).varFinset := by
      obtain ⟨q, hq, hsub, -⟩ := hr
      exact fun p hp => ⟨q, hq, Term.varFinset_subset_of_mem_subterms hsub hp⟩
    have hYnew' : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
        xIntro (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs} := by
      intro q hq hc
      rcases hc with hc | hc
      · exact hYnew q hq (Or.inl (Or.inl (mem_xVars_of_mem_xIntro hc)))
      · exact hYnew q hq (Or.inl (Or.inr hc))
    have hwf' := xSysWF_context₁ hwf hrvars hsame hfresh
      (fun q hq => pubClosed_of_pubCst (hzpub q hq)) hleg hunif hcovls hYnew' hYinj
      hxsnd hxsfresh
    refine xTotStratEqns_context₁ d hproper hrules hsame hfresh
      (fun q hq => varFinset_eq_empty_of_eq_cstTerm (hzpub q hq).2)
      hunif hYnew' hwf htot htote hwf' ?_ hrun hpre
    refine xStrat_context₁ d hproper ?_ hrules hsame hunif hYnew' hstrat
    obtain ⟨q, hq, hsub, -⟩ := hr
    exact ⟨q, hq, hsub⟩

/-- **And with `prop:total_strat_regles` and `prop:total_strat_equations` it keeps those too**,
which is the form a phase opened by a rule that publishes no recipe and records no equation uses. -/
theorem XPhaseOk.step {Γ Δ : XSystem S α ι}
    {rc rc' : Subst S α α} (h : XPhaseOk Γ rc) (hstep : XStep Γ (some Δ))
    (hlevels : ∀ p ∈ xDed Δ, maxpar Δ (rc' p.1 p.2) ≤ dedLevel Δ p)
    (havoids : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Δ → SoAvoids rc' Zs) : XPhaseOk Δ rc' :=
  ⟨h.toXPhaseOkBut.step hstep hlevels havoids,
    xTotStratSys_of_step h.wf (xSysWF_of_step h.wf hstep) h.strat hstep h.tot,
    xTotStratEqns_of_step h.wf h.strat hstep h.toteqn⟩

end Invariant

section PreData

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **A pre-resolution step, with everything it has to carry.** This is the dispatch of the three
lemmas read at the invariant, at the class and at the equations: the step keeps the invariant
(`XPhaseOkBut.step`), carries the equations to their own image — the system's own and still totally
stratified — the quadruples at the class stay empty, and the class still holds of what the step
leaves not pre-resolved (`SubClosed.valsIn`). The readings the thesis uses are the classes of
`SubClosed`, so this one statement runs the pre-resolution phase of all three cases of
`lem:comp_prio`. -/
theorem exists_pre_step_of_preData (i₀ : ι) {P : SVal S α ι → Prop} {k : ℕ} {b : Prop}
    (hP : SubClosed i₀ P) {Γ : XSystem S α ι} (hinv : XPhaseOkBut Γ rc) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) (hdata : XPreRun P k Γ rc lv b)
    (hres : ¬ XPreResolved Γ)
    {QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop}
    {Cov : XSystem S α ι → XSystem S α ι → Prop}
    (hspec : PreCovSpec Γ lv QP Cov) :
    ∃ (Δ : XSystem S α ι) (rc' : Subst S α α), XStep Γ (some Δ) ∧ Cov Γ Δ ∧
      XPhaseOkBut Δ rc' ∧
      RcOk rc' Δ ∧ XSatBy E R false rc' lv Δ ∧ XPreRun P k Δ rc' lv b ∧
      (b → MeasLe R (measOf R rc' lv Δ) (measOf R rc lv Γ) ∧
        rFun Δ rc' lv ≤ rFun Γ rc lv) ∧
      MultiLe R (tMulti R lv Δ) (tMulti R lv Γ) ∧ XLinkStep rc Γ rc' Δ := by
  obtain ⟨Ψ, exc, hdata, hb⟩ := hdata
  -- the restricted derivations the dispatch inverts: `cor:appl_relate`'s third conclusion, read
  -- with the published recipe excluded where there is one
  have hdedF : ∀ (υ : S.Srt) (Y : α υ) (u : Val S α ι υ), XItem.ded Y u ∈ Γ →
      (⟨υ, u⟩ : XVal S α ι) ∈ xNps Γ →
      ∃ (N : Term S α υ) (w : Val S α ι υ), N.subst rc = rc υ Y ∧
        Val.isubst lv w = Val.isubst lv u ∧ XDed (xFactsAway Γ k exc) N w := by
    cases exc with
    | none =>
      exact fun υ Y u hit hnps => exists_xDed_restricted
        (xTotStratSys_of_but_none hinv.wf hdata.tot) hrc hsat hinv.levels hit
        (hdata.arity ⟨υ, Y⟩ (mem_xVnps.mpr ⟨u, hit, Or.inl hnps⟩))
    | some _ =>
      exact exists_dedF_of_xVnps hinv.wf hdata.tot hrc hsat hinv.levels hdata.away hdata.arity
  obtain ⟨Δ, rc', hstep, hcov, hrc', hsat', hmeas, ht, hlevels, havoids, ⟨μ, hvals, hlv⟩,
      hlink, Ψ', exc', heqn', hbut', haway', hnone', htr⟩ :=
    exists_pre_step_of_not_preResolved i₀ hinv.wf hinv.strat hdata.tot hdata.away hdata.eqns
      hrc hsat hinv.sep hinv.levels hinv.avoids (P := P) (k := k) hP.arg (hdata.empty hres)
      hdata.nps hdedF hres hspec
  exact ⟨Δ, rc', hstep, hcov, hinv.step hstep hlevels havoids, hrc', hsat',
    ⟨Ψ', exc', ⟨heqn', hbut', haway',
      dedLevel_le_of_step hinv.wf (xSysWF_of_step hinv.wf hstep) hinv.strat hstep hdata.arity,
      fun _ q hq => htr q.1 q.2 (hdata.empty hres q hq),
      hP.valsIn hlv hvals hdata.nps⟩, fun hb' => hnone' (hb hb')⟩,
    fun hb' => hmeas (hb hb'), ht, hlink⟩

end PreData

section DiscardStep

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **Any `Discard` step keeps the solution and the measure**: the step's three premises at a
position (`XDiscardable`), plus `comp_discard`'s side condition that the removed recipe, if a
variable, is not one the replacing recipe mentions — vacuous for a recipe that is not a variable.
The construction asks for one fresh variable, and the invariant travels by `XPhaseOk.discard`. -/
theorem exists_step_discard (i₀ : ι) {Γ Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt}
    {M₀ N : Term S α τ₀} {t₀ : Val S α ι τ₀} (hdec : Γ = Γ₁ ++ XItem.know M₀ t₀ :: Γ₂)
    (hinv : XPhaseOk Γ rc) (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    (hN : XDiscardable Γ₁ M₀ t₀ Γ₂ N)
    (hM₀ : ∀ y : α τ₀, M₀ = Term.var y → (⟨τ₀, y⟩ : Sigma α) ∉ N.varFinset) :
    ∃ rc' : Subst S α α, XPhaseOk (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) rc' ∧
      RcOk rc' (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) ∧
      XSatBy E R false rc' lv (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) ∧
      MeasLe R (measOf R rc' lv (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂)) (measOf R rc lv Γ) ∧
      rFun (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) rc' lv ≤ rFun Γ rc lv ∧
      MultiLe R (tMulti R lv (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂)) (tMulti R lv Γ) ∧
      XLinkStep rc Γ rc' (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) ∧
      ∀ (k : ℕ) (Ψ : XSystem S α ι),
        (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
          (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ → (XItem.eqn Zs A B : XItem S α ι) ∈ Γ) →
        ∀ (υ : S.Srt) (u : Val S α ι υ), rStar Γ rc lv (xFactsBelow Γ k) Ψ u = ∅ →
          rStar (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) rc' lv
            (xFactsBelow (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) k)
            ((Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂).filter XItem.isEqn) u = ∅ := by
  subst hdec
  obtain ⟨hded, hopen, hprec⟩ := hN
  -- the construction asks for one fresh variable
  obtain ⟨X₀, hX₀⟩ := exists_fresh_sigma (xVars_finite (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂)) τ₀
  obtain ⟨-, rc', hrc', hsat', hle, hr, hmaxpar, havoid', hlink, htr⟩ :=
    comp_discard (X₀ := X₀) hinv.wf hinv.strat hrc hX₀ hopen hprec hM₀ hded hinv.avoids
      (rFinite_all i₀ _ rc lv) (fun rc'' => rFinite_all i₀ _ rc'' lv) hsat
  exact ⟨rc', hinv.discard hded hopen hprec hmaxpar havoid', hrc', hsat', hle, hr,
    MultiLe.of_le tMulti_le_discard, hlink,
    fun k Ψ hΨ υ u hu => Set.subset_eq_empty (htr k Ψ hΨ υ u) (by rw [hu, Set.image_empty])⟩

end DiscardStep

section PrioStep

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **A rule whose value is a variable is one `Discard` removes**, keeping the solution and the
measure: the data of `exists_discard_data` is what the step reads. With the dispatch of the three
pre-resolution rules this is the whole priority phase's step. -/
theorem exists_prio_step_discard (i₀ : ι) {Γ Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt}
    {M₀ : Term S α τ₀} {x₀ : α τ₀}
    (hdec : Γ = Γ₁ ++ XItem.know M₀ (fun _ => Term.var x₀) :: Γ₂)
    (hinv : XPhaseOk Γ rc) (hpre : XPreResolved Γ) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) :
    ∃ (Δ : XSystem S α ι) (rc' : Subst S α α), XDiscardStep Γ Δ ∧ XPhaseOk Δ rc' ∧
      RcOk rc' Δ ∧ XSatBy E R false rc' lv Δ ∧
      MeasLe R (measOf R rc' lv Δ) (measOf R rc lv Γ) ∧
      rFun Δ rc' lv ≤ rFun Γ rc lv ∧ MultiLe R (tMulti R lv Δ) (tMulti R lv Γ) ∧
      XLinkStep rc Γ rc' Δ ∧
      ∀ (k : ℕ) (Ψ : XSystem S α ι),
        (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
          (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ → (XItem.eqn Zs A B : XItem S α ι) ∈ Γ) →
        ∀ (υ : S.Srt) (u : Val S α ι υ), rStar Γ rc lv (xFactsBelow Γ k) Ψ u = ∅ →
          rStar Δ rc' lv (xFactsBelow Δ k) (Δ.filter XItem.isEqn) u = ∅ := by
  obtain ⟨X, hX, hN, hprec, hM₀⟩ := exists_discard_data hdec hinv.wf hinv.strat hpre
  -- the constraint is the fact the step reads
  have hded : XDed (xFactsSyn (Γ₁ ++ Γ₂)) (Term.var X : Term S α τ₀)
      (fun _ => Term.var x₀ : Val S α ι τ₀) :=
    .fact (mem_xFactsSyn_iff.mpr (Or.inr ⟨X, rfl, List.mem_append_left _ hX⟩))
  obtain ⟨rc', hinv', hrc', hsat', hle, hr, ht, hlink, htr⟩ :=
    exists_step_discard i₀ hdec hinv hrc hsat ⟨hded, hN, hdec ▸ hprec⟩ hM₀
  exact ⟨_, rc', hdec ▸ XDiscardStep.mk hded hN (hdec ▸ hprec), hinv', hrc', hsat', hle, hr, ht,
    hlink, htr⟩

end PrioStep

section DiscardPhase

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **A `Discard` step drops the number of environment rules**, which is how §4.1.3 reads its
termination. -/
theorem xKnowSize_of_xDiscardStep {Γ Δ : XSystem S α ι} (h : XDiscardStep Γ Δ) :
    xKnowSize Δ < xKnowSize Γ := by
  cases h with
  | mk hded hN hprec => exact xKnowSize_discard

end DiscardPhase

section PrioResolved

variable [Kinds S] [DecidableEq (Sigma α)] [Nonempty ι] {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **A pre-resolved system carries the phase's data for free**: it leaves nothing not pre-resolved,
so every condition the data asks of the class is vacuous, the equations are its own and nothing is
excused. This is the observation the `Discard` phase makes at each of its steps. -/
theorem xPreRun_of_preResolved {P : SVal S α ι → Prop} {k : ℕ} {b : Prop} {Δ : XSystem S α ι}
    {rc : Subst S α α} (hinv : XPhaseOk Δ rc) (hpre : XPreResolved Δ) :
    XPreRun P k Δ rc lv b := by
  have hnps : xNps Δ = ∅ := xNps_eq_empty_of_preResolved hpre
  refine ⟨Δ.filter XItem.isEqn, none, ⟨xEqnsOk_self hinv.toteqn, hinv.tot.but,
    by simp [XAwayOk], ?_, fun hc => absurd hpre hc, ?_⟩, fun _ => rfl⟩
  · intro p hp
    obtain ⟨t, -, hc | ⟨x, -, q, hq, -⟩⟩ := mem_xVnps.mp hp
    · rw [hnps] at hc
      exact absurd hc (Set.notMem_empty _)
    · rw [hnps] at hq
      exact absurd hq (Set.notMem_empty _)
  · intro q hq
    rw [hnps] at hq
    exact absurd hq (Set.notMem_empty _)

variable [Fintype ι] [Subsingleton ι] [∀ τ : S.Srt, Infinite (α τ)] {E R : Rules S α}
  {rc : Subst S α α}

/-- **Saturated for the priority rules** (§4.4): pre-resolved, and no environment rule the procedure
has published asks for a bare variable — `lem:comp_prio`'s property (a). The second condition is
what `Discard` is for, and what the phase delivers by running it to exhaustion. -/
structure XPrioResolved (Γ : XSystem S α ι) : Prop where
  /-- No pre-resolution rule applies. -/
  pre : XPreResolved Γ
  /-- And no published rule has a variable for its value. -/
  rules : ∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), XItem.know M t ∈ Γ →
    ∀ y : α τ, t ≠ fun _ => Term.var y

/-- **The `Discard` phase**: from a pre-resolved satisfied system, a run of `Discard` steps to one
where no published rule asks for a bare variable — `lem:comp_prio`'s property (a) — keeping the
solution, the invariant, the class and the measure in both its readings. The induction is on the
number of environment rules, §4.1.3's own line for the rule, and pre-resolvedness survives
(`xPreResolved_discard`), so the phase this follows is not undone — which is also why the class
costs nothing here: a pre-resolved system leaves nothing not pre-resolved
(`xPreRun_of_preResolved`). -/
theorem exists_discarded_of_preData (i₀ : ι) {P : SVal S α ι → Prop} {k : ℕ} {b : Prop}
    (Γ : XSystem S α ι) (rc : Subst S α α) (hinv : XPhaseOk Γ rc) (hpre : XPreResolved Γ)
    (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) (hdata : XPreRun P k Γ rc lv b) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α), XDiscardStar Γ Λ ∧ XPrioResolved Λ ∧
      XPhaseOk Λ rc' ∧ RcOk rc' Λ ∧ XSatBy E R false rc' lv Λ ∧ XPreRun P k Λ rc' lv b ∧
      MeasLe R (measOf R rc' lv Λ) (measOf R rc lv Γ) ∧ rFun Λ rc' lv ≤ rFun Γ rc lv ∧
      MultiLe R (tMulti R lv Λ) (tMulti R lv Γ) ∧ XLinkStep rc Γ rc' Λ := by
  refine (InvImage.wf (xKnowSize (S := S) (α := α) (ι := ι)) wellFounded_lt).induction
    (C := fun Θ => ∀ rc₀ : Subst S α α, XPhaseOk Θ rc₀ → XPreResolved Θ → RcOk rc₀ Θ →
      XSatBy E R false rc₀ lv Θ → XPreRun P k Θ rc₀ lv b →
      ∃ (Λ : XSystem S α ι) (rc' : Subst S α α), XDiscardStar Θ Λ ∧ XPrioResolved Λ ∧
        XPhaseOk Λ rc' ∧ RcOk rc' Λ ∧ XSatBy E R false rc' lv Λ ∧ XPreRun P k Λ rc' lv b ∧
        MeasLe R (measOf R rc' lv Λ) (measOf R rc₀ lv Θ) ∧ rFun Λ rc' lv ≤ rFun Θ rc₀ lv ∧
        MultiLe R (tMulti R lv Λ) (tMulti R lv Θ) ∧ XLinkStep rc₀ Θ rc' Λ)
    Γ ?_ rc hinv hpre hrc hsat hdata
  intro Θ ih rc₀ hinvΘ hpreΘ hrcΘ hsatΘ hdataΘ
  by_cases hres : XPrioResolved Θ
  · exact ⟨Θ, rc₀, .refl Θ, hres, hinvΘ, hrcΘ, hsatΘ, hdataΘ, MeasLe.refl _, le_refl _,
      MultiLe.refl, XLinkStep.refl _ _⟩
  -- a published rule asks for a variable, so `Discard` reads it
  obtain ⟨τ₀, M₀, t₀, hit, x₀, rfl⟩ :
      ∃ (τ₀ : S.Srt) (M₀ : Term S α τ₀) (t₀ : Val S α ι τ₀), XItem.know M₀ t₀ ∈ Θ ∧
        ∃ y : α τ₀, t₀ = fun _ => Term.var y := by
    by_contra hc
    exact hres ⟨hpreΘ, fun τ M t hit y hy => hc ⟨τ, M, t, hit, y, hy⟩⟩
  obtain ⟨Γ₁, Γ₂, hdec⟩ := List.append_of_mem hit
  obtain ⟨Δ, rc₁, hstep, hinvΔ, hrcΔ, hsatΔ, hleΔ, hrΔ, htΔ, hlinkΔ, htrΔ⟩ :=
    exists_prio_step_discard i₀ hdec hinvΘ hpreΘ hrcΘ hsatΘ
  have hpreΔ : XPreResolved Δ := xPreResolved_discard hstep hpreΘ
  obtain ⟨Λ, rc₂, hrun, hresΛ, hinvΛ, hrcΛ, hsatΛ, hdataΛ, hleΛ, hrΛ, htΛ, hlinkΛ⟩ :=
    ih Δ (xKnowSize_of_xDiscardStep hstep) rc₁ hinvΔ hpreΔ hrcΔ hsatΔ
      (xPreRun_of_preResolved hinvΔ hpreΔ)
  exact ⟨Λ, rc₂, XDiscardStar.head hstep hrun, hresΛ, hinvΛ, hrcΛ, hsatΛ, hdataΛ,
    MeasLe.trans hleΛ hleΔ, le_trans hrΛ hrΔ, MultiLe.trans htΛ htΔ, hlinkΔ.trans hlinkΛ⟩

/-- **The `Discard` phase respecting clause (3) at a cut**: if the rule standing at the cut has a
non-variable recipe and can be removed, it is removed first — by `exists_step_discard`, the side
condition being vacuous — and the phase runs from there; otherwise the phase is the one above. The
run comes out as an `XPolicyRun`, which is what a standard derivation's `Context-1` phase records,
and the invariant, the class, the solution and the measure travel as before. -/
theorem exists_discarded_policy (i₀ : ι) {P : SVal S α ι → Prop} {k : ℕ} {b : Prop} (kc : ℕ)
    (Γ : XSystem S α ι) (rc : Subst S α α) (hinv : XPhaseOk Γ rc) (hpre : XPreResolved Γ)
    (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ) (hdata : XPreRun P k Γ rc lv b) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α), XPolicyRun kc Γ Λ ∧ XPrioResolved Λ ∧
      XPhaseOk Λ rc' ∧ RcOk rc' Λ ∧ XSatBy E R false rc' lv Λ ∧ XPreRun P k Λ rc' lv b ∧
      MeasLe R (measOf R rc' lv Λ) (measOf R rc lv Γ) ∧ rFun Λ rc' lv ≤ rFun Γ rc lv ∧
      MultiLe R (tMulti R lv Λ) (tMulti R lv Γ) ∧ XLinkStep rc Γ rc' Λ := by
  classical
  by_cases hcut : ∃ (Λ₁ Λ₂ : XSystem S α ι) (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ)
      (N : Term S α τ), Γ = Λ₁ ++ XItem.know M t :: Λ₂ ∧ (xFrameList Λ₁).length = kc ∧
        (∀ y : α τ, M ≠ Term.var y) ∧ XDiscardable Λ₁ M t Λ₂ N
  · obtain ⟨Λ₁, Λ₂, τ, M, t, N, hdec, hlen, hnv, hN⟩ := hcut
    obtain ⟨rc₁, hinv₁, hrc₁, hsat₁, hle₁, hr₁, ht₁, hlink₁, -⟩ :=
      exists_step_discard i₀ hdec hinv hrc hsat hN fun y hy => absurd hy (hnv y)
    have hpre₁ : XPreResolved (Λ₁ ++ XItem.eqn [] N M :: Λ₂) :=
      xPreResolved_discard (hdec ▸ hN.toStep) hpre
    obtain ⟨Λ, rc₂, hrun, hres, hinv₂, hrc₂, hsat₂, hdata₂, hle₂, hr₂, ht₂, hlink₂⟩ :=
      exists_discarded_of_preData i₀ _ rc₁ hinv₁ hpre₁ hrc₁ hsat₁
        (xPreRun_of_preResolved hinv₁ hpre₁)
    exact ⟨Λ, rc₂, xPolicyRun_of_step hdec hlen hN hrun, hres, hinv₂, hrc₂, hsat₂, hdata₂,
      MeasLe.trans hle₂ hle₁, le_trans hr₂ hr₁, MultiLe.trans ht₂ ht₁, hlink₁.trans hlink₂⟩
  · obtain ⟨Λ, rc', hrun, hres, hinv', hrc', hsat', hdata', hle, hr, ht, hlink⟩ :=
      exists_discarded_of_preData i₀ Γ rc hinv hpre hrc hsat hdata
    exact ⟨Λ, rc', xPolicyRun_of_not hcut hrun, hres, hinv', hrc', hsat', hdata', hle, hr, ht,
      hlink⟩

/-- **The same phase at a system that is already pre-resolved**, which is the one the thesis opens
a derivation with: "étant donné un système initial (et donc pré-résolu) `Σ₀`, la seule règle
prioritaire pouvant s'appliquer est `Discard`" (`procedure.tex:5913`). No class has to be supplied:
a pre-resolved system leaves nothing not pre-resolved, so every condition the run's data asks of
one is vacuous — which is the same observation the induction above makes at each of its steps. -/
theorem exists_discarded_of_preResolved (i₀ : ι) (Γ : XSystem S α ι) (rc : Subst S α α)
    (hinv : XPhaseOk Γ rc) (hpre : XPreResolved Γ) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α), XDiscardStar Γ Λ ∧ XPrioResolved Λ ∧
      XPhaseOk Λ rc' ∧ RcOk rc' Λ ∧ XSatBy E R false rc' lv Λ ∧
      MeasLe R (measOf R rc' lv Λ) (measOf R rc lv Γ) ∧ XLinkStep rc Γ rc' Λ := by
  obtain ⟨Λ, rc', hrun, hres, hinvΛ, hrcΛ, hsatΛ, -, hle, -, -, hlink⟩ :=
    exists_discarded_of_preData i₀ Γ rc hinv hpre hrc hsat
      (xPreRun_of_preResolved (P := fun _ => True) (k := 0) (b := True) hinv hpre)
  exact ⟨Λ, rc', hrun, hres, hinvΛ, hrcΛ, hsatΛ, hle, hlink⟩

end PrioResolved

section Phase

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] [Nonempty ι] {E R : Rules S α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The pre-resolution phase.** From a step for every system that is not pre-resolved — the
dispatch of the three lemmas — a run to a pre-resolved system, with a solution and neither reading
of the measure raised. The assignment of values does not move: none of the three rules touches
it. -/
theorem exists_preResolved_of_steps {Inv : XSystem S α ι → Subst S α α → Prop} {b : Prop}
    {Run Cov : XSystem S α ι → XSystem S α ι → Prop}
    (hrefl : ∀ Θ : XSystem S α ι, Run Θ Θ)
    (hhead : ∀ {Θ Δ Λ : XSystem S α ι}, XStep Θ (some Δ) → Cov Θ Δ → Run Δ Λ → Run Θ Λ)
    (hstep : ∀ (Γ : XSystem S α ι) (rc : Subst S α α), Inv Γ rc → RcOk rc Γ →
      XSatBy E R false rc lv Γ → ¬ XPreResolved Γ →
      ∃ (Δ : XSystem S α ι) (rc' : Subst S α α), XStep Γ (some Δ) ∧ Cov Γ Δ ∧ Inv Δ rc' ∧
        RcOk rc' Δ ∧ XSatBy E R false rc' lv Δ ∧
        (b → MeasLe R (measOf R rc' lv Δ) (measOf R rc lv Γ) ∧
          rFun Δ rc' lv ≤ rFun Γ rc lv) ∧ MultiLe R (tMulti R lv Δ) (tMulti R lv Γ) ∧
        XLinkStep rc Γ rc' Δ)
    (Γ : XSystem S α ι) (rc : Subst S α α) (hinv : Inv Γ rc) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α), XPreStar Γ Λ ∧ Run Γ Λ ∧ XPreResolved Λ ∧
      Inv Λ rc' ∧ RcOk rc' Λ ∧ XSatBy E R false rc' lv Λ ∧
      (b → MeasLe R (measOf R rc' lv Λ) (measOf R rc lv Γ) ∧
        rFun Λ rc' lv ≤ rFun Γ rc lv) ∧ MultiLe R (tMulti R lv Λ) (tMulti R lv Γ) ∧
      XLinkStep rc Γ rc' Λ := by
  refine wellFounded_preMeas.induction
    (C := fun Θ => ∀ rc₀ : Subst S α α, Inv Θ rc₀ → RcOk rc₀ Θ → XSatBy E R false rc₀ lv Θ →
      ∃ (Λ : XSystem S α ι) (rc' : Subst S α α), XPreStar Θ Λ ∧ Run Θ Λ ∧ XPreResolved Λ ∧
        Inv Λ rc' ∧ RcOk rc' Λ ∧ XSatBy E R false rc' lv Λ ∧
        (b → MeasLe R (measOf R rc' lv Λ) (measOf R rc₀ lv Θ) ∧
          rFun Λ rc' lv ≤ rFun Θ rc₀ lv) ∧ MultiLe R (tMulti R lv Λ) (tMulti R lv Θ) ∧
        XLinkStep rc₀ Θ rc' Λ)
    Γ ?_ rc hinv hrc hsat
  intro Θ ih rc₀ hinvΘ hrcΘ hsatΘ
  by_cases hpre : XPreResolved Θ
  · exact ⟨Θ, rc₀, .refl Θ, hrefl Θ, hpre, hinvΘ, hrcΘ, hsatΘ,
      fun _ => ⟨MeasLe.refl _, le_refl _⟩, MultiLe.refl, XLinkStep.refl _ _⟩
  obtain ⟨Δ, rc₁, hstepΔ, hcovΔ, hinvΔ, hrcΔ, hsatΔ, hmeasΔ, htΔ, hlinkΔ⟩ :=
    hstep Θ rc₀ hinvΘ hrcΘ hsatΘ hpre
  obtain ⟨Λ, rc₂, hrun, hrunc, hpreΛ, hinvΛ, hrcΛ, hsatΛ, hmeasΛ, htΛ, hlinkΛ⟩ :=
    ih Δ (preMeas_lt_of_xStep hstepΔ) rc₁ hinvΔ hrcΔ hsatΔ
  exact ⟨Λ, rc₂, XPreStar.head hstepΔ hrun, hhead hstepΔ hcovΔ hrunc, hpreΛ, hinvΛ, hrcΛ, hsatΛ,
    fun hb => ⟨MeasLe.trans (hmeasΛ hb).1 (hmeasΔ hb).1,
      le_trans (hmeasΛ hb).2 (hmeasΔ hb).2⟩, MultiLe.trans htΛ htΔ, hlinkΔ.trans hlinkΛ⟩

/-- **The pre-resolution phase, with nothing left as a hypothesis but the solution**: a satisfied
system carrying the invariant, the class and the equations reaches a pre-resolved one by a run of
the pre-resolution rules, keeping a solution, all three, and the measure in both its readings. This
is `lem:comp_prio`'s second half, discharged — and discharged for all three of its cases at once,
the class and the equations being the only things that separate them.

`prop:total_strat_equations` is *not* carried: the phase a `Relate` or a `Context` step opens
cannot, and what the equations it carries give instead is exactly what `Coalesce` reads. -/
theorem exists_preResolved_of_preData [Subsingleton ι] [∀ τ : S.Srt, Infinite (α τ)] (i₀ : ι)
    {P : SVal S α ι → Prop} {k : ℕ} {b : Prop} (hP : SubClosed i₀ P) (Γ : XSystem S α ι)
    (rc : Subst S α α)
    (hinv : XPhaseOkBut Γ rc) (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    (hdata : XPreRun P k Γ rc lv b)
    {QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop}
    {Run Cov : XSystem S α ι → XSystem S α ι → Prop}
    (hrefl : ∀ Θ : XSystem S α ι, Run Θ Θ)
    (hhead : ∀ {Θ Δ Λ : XSystem S α ι}, XStep Θ (some Δ) → Cov Θ Δ → Run Δ Λ → Run Θ Λ)
    (hspec : ∀ Θ : XSystem S α ι, PreCovSpec Θ lv QP Cov) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α), XPreStar Γ Λ ∧ Run Γ Λ ∧ XPreResolved Λ ∧
      XPhaseOkBut Λ rc' ∧ RcOk rc' Λ ∧ XSatBy E R false rc' lv Λ ∧ XPreRun P k Λ rc' lv b ∧
      (b → MeasLe R (measOf R rc' lv Λ) (measOf R rc lv Γ) ∧
        rFun Λ rc' lv ≤ rFun Γ rc lv) ∧ MultiLe R (tMulti R lv Λ) (tMulti R lv Γ) ∧
      XLinkStep rc Γ rc' Λ := by
  obtain ⟨Λ, rc', hrun, hrunc, hpreΛ, ⟨hokΛ, hdataΛ⟩, hrcΛ, hsatΛ, hmeas, ht, hlink⟩ :=
    exists_preResolved_of_steps (b := b)
      (Inv := fun Θ rc₀ => XPhaseOkBut Θ rc₀ ∧ XPreRun P k Θ rc₀ lv b)
      hrefl hhead
      (fun Θ rc₀ h hrcΘ hsatΘ hpre => by
        obtain ⟨Δ, rc₁, hstepΔ, hcovΔ, hokΔ, hrcΔ, hsatΔ, hdataΔ, hmeasΔ, htΔ, hlinkΔ⟩ :=
          exists_pre_step_of_preData i₀ hP h.1 hrcΘ hsatΘ h.2 hpre (hspec Θ)
        exact ⟨Δ, rc₁, hstepΔ, hcovΔ, ⟨hokΔ, hdataΔ⟩, hrcΔ, hsatΔ, hmeasΔ, htΔ, hlinkΔ⟩)
      Γ rc ⟨hinv, hdata⟩ hrc hsat
  exact ⟨Λ, rc', hrun, hrunc, hpreΛ, hokΛ, hrcΛ, hsatΛ, hdataΛ, hmeas, ht, hlink⟩

end Phase

section Seq

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {E R : Rules S α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The priority phase of a standard derivation, as the thesis runs it**: the pre-resolution rules
to saturation, and then `Discard` to exhaustion. What comes out is saturated for all four priority
rules — pre-resolved *and* with no published rule asking for a bare variable, which is
`lem:comp_prio`'s property (a) — with the solution, the invariant, the class and the measure in both
its readings.

Running them in this order is what keeps `cor:appl_relate` to `cor:appl_narrowing` applicable: they
are stated for runs of the three, `Discard` removing a rule and so breaking the transfer they rest
on. -/
theorem exists_prioResolved_seq_of_preData (i₀ : ι) {P : SVal S α ι → Prop} {k : ℕ} {b : Prop}
    (hP : SubClosed i₀ P) (Γ : XSystem S α ι) (rc : Subst S α α) (hinv : XPhaseOkBut Γ rc)
    (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ) (hdata : XPreRun P k Γ rc lv b)
    (htotsys : ∀ Λ₁ : XSystem S α ι, XPreStar Γ Λ₁ → XPreResolved Λ₁ → XTotStratSys Λ₁)
    (htoteqn : ∀ Λ₁ : XSystem S α ι, XPreStar Γ Λ₁ → XPreResolved Λ₁ → XTotStratEqns Λ₁)
    {QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop}
    {Run Cov : XSystem S α ι → XSystem S α ι → Prop}
    (hrefl : ∀ Θ : XSystem S α ι, Run Θ Θ)
    (hhead : ∀ {Θ Δ Λ : XSystem S α ι}, XStep Θ (some Δ) → Cov Θ Δ → Run Δ Λ → Run Θ Λ)
    (hspec : ∀ Θ : XSystem S α ι, PreCovSpec Θ lv QP Cov) :
    ∃ (Λ₁ Λ : XSystem S α ι) (rc' : Subst S α α), XPreStar Γ Λ₁ ∧ Run Γ Λ₁ ∧ XPreResolved Λ₁ ∧
      XDiscardStar Λ₁ Λ ∧ XPrioResolved Λ ∧ XPhaseOk Λ rc' ∧ RcOk rc' Λ ∧
      XSatBy E R false rc' lv Λ ∧ XPreRun P k Λ rc' lv b ∧
      (b → MeasLe R (measOf R rc' lv Λ) (measOf R rc lv Γ) ∧
        rFun Λ rc' lv ≤ rFun Γ rc lv) ∧ MultiLe R (tMulti R lv Λ) (tMulti R lv Γ) ∧
      XLinkStep rc Γ rc' Λ := by
  obtain ⟨Λ₁, rc₁, hrun, hrunc, hpre₁, hinv₁, hrc₁, hsat₁, hdata₁, hmeas₁, ht₁, hlink₁⟩ :=
    exists_preResolved_of_preData i₀ hP Γ rc hinv hrc hsat hdata hrefl hhead hspec
  obtain ⟨Λ, rc₂, hdisc, hres, hinv₂, hrc₂, hsat₂, hdata₂, hle₂, hr₂, ht₂, hlink₂⟩ :=
    exists_discarded_of_preData i₀ Λ₁ rc₁
      ⟨hinv₁, htotsys Λ₁ hrun hpre₁, htoteqn Λ₁ hrun hpre₁⟩ hpre₁ hrc₁ hsat₁ hdata₁
  exact ⟨Λ₁, Λ, rc₂, hrun, hrunc, hpre₁, hdisc, hres, hinv₂, hrc₂, hsat₂, hdata₂,
    fun hb => ⟨MeasLe.trans hle₂ (hmeas₁ hb).1, le_trans hr₂ (hmeas₁ hb).2⟩,
    MultiLe.trans ht₂ ht₁, hlink₁.trans hlink₂⟩

/-- **The same, with the `Discard` phase respecting clause (3) at a cut** — the priority phase a
`Context-1` step opens, the cut being the one the step inserted its block at. -/
theorem exists_prioResolved_seq_policy (i₀ : ι) {P : SVal S α ι → Prop} {k : ℕ} {b : Prop}
    (kc : ℕ) (hP : SubClosed i₀ P) (Γ : XSystem S α ι) (rc : Subst S α α)
    (hinv : XPhaseOkBut Γ rc) (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    (hdata : XPreRun P k Γ rc lv b)
    (htotsys : ∀ Λ₁ : XSystem S α ι, XPreStar Γ Λ₁ → XPreResolved Λ₁ → XTotStratSys Λ₁)
    (htoteqn : ∀ Λ₁ : XSystem S α ι, XPreStar Γ Λ₁ → XPreResolved Λ₁ → XTotStratEqns Λ₁)
    {QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop}
    {Run Cov : XSystem S α ι → XSystem S α ι → Prop}
    (hrefl : ∀ Θ : XSystem S α ι, Run Θ Θ)
    (hhead : ∀ {Θ Δ Λ : XSystem S α ι}, XStep Θ (some Δ) → Cov Θ Δ → Run Δ Λ → Run Θ Λ)
    (hspec : ∀ Θ : XSystem S α ι, PreCovSpec Θ lv QP Cov) :
    ∃ (Λ₁ Λ : XSystem S α ι) (rc' : Subst S α α), XPreStar Γ Λ₁ ∧ Run Γ Λ₁ ∧ XPreResolved Λ₁ ∧
      XPolicyRun kc Λ₁ Λ ∧ XPrioResolved Λ ∧ XPhaseOk Λ rc' ∧ RcOk rc' Λ ∧
      XSatBy E R false rc' lv Λ ∧ XPreRun P k Λ rc' lv b ∧
      (b → MeasLe R (measOf R rc' lv Λ) (measOf R rc lv Γ) ∧
        rFun Λ rc' lv ≤ rFun Γ rc lv) ∧ MultiLe R (tMulti R lv Λ) (tMulti R lv Γ) ∧
      XLinkStep rc Γ rc' Λ := by
  obtain ⟨Λ₁, rc₁, hrun, hrunc, hpre₁, hinv₁, hrc₁, hsat₁, hdata₁, hmeas₁, ht₁, hlink₁⟩ :=
    exists_preResolved_of_preData i₀ hP Γ rc hinv hrc hsat hdata hrefl hhead hspec
  obtain ⟨Λ, rc₂, hdisc, hres, hinv₂, hrc₂, hsat₂, hdata₂, hle₂, hr₂, ht₂, hlink₂⟩ :=
    exists_discarded_policy i₀ kc Λ₁ rc₁
      ⟨hinv₁, htotsys Λ₁ hrun hpre₁, htoteqn Λ₁ hrun hpre₁⟩ hpre₁ hrc₁ hsat₁ hdata₁
  exact ⟨Λ₁, Λ, rc₂, hrun, hrunc, hpre₁, hdisc, hres, hinv₂, hrc₂, hsat₂, hdata₂,
    fun hb => ⟨MeasLe.trans hle₂ (hmeas₁ hb).1, le_trans hr₂ (hmeas₁ hb).2⟩,
    MultiLe.trans ht₂ ht₁, hlink₁.trans hlink₂⟩

/-- **The pre-resolution phase of the progression lemma's first case.** `Relate` has fired, so the
quadruples are missing an equation only *above* the value it fired at — read over the equations the
system had before the step, which is the half `prop:total_strat_equations` covers — and the system
has exactly one value not pre-resolved with exactly one constraint asking for it. The first step is
then free (`exists_pre_step_of_single`) and brings everything the system leaves not pre-resolved
strictly below that value, which is the class the rest of the phase runs in. -/
theorem exists_preResolved_of_single (i₀ : ι) (Γ Ψ : XSystem S α ι) (rc : Subst S α α)
    {τ₀ : S.Srt} {t₀ : Val S α ι τ₀} {k : ℕ} (hinv : XPhaseOkBut Γ rc)
    (htot : XTotStratSys Γ) (heqn : XEqnsOk Ψ Γ)
    (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    (harity : ∀ p ∈ xVnps Γ, dedLevel Γ p ≤ k)
    (hempty : ∀ (ν : S.Srt) (u : Val S α ι ν), IsProperSubterm (u i₀) (Val.isubst lv t₀ i₀) →
      (∀ i, Normal R (u i)) → rStar Γ rc lv (xFactsBelow Γ k) Ψ u = ∅)
    (hsingle : ∀ p ∈ xNps Γ, p = (⟨τ₀, t₀⟩ : XVal S α ι))
    (hone : ∀ Y Z : α τ₀, XItem.ded Y t₀ ∈ Γ → XItem.ded Z t₀ ∈ Γ → Y = Z)
    (hΦ : ∀ (υ : S.Srt) (N : Term S α υ) (u : Val S α ι υ), XRule Γ N u →
      ∀ (i : ι) (y : α υ), u i ≠ Term.var y)
    {QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop}
    {Run Cov : XSystem S α ι → XSystem S α ι → Prop}
    (hrefl : ∀ Θ : XSystem S α ι, Run Θ Θ)
    (hhead : ∀ {Θ Δ Λ : XSystem S α ι}, XStep Θ (some Δ) → Cov Θ Δ → Run Δ Λ → Run Θ Λ)
    (hspec : ∀ Θ : XSystem S α ι, PreCovSpec Θ lv QP Cov) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α), XPreStar Γ Λ ∧ Run Γ Λ ∧ XPreResolved Λ ∧
      XPhaseOkBut Λ rc' ∧ RcOk rc' Λ ∧ XSatBy E R false rc' lv Λ ∧
      XPreRun (fun q : SVal S α ι => IsProperSubterm (q.2 i₀) (Val.isubst lv t₀ i₀) ∧
        ∀ i, Normal R (q.2 i)) k Λ rc' lv True ∧
      MeasLe R (measOf R rc' lv Λ) (measOf R rc lv Γ) ∧ rFun Λ rc' lv ≤ rFun Γ rc lv ∧
      MultiLe R (tMulti R lv Λ) (tMulti R lv Γ) ∧ XLinkStep rc Γ rc' Λ := by
  have hdiag : ∀ {υ : S.Srt} (u : Val S α ι υ), XItem.norm u ∈ Γ → ∀ i j : ι, u i = u j :=
    fun _ _ i j => by rw [Subsingleton.elim i j]
  by_cases hpre : XPreResolved Γ
  · -- a pre-resolved system leaves nothing not pre-resolved, so the phase is empty
    refine ⟨Γ, rc, .refl Γ, hrefl Γ, hpre, hinv, hrc, hsat,
      ⟨Ψ, none, ⟨heqn, htot.but, by simp [XAwayOk], harity, fun hc => absurd hpre hc,
        fun q hq => ?_⟩, fun _ => rfl⟩,
      MeasLe.refl _, le_refl _, MultiLe.refl, XLinkStep.refl _ _⟩
    rw [xNps_eq_empty_of_preResolved hpre] at hq
    exact absurd hq (Set.notMem_empty _)
  obtain ⟨Δ, rc₁, hstep, hcov, hrc₁, hsat₁, hle₁, hr₁, ht₁, hlevels, havoids, hnps, hlink₁,
      Ψ', heqn', htr⟩ :=
    exists_pre_step_of_single i₀ hinv.wf hinv.strat htot heqn hrc hsat
      hinv.sep hinv.levels hinv.avoids harity hsingle hone hΦ hpre (hspec Γ)
  have hokΔ := hinv.step hstep hlevels havoids
  have hdataΔ : XPreRun (fun q : SVal S α ι => IsProperSubterm (q.2 i₀) (Val.isubst lv t₀ i₀) ∧
        ∀ i, Normal R (q.2 i)) k Δ rc₁ lv True :=
    ⟨Ψ', none, ⟨heqn',
      xTotStratSys_of_step hinv.wf (xSysWF_of_step hinv.wf hstep) hinv.strat hstep htot |>.but,
      by simp [XAwayOk],
      dedLevel_le_of_step hinv.wf (xSysWF_of_step hinv.wf hstep) hinv.strat hstep harity,
      fun _ q hq => htr q.1 q.2 (hempty q.1 q.2 hq.1 hq.2), fun q hq =>
      ⟨hnps q hq, fun i => normal_of_mem_xNps hsat₁ hokΔ.nps
        (fun u _ j k => by rw [Subsingleton.elim j k]) hq i⟩⟩, fun _ => rfl⟩
  obtain ⟨Λ, rc₂, hrun, hrunc, hpreΛ, hokΛ, hrcΛ, hsatΛ, hdataΛ, hmeasΛ, htΛ, hlinkΛ⟩ :=
    exists_preResolved_of_preData i₀
      ((subClosed_properSubterm i₀ (Val.isubst lv t₀)).and (subClosed_normal i₀ R)) Δ rc₁
      hokΔ hrc₁ hsat₁ hdataΔ hrefl hhead hspec
  exact ⟨Λ, rc₂, XPreStar.head hstep hrun, hhead hstep hcov hrunc, hpreΛ, hokΛ, hrcΛ, hsatΛ,
    hdataΛ,
    MeasLe.trans (hmeasΛ trivial).1 hle₁, le_trans (hmeasΛ trivial).2 hr₁,
    MultiLe.trans htΛ ht₁, hlink₁.trans hlinkΛ⟩

/-- **The priority phase of the progression lemma's first case**, run as the thesis runs it: the
pre-resolution rules to saturation and then `Discard` to exhaustion, all of it inside `sst(t₀)`.
`prop:total_strat_equations` comes back at the pre-resolved end — that is `xTotStratEqns_relate`,
and it is what the `Discard` phase that follows reads. -/
theorem exists_prioResolved_seq_of_single (i₀ : ι) (Γ Ψ : XSystem S α ι) (rc : Subst S α α)
    {τ₀ : S.Srt} {t₀ : Val S α ι τ₀} {k : ℕ} (hinv : XPhaseOkBut Γ rc)
    (htot : XTotStratSys Γ) (heqn : XEqnsOk Ψ Γ)
    (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    (harity : ∀ p ∈ xVnps Γ, dedLevel Γ p ≤ k)
    (hempty : ∀ (ν : S.Srt) (u : Val S α ι ν), IsProperSubterm (u i₀) (Val.isubst lv t₀ i₀) →
      (∀ i, Normal R (u i)) → rStar Γ rc lv (xFactsBelow Γ k) Ψ u = ∅)
    (hsingle : ∀ p ∈ xNps Γ, p = (⟨τ₀, t₀⟩ : XVal S α ι))
    (hone : ∀ Y Z : α τ₀, XItem.ded Y t₀ ∈ Γ → XItem.ded Z t₀ ∈ Γ → Y = Z)
    (hΦ : ∀ (υ : S.Srt) (N : Term S α υ) (u : Val S α ι υ), XRule Γ N u →
      ∀ (i : ι) (y : α υ), u i ≠ Term.var y)
    (htotsys : ∀ Λ₁ : XSystem S α ι, XPreStar Γ Λ₁ → XPreResolved Λ₁ → XTotStratSys Λ₁)
    (htoteqn : ∀ Λ₁ : XSystem S α ι, XPreStar Γ Λ₁ → XPreResolved Λ₁ → XTotStratEqns Λ₁)
    {QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop}
    {Run Cov : XSystem S α ι → XSystem S α ι → Prop}
    (hrefl : ∀ Θ : XSystem S α ι, Run Θ Θ)
    (hhead : ∀ {Θ Δ Λ : XSystem S α ι}, XStep Θ (some Δ) → Cov Θ Δ → Run Δ Λ → Run Θ Λ)
    (hspec : ∀ Θ : XSystem S α ι, PreCovSpec Θ lv QP Cov) :
    ∃ (Λ₁ Λ : XSystem S α ι) (rc' : Subst S α α), XPreStar Γ Λ₁ ∧ Run Γ Λ₁ ∧ XPreResolved Λ₁ ∧
      XDiscardStar Λ₁ Λ ∧ XPrioResolved Λ ∧ XPhaseOk Λ rc' ∧ RcOk rc' Λ ∧
      XSatBy E R false rc' lv Λ ∧
      MeasLe R (measOf R rc' lv Λ) (measOf R rc lv Γ) ∧ rFun Λ rc' lv ≤ rFun Γ rc lv ∧
      MultiLe R (tMulti R lv Λ) (tMulti R lv Γ) ∧ XLinkStep rc Γ rc' Λ := by
  obtain ⟨Λ₁, rc₁, hrun, hrunc, hpre₁, hinv₁, hrc₁, hsat₁, hdata₁, hle₁, hr₁, ht₁, hlink₁⟩ :=
    exists_preResolved_of_single i₀ Γ Ψ rc hinv htot heqn hrc hsat harity hempty hsingle hone
      hΦ hrefl hhead hspec
  obtain ⟨Λ, rc₂, hdisc, hres, hinv₂, hrc₂, hsat₂, -, hle₂, hr₂, ht₂, hlink₂⟩ :=
    exists_discarded_of_preData i₀ Λ₁ rc₁
      ⟨hinv₁, htotsys Λ₁ hrun hpre₁, htoteqn Λ₁ hrun hpre₁⟩ hpre₁ hrc₁ hsat₁ hdata₁
  exact ⟨Λ₁, Λ, rc₂, hrun, hrunc, hpre₁, hdisc, hres, hinv₂, hrc₂, hsat₂,
    MeasLe.trans hle₂ hle₁, le_trans hr₂ hr₁, MultiLe.trans ht₂ ht₁, hlink₁.trans hlink₂⟩

end Seq

end Procedure
