import Procedure.Deduc

/-!
# §4.3.5: the derivations that follow a main rule

A *standard* derivation applies the pre-resolution rules as soon as they apply, so every main rule
is followed by a maximal run of `Coalesce`, `Imitate` and `Project`. §4.3.5 controls those runs, and
the first thing it needs is the other half of `lem:nps`: when a system has **one** term that is not
pre-resolved, and one constraint asking for it, a pre-resolution step leaves only *strict* subterms
of it not pre-resolved. Two of the three rules can then apply — `Coalesce` needs two constraints on
the same term, which the hypothesis forbids — and for `Project` the strictness comes from the
unifier: its support lies in the variables of two terms, *neither of which is a variable*, so its
images are instances of strict subterms.

This is where the encoding departs from the thesis' order: the statement is §4.3.1's, but its proof
needs to know that a variable is bound once, which here is well-formedness (§4.3.3) rather than a
property of sets. And "the value of an environment rule is not a variable" has to be read component
by component, because a value is a family of terms.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## Strict subterms of a value -/

section Strict

/-- A proper subterm below a node is a proper subterm. -/
theorem IsProperSubterm.of_subOrSelf {τ₁ τ₂ τ₃ : S.Srt} {a : Term S α τ₁} {b : Term S α τ₂}
    {c : Term S α τ₃} (hab : SubOrSelf a b) (hbc : IsProperSubterm b c) :
    IsProperSubterm a c := by
  cases hab with
  | refl _ => exact hbc
  | proper hp => exact hp.trans hbc

/-- A proper subterm is a node of the dag. -/
theorem mem_subterms_of_isProperSubterm {τ τ' : S.Srt} {a : Term S α τ} {b : Term S α τ'}
    (h : IsProperSubterm a b) : (⟨τ, a⟩ : (υ : S.Srt) × Term S α υ) ∈ b.subterms := by
  induction h with
  | direct hf ts i =>
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, Term.self_mem_subterms _⟩)
  | nested hf ts i _ ih =>
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, ih⟩)

/-- So the dag of a proper subterm is part of the term's. -/
theorem subterms_subset_of_isProperSubterm {τ τ' : S.Srt} {a : Term S α τ} {b : Term S α τ'}
    (h : IsProperSubterm a b) : a.subterms ⊆ b.subterms :=
  Term.subterms_subset (mem_subterms_of_isProperSubterm h)

/-- **And a term is not a node of a proper subterm of itself**: the occurs-check, read on sizes. -/
theorem not_mem_subterms_of_isProperSubterm {τ τ' : S.Srt} {a : Term S α τ} {b : Term S α τ'}
    (h : IsProperSubterm a b) : (⟨τ', b⟩ : (υ : S.Srt) × Term S α υ) ∉ a.subterms := by
  intro hc
  have h1 : b.size ≤ a.size := Term.size_le_of_mem_subterms hc
  have h2 : a.size < b.size := Term.size_lt_of_isProperSubterm h
  omega

/-- **The two comparisons `lem:so_unif` asks of a replacement.** When every variable of the offered
recipe has its image a *proper* subterm of the recipe the step replaces, no image holds that recipe
— the occurs-check — and the offered recipe, read through the assignment, names a subset of its
variables, so it needs no parameter the replaced one does not. -/
theorem not_mem_subterms_and_subset_of_isProperSubterm [DecidableEq (Sigma α)] {τ υ : S.Srt}
    {u : Term S α υ} {N : Term S α τ} {rc : Subst S α α}
    (h : ∀ p ∈ N.varFinset, IsProperSubterm (rc p.1 p.2) u) :
    (∀ p ∈ N.varFinset, (⟨υ, u⟩ : (ν : S.Srt) × Term S α ν) ∉ (rc p.1 p.2).subterms) ∧
      (N.subst rc).varFinset ⊆ u.varFinset := by
  refine ⟨fun p hp => not_mem_subterms_of_isProperSubterm (h p hp), fun q hq => ?_⟩
  rw [Term.varFinset_subst, Finset.mem_biUnion] at hq
  obtain ⟨p, hp, hq⟩ := hq
  exact Term.varFinset_subset_of_mem_subterms (mem_subterms_of_isProperSubterm (h p hp)) hq

/-- **A variable of a term is a node of it**: the term itself when it is that variable, and a proper
subterm of it otherwise. -/
theorem subOrSelf_var_of_mem_varFinset [DecidableEq (Sigma α)] :
    ∀ {τ : S.Srt} {t : Term S α τ} {p : Sigma α}, p ∈ t.varFinset →
      SubOrSelf (Term.var p.2 : Term S α p.1) t
  | _, .var x, p, hp => by
    obtain rfl : p = ⟨_, x⟩ := by simpa using hp
    exact .refl _
  | _, .app f hf ts, p, hp => by
    rw [Term.varFinset_app, Finset.mem_biUnion] at hp
    obtain ⟨i, -, hp⟩ := hp
    exact .proper (IsProperSubterm.of_subOrSelf (subOrSelf_var_of_mem_varFinset hp)
      (IsProperSubterm.direct hf ts i))

/-- **So a variable of an application is a proper subterm of it** — and what a substitution puts
there sits strictly inside the instance, which is how a recipe read at one hole is compared with the
one read at the whole context. -/
theorem isProperSubterm_var_of_mem_varFinset [DecidableEq (Sigma α)] {τ : S.Srt} {f : S.Op}
    {hf : S.resSort f = τ} {ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)} {p : Sigma α}
    (hp : p ∈ (Term.app f hf ts).varFinset) :
    IsProperSubterm (Term.var p.2 : Term S α p.1) (Term.app f hf ts) := by
  rw [Term.varFinset_app, Finset.mem_biUnion] at hp
  obtain ⟨i, -, hp⟩ := hp
  exact IsProperSubterm.of_subOrSelf (subOrSelf_var_of_mem_varFinset hp)
    (IsProperSubterm.direct hf ts i)

/-- A node of a term's dag is the term itself or one of its proper subterms. -/
theorem subOrSelf_of_mem_subterms : ∀ {τ : S.Srt} {t : Term S α τ}
    {q : (υ : S.Srt) × Term S α υ}, q ∈ t.subterms → SubOrSelf q.2 t
  | _, .var x, q, hq => by
    obtain rfl : q = ⟨_, Term.var x⟩ := hq
    exact .refl _
  | _, .app f hf ts, q, hq => by
    rcases hq with rfl | hq
    · exact .refl _
    · rw [Set.mem_iUnion] at hq
      obtain ⟨i, hi⟩ := hq
      exact SubOrSelf.proper (IsProperSubterm.of_subOrSelf (subOrSelf_of_mem_subterms hi)
        (IsProperSubterm.direct hf ts i))

/-- The **strict** subterms of the values of `T`, component by component: the thesis' `sst(T)`. -/
def termSubsStrict (T : Set (XVal S α ι)) : Set ((τ : S.Srt) × Term S α τ) :=
  {q | ∃ t ∈ T, ∃ i : ι, IsProperSubterm q.2 (t.2 i)}

/-- `T ⊆ sst(T')`: every value of `T` is, component by component, a strict subterm of a value
of `T'`. -/
def ValsInStrict (T T' : Set (XVal S α ι)) : Prop :=
  ∀ p ∈ T, ∀ i : ι, (⟨p.1, p.2 i⟩ : (τ : S.Srt) × Term S α τ) ∈ termSubsStrict T'

theorem ValsInStrict.mono_left {T₀ T T' : Set (XVal S α ι)} (h : T₀ ⊆ T)
    (h' : ValsInStrict T T') : ValsInStrict T₀ T' := fun p hp => h' p (h hp)

theorem ValsInStrict.mono_right {T T' T'' : Set (XVal S α ι)} (h : ValsInStrict T T')
    (h' : T' ⊆ T'') : ValsInStrict T T'' := by
  intro p hp i
  obtain ⟨t, ht, j, hj⟩ := h p hp i
  exact ⟨t, h' ht, j, hj⟩

/-- **A subterm of a strict subterm is a strict subterm**: this is what lets the induction of §4.3.5
chain `lem:nps`'s two points, the sharp one at the first step and the loose one after. -/
theorem ValsIn.trans_strict {T T' T'' : Set (XVal S α ι)} (h : ValsIn T T')
    (h' : ValsInStrict T' T'') : ValsInStrict T T'' := by
  intro p hp i
  obtain ⟨t, ht, j, hj⟩ := h p hp i
  obtain ⟨u, hu, k, hk⟩ := h' t ht j
  exact ⟨u, hu, k, IsProperSubterm.of_subOrSelf (subOrSelf_of_mem_subterms hj) hk⟩

/-- And a strict subterm's instance is a strict subterm of the instance. -/
theorem ValsInStrict.subst {T T' : Set (XVal S α ι)} (h : ValsInStrict T T') (μ : Subst S α α) :
    ValsInStrict (valImg μ T) (valImg μ T') := by
  rintro p ⟨q, hq, rfl⟩ i
  obtain ⟨t, ht, j, hj⟩ := h q hq i
  refine ⟨⟨t.1, Val.isubst (diag μ) t.2⟩, mem_valImg ht, j, ?_⟩
  dsimp only
  rw [isubst_diag_apply, isubst_diag_apply]
  exact hj.subst μ

variable [DecidableEq (Sigma α)]

/-- **A variable of a term that is not a variable has its image a strict subterm of the image.**
This is what puts `Project`'s unifier inside the *strict* subterms: its support lies in the
variables of two terms, neither of which is a variable. -/
theorem isProperSubterm_subst_of_mem_varFinset {σ : Subst S α α} {p : Sigma α} {τ : S.Srt}
    {t : Term S α τ} (ht : ∀ x : α τ, t ≠ Term.var x) (hp : p ∈ t.varFinset) :
    IsProperSubterm (σ p.1 p.2) (t.subst σ) := by
  cases t with
  | var x => exact absurd rfl (ht x)
  | app f hf ts =>
    rw [Term.varFinset_app, Finset.mem_biUnion] at hp
    obtain ⟨i, -, hp⟩ := hp
    rw [Term.subst_app]
    exact IsProperSubterm.of_subOrSelf
      (subOrSelf_of_mem_subterms (q := ⟨p.1, σ p.1 p.2⟩) (mem_subterms_of_mem_varFinset hp))
      (IsProperSubterm.direct hf (fun j => (ts j).subst σ) i)

end Strict

/-! ## `lem:nps`(ii) -/

section Single

variable [Kinds S] [DecidableEq (Sigma α)] {Γ Γ' : XSystem S α ι}

/-- **A constraint of a well-formed system occurs once**: no other item binds its variable. -/
theorem not_mem_ded_of_wf {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {t u : Val S α ι τ}
    (hwf : XSysWF (Γ₁ ++ XItem.ded X t :: Γ₂)) : XItem.ded X u ∉ Γ₁ ++ Γ₂ := by
  intro hc
  rcases List.mem_append.mp hc with h | h
  · obtain ⟨A, B, rfl⟩ := List.append_of_mem h
    exact hwf.intro_ne (Γ₁ := A) (it := XItem.ded X u) (Γ₂ := B) (it' := XItem.ded X t)
      (Γ₃ := Γ₂) (by simp) (XItem.mem_intro_of_bound rfl) (XItem.mem_intro_of_bound rfl)
  · obtain ⟨A, B, rfl⟩ := List.append_of_mem h
    exact hwf.intro_ne (Γ₁ := Γ₁) (it := XItem.ded X t) (Γ₂ := A) (it' := XItem.ded X u)
      (Γ₃ := B) rfl (XItem.mem_intro_of_bound rfl) (XItem.mem_intro_of_bound rfl)

/-- **The other constraints of such a system are pre-resolved**: under the hypotheses of
`lem:nps`(ii), every constraint but the one on `t₀` asks for a variable, and no two of them ask for
the same one — so what is left when the rule consumes that constraint contributes nothing to `nps`.
-/
theorem xNps_eq_empty_of_single {τ₀ : S.Srt} {X : α τ₀} {t₀ : Val S α ι τ₀}
    {Γ₁ Γ₂ : XSystem S α ι} (hwf : XSysWF (Γ₁ ++ XItem.ded X t₀ :: Γ₂))
    (hsingle : ∀ p ∈ xNps (Γ₁ ++ XItem.ded X t₀ :: Γ₂), p = (⟨τ₀, t₀⟩ : XVal S α ι))
    (hone : ∀ Y : α τ₀, XItem.ded Y t₀ ∈ Γ₁ ++ XItem.ded X t₀ :: Γ₂ → Y = X) :
    xNps (Γ₁ ++ Γ₂) = ∅ := by
  have hsub : ∀ (υ : S.Srt) (Y : α υ) (u : Val S α ι υ), XItem.ded Y u ∈ Γ₁ ++ Γ₂ →
      XItem.ded Y u ∈ Γ₁ ++ XItem.ded X t₀ :: Γ₂ := by
    intro υ Y u hmem
    rcases List.mem_append.mp hmem with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  refine Set.eq_empty_iff_forall_notMem.mpr fun q hq => ?_
  have hq₀ : q = (⟨τ₀, t₀⟩ : XVal S α ι) := hsingle q (xNps_mono_ded hsub hq)
  subst hq₀
  rcases hq with ⟨Y, hmem, -⟩ | ⟨Y, Z, hY, -, -⟩
  · exact not_mem_ded_of_wf hwf (hone Y (hsub _ _ _ hmem) ▸ hmem)
  · exact not_mem_ded_of_wf hwf (hone Y (hsub _ _ _ hY) ▸ hY)

/-- **`lem:nps`(ii) for `Imitate`**: the rule leaves the term's arguments, which are strict subterms
of it, and the constraints it keeps are pre-resolved (`xNps_eq_empty_of_single`), so they leave
nothing. The first-order substitution is the identity — `Imitate` unifies nothing. -/
theorem xNps_strict_imitate {τ₀ : S.Srt} {t₀ : Val S α ι τ₀} {Δ₁ Δ₂ : XSystem S α ι}
    {τ : S.Srt} {X : α τ} {f : S.Op} {hf : S.resSort f = τ}
    {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hdec : Γ = Δ₁ ++ XItem.ded X (fun j => Term.app f hf fun k => ts k j) :: Δ₂)
    (hwf : XSysWF Γ) (hsingle : ∀ p ∈ xNps Γ, p = (⟨τ₀, t₀⟩ : XVal S α ι))
    (hone : ∀ Y Z : α τ₀, XItem.ded Y t₀ ∈ Γ → XItem.ded Z t₀ ∈ Γ → Y = Z) :
    ValsInStrict (xNps (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        (Δ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Δ₂)))
      (valImg Term.idSubst {(⟨τ₀, t₀⟩ : XVal S α ι)}) := by
  subst hdec
  rintro ⟨υ, v⟩ hp i
  have hmemX : XItem.ded X (fun j => Term.app f hf fun k => ts k j) ∈
      Δ₁ ++ XItem.ded X (fun j => Term.app f hf fun k => ts k j) :: Δ₂ :=
    List.mem_append_right _ (List.mem_cons_self ..)
  have hnpsX : (⟨τ, fun j => Term.app f hf fun k => ts k j⟩ : XVal S α ι) ∈
      xNps (Δ₁ ++ XItem.ded X (fun j => Term.app f hf fun k => ts k j) :: Δ₂) :=
    Or.inl ⟨X, hmemX, fun x hx => absurd (congrFun hx i) (by simp)⟩
  have heq := hsingle _ hnpsX
  rw [Sigma.mk.injEq] at heq
  obtain ⟨rfl, heq2⟩ := heq
  have hfts : (fun j => Term.app f hf fun k => ts k j) = t₀ := eq_of_heq heq2
  subst hfts
  have hempty : xNps (Δ₁ ++ Δ₂) = ∅ :=
    xNps_eq_empty_of_single hwf hsingle fun Y hY => hone Y X hY hmemX
  -- the constraints of the new system are the old ones and the arguments of the term
  rw [xNps_xSubstSo] at hp
  have hold : ∀ (ω : S.Srt) (Y : α ω) (u : Val S α ι ω),
      XItem.ded Y u ∈ Δ₁ ++ (List.ofFn fun k => XItem.ded (Xs k) (ts k)) ++
        XItem.solSo X (Term.app f hf fun k => Term.var (Xs k)) :: Δ₂ →
      (∃ k, (⟨ω, u⟩ : XVal S α ι) = ⟨_, ts k⟩) ∨ XItem.ded Y u ∈ Δ₁ ++ Δ₂ := by
    intro ω Y u hmem
    rcases List.mem_append.mp hmem with h1 | h1
    · rcases List.mem_append.mp h1 with h2 | h2
      · exact Or.inr (List.mem_append_left _ h2)
      · obtain ⟨k, hk⟩ := List.mem_ofFn.mp h2
        rw [XItem.ded.injEq] at hk
        obtain ⟨rfl, -, hu⟩ := hk
        exact Or.inl ⟨k, by rw [eq_of_heq hu]⟩
    · rcases List.mem_cons.mp h1 with h2 | h2
      · exact absurd h2 (by simp)
      · exact Or.inr (List.mem_append_right _ h2)
  have hkey : ∃ k, (⟨υ, v⟩ : XVal S α ι) = ⟨_, ts k⟩ := by
    rcases hp with ⟨Y, hmem, hvarp⟩ | ⟨Y, Z, hY, hZ, hYZ⟩
    · rcases hold _ _ _ hmem with hk | hk
      · exact hk
      · have hmem' : (⟨υ, v⟩ : XVal S α ι) ∈ xNps (Δ₁ ++ Δ₂) := Or.inl ⟨Y, hk, hvarp⟩
        rw [hempty] at hmem'
        exact absurd hmem' (Set.notMem_empty _)
    · rcases hold _ _ _ hY with hk | hk
      · exact hk
      rcases hold _ _ _ hZ with hk' | hk'
      · exact hk'
      have hmem' : (⟨υ, v⟩ : XVal S α ι) ∈ xNps (Δ₁ ++ Δ₂) := Or.inr ⟨Y, Z, hk, hk', hYZ⟩
      rw [hempty] at hmem'
      exact absurd hmem' (Set.notMem_empty _)
  obtain ⟨k, hk⟩ := hkey
  rw [Sigma.mk.injEq] at hk
  obtain ⟨rfl, hk2⟩ := hk
  have hv : v = ts k := eq_of_heq hk2
  refine ⟨⟨τ, Val.isubst (diag (Term.idSubst : Subst S α α))
      (fun j => Term.app f hf fun l => ts l j)⟩, mem_valImg (Set.mem_singleton _), i, ?_⟩
  dsimp only
  rw [isubst_diag_id, hv]
  exact IsProperSubterm.direct hf (fun l => ts l i) k

/-- **`lem:nps`(ii) for `Project`**: the rule leaves the images of its unifier, whose support lies
in the variables of the two terms it unifies — and neither is a variable, the constraint's value
being the one term not pre-resolved and the rule's value being no variable either (property (a)), so
each image is a *strict* subterm of the instance. -/
theorem xNps_strict_project {τ₀ : S.Srt} {t₀ : Val S α ι τ₀} {Δ₁ Δ₂ : XSystem S α ι}
    {τ : S.Srt} {X : α τ} {t : Val S α ι τ} {M : Term S α τ} {f : S.Op} {hf : S.resSort f = τ}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)} {μ : Subst S α α}
    {xs : List (Sigma α)}
    (hdec : Γ = Δ₁ ++ XItem.ded X (fun j => Term.app f hf fun k => ts k j) :: Δ₂)
    (hwf : XSysWF Γ) (hsingle : ∀ p ∈ xNps Γ, p = (⟨τ₀, t₀⟩ : XVal S α ι))
    (hone : ∀ Y Z : α τ₀, XItem.ded Y t₀ ∈ Γ → XItem.ded Z t₀ ∈ Γ → Y = Z)
    (hΦ : ∀ (υ : S.Srt) (N : Term S α υ) (u : Val S α ι υ), XRule Γ N u →
      ∀ (i : ι) (y : α υ), u i ≠ Term.var y)
    (hrule : XRule Γ M t)
    (hunif : Val.isubst (diag μ) t
      = Val.isubst (diag μ) (fun j => Term.app f hf fun i => ts i j))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ Val.vars t ∪ Val.vars (fun j => Term.app f hf fun i => ts i j)) :
    ValsInStrict (xNps (xSubstFo μ (xSubstSo (oneSubst X M) (Δ₁ ++ XItem.solSo X M :: Δ₂)) ++
        xRecordsFo xs μ))
      (valImg μ {(⟨τ₀, t₀⟩ : XVal S α ι)}) := by
  subst hdec
  rintro ⟨υ, v⟩ hp i
  have hmemX : XItem.ded X (fun j => Term.app f hf fun k => ts k j) ∈
      Δ₁ ++ XItem.ded X (fun j => Term.app f hf fun k => ts k j) :: Δ₂ :=
    List.mem_append_right _ (List.mem_cons_self ..)
  have hnpsX : (⟨τ, fun j => Term.app f hf fun k => ts k j⟩ : XVal S α ι) ∈
      xNps (Δ₁ ++ XItem.ded X (fun j => Term.app f hf fun k => ts k j) :: Δ₂) :=
    Or.inl ⟨X, hmemX, fun x hx => absurd (congrFun hx i) (by simp)⟩
  have heq := hsingle _ hnpsX
  rw [Sigma.mk.injEq] at heq
  obtain ⟨rfl, heq2⟩ := heq
  have hfts : (fun j => Term.app f hf fun k => ts k j) = t₀ := eq_of_heq heq2
  subst hfts
  have hempty : xNps (Δ₁ ++ Δ₂) = ∅ :=
    xNps_eq_empty_of_single hwf hsingle fun Y hY => hone Y X hY hmemX
  have hrec : xNps (xSubstFo μ (xSubstSo (oneSubst X M) (Δ₁ ++ XItem.solSo X M :: Δ₂)) ++
      xRecordsFo xs μ) ⊆
        xNps (xSubstFo μ (xSubstSo (oneSubst X M) (Δ₁ ++ XItem.solSo X M :: Δ₂))) := by
    refine xNps_mono_ded fun ω Y u hmem => ?_
    rcases List.mem_append.mp hmem with h1 | h1
    · exact h1
    · obtain ⟨q, -, hq⟩ := List.mem_map.mp h1
      exact absurd hq (by simp)
  have hxsub : xNps (xSubstSo (oneSubst X M) (Δ₁ ++ XItem.solSo X M :: Δ₂))
      ⊆ xNps (Δ₁ ++ Δ₂) := by
    rw [xNps_xSubstSo]
    refine xNps_mono_ded fun ω Y u hmem => ?_
    rcases List.mem_append.mp hmem with h1 | h1
    · exact List.mem_append_left _ h1
    · rcases List.mem_cons.mp h1 with h2 | h2
      · exact absurd h2 (by simp)
      · exact List.mem_append_right _ h2
  rcases (xNps_xSubstFo hsupp) (hrec hp) with hcase | hcase
  · obtain ⟨q, hq, hveq⟩ := hcase
    have hmem' := hxsub hq
    rw [hempty] at hmem'
    exact absurd hmem' (Set.notMem_empty _)
  · obtain ⟨q, hq, hveq⟩ := hcase
    rw [Sigma.mk.injEq] at hveq
    obtain ⟨rfl, hveq2⟩ := hveq
    have hv : v = fun _ => μ q.1 q.2 := eq_of_heq hveq2
    refine ⟨⟨τ, Val.isubst (diag μ) (fun j => Term.app f hf fun l => ts l j)⟩,
      mem_valImg (Set.mem_singleton _), ?_⟩
    rcases hxs q hq with hvar | hvar
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hvar
      refine ⟨j, ?_⟩
      have h1 : IsProperSubterm (μ q.1 q.2) ((t j).subst μ) :=
        isProperSubterm_subst_of_mem_varFinset (fun y => hΦ _ M t hrule j y)
          (Finset.mem_coe.mp hj)
      have h2 : (t j).subst μ = (Term.app f hf fun l => ts l j).subst μ := by
        have h3 := congrFun hunif j
        rw [isubst_diag_apply, isubst_diag_apply] at h3
        exact h3
      rw [h2] at h1
      dsimp only
      rw [hv, isubst_diag_apply]
      exact h1
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hvar
      refine ⟨j, ?_⟩
      dsimp only
      rw [hv, isubst_diag_apply]
      exact isProperSubterm_subst_of_mem_varFinset (fun y => by simp) (Finset.mem_coe.mp hj)

/-- **`lem:nps`(ii)**: when a single value of the system is not pre-resolved, and a single
constraint asks for it, a pre-resolution step leaves only *strict* subterms of it, instantiated, not
pre-resolved. `Coalesce` cannot apply — it asks for two constraints on the same term — `Imitate`
leaves the arguments of the term, and `Project` the images of a unifier whose support lies in the
variables of two terms, neither of which is a variable. -/
theorem xNps_strict_of_single {τ₀ : S.Srt} {t₀ : Val S α ι τ₀} (hwf : XSysWF Γ)
    (hsingle : ∀ p ∈ xNps Γ, p = (⟨τ₀, t₀⟩ : XVal S α ι))
    (hone : ∀ (Y Z : α τ₀), XItem.ded Y t₀ ∈ Γ → XItem.ded Z t₀ ∈ Γ → Y = Z)
    (hΦ : ∀ (υ : S.Srt) (M : Term S α υ) (u : Val S α ι υ), XRule Γ M u →
      ∀ (i : ι) (y : α υ), u i ≠ Term.var y)
    (h : XStep Γ (some Γ')) :
    ∃ μ : Subst S α α, ValsInStrict (xNps Γ') (valImg μ {(⟨τ₀, t₀⟩ : XVal S α ι)}) := by
  cases h with
  | @coalesce Δ₁ Δ₂ Δ₃ τ X₁ X₂ t hne =>
    exfalso
    have hmem₁ : XItem.ded X₁ t ∈ Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.ded X₂ t :: Δ₃) :=
      List.mem_append_right _ (List.mem_cons_self ..)
    have hmem₂ : XItem.ded X₂ t ∈ Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.ded X₂ t :: Δ₃) :=
      List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_cons_self ..)))
    have hnps : (⟨τ, t⟩ : XVal S α ι) ∈
        xNps (Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.ded X₂ t :: Δ₃)) :=
      Or.inr ⟨X₁, X₂, hmem₁, hmem₂, fun hc => hne (by rw [hc])⟩
    have heq := hsingle _ hnps
    rw [Sigma.mk.injEq] at heq
    obtain ⟨rfl, heq2⟩ := heq
    have ht : t = t₀ := eq_of_heq heq2
    subst ht
    exact hne (by rw [hone X₁ X₂ hmem₁ hmem₂])
  | @imitate Δ₁ Δ₂ τ X f hf hpub Xs ts hXs hXsnd =>
    exact ⟨Term.idSubst, xNps_strict_imitate rfl hwf hsingle hone⟩
  | @project Δ₁ Δ₂ τ X t M f hf ts μ xs hrule hleg hX hcovt hunif hμ hsupp hxs hnd hfresh =>
    exact ⟨μ, xNps_strict_project rfl hwf hsingle hone hΦ hrule hunif hsupp hxs⟩

end Single

/-! ## Runs of pre-resolution rules -/

section Remove

variable [DecidableEq (Sigma α)]

/-- **Dropping an item keeps a system pre-resolved.** -/
theorem xPreResolved_remove {Γ₁ Γ₂ : XSystem S α ι} {it : XItem S α ι}
    (hpre : XPreResolved (Γ₁ ++ it :: Γ₂)) : XPreResolved (Γ₁ ++ Γ₂) := by
  rw [xPreResolved_iff_pairwise] at hpre ⊢
  refine ⟨fun jt hjt => ?_, hpre.2.sublist ?_⟩
  · rcases List.mem_append.mp hjt with hj | hj
    · exact hpre.1 jt (List.mem_append_left _ hj)
    · exact hpre.1 jt (List.mem_append_right _ (List.mem_cons_of_mem _ hj))
  · exact (List.Sublist.refl Γ₁).append (List.sublist_cons_self it Γ₂)

end Remove

section Runs

/-- Substituting twice is substituting once, on a set of values. -/
theorem valImg_comp (μ μ' : Subst S α α) (T : Set (XVal S α ι)) :
    valImg μ' (valImg μ T) = valImg (compSo μ μ') T := by
  ext q
  constructor
  · rintro ⟨p, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨r, hr, by rw [isubst_diag_comp]⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r.1, Val.isubst (diag μ) r.2⟩, mem_valImg hr, by rw [isubst_diag_comp]⟩

variable [Kinds S] [DecidableEq (Sigma α)] {Γ Γ' : XSystem S α ι}

/-- **`lem:nps`(i), as one statement**: a pre-resolution step leaves not pre-resolved only instances
of what was not pre-resolved before. -/
theorem xNps_of_pre (h : XStep Γ (some Γ')) :
    ∃ μ : Subst S α α, ValsIn (xNps Γ') (valImg μ (xNps Γ)) := by
  cases h with
  | @coalesce Δ₁ Δ₂ Δ₃ τ X₁ X₂ t hne =>
    refine ⟨Term.idSubst, ?_⟩
    rw [valImg_id]
    exact ValsIn.of_subset xNps_coalesce
  | @imitate Δ₁ Δ₂ τ X f hf hpub Xs ts hXs hXsnd =>
    refine ⟨Term.idSubst, ?_⟩
    rw [valImg_id]
    exact xNps_imitate
  | @project Δ₁ Δ₂ τ X t M f hf ts μ xs hrule hleg hX hcovt hunif hμ hsupp hxs hnd hfresh =>
    exact ⟨μ, xNps_project hunif hsupp hxs⟩

/-- A derivation that uses only the pre-resolution rules: what follows a main rule in a standard
derivation. -/
inductive XPreStar : XSystem S α ι → XSystem S α ι → Prop
  | /-- The empty run. -/
    refl (Γ : XSystem S α ι) : XPreStar Γ Γ
  | /-- One pre-resolution step more, at the run's end. `Fail` cannot appear: the step is read at a
    `some`, so a run only ever reaches a system. -/
    tail {Γ Δ Θ : XSystem S α ι} (h : XPreStar Γ Δ) (hstep : XStep Δ (some Θ)) : XPreStar Γ Θ

/-- A non-empty one. -/
inductive XPrePlus : XSystem S α ι → XSystem S α ι → Prop
  | single {Γ Δ : XSystem S α ι} (hstep : XStep Γ (some Δ)) : XPrePlus Γ Δ
  | tail {Γ Δ Θ : XSystem S α ι} (h : XPrePlus Γ Δ) (hstep : XStep Δ (some Θ)) : XPrePlus Γ Θ

/-! ### The priority rules, `Discard` included

§4.4 reads the priority rules of a standard derivation as `tab:proc_rules1`'s **and** `Discard`, and
§4.4 needs that: saturation for them is what gives `lem:comp_prio` its property (a), that no
published rule asks for a bare variable. So the run that follows a main rule is a run of these four.
-/

/-- **A step of the priority phase**: a pre-resolution rule, or `Discard`. §4.4's priority order
puts `tab:proc_rules1`'s four and `Discard` above the five main rules, and the section needs that:
saturation for them is what gives `lem:comp_prio` its property (a). -/
inductive XPrioStep : XSystem S α ι → XSystem S α ι → Prop
  | /-- A pre-resolution rule. -/
    pre {Γ Δ : XSystem S α ι} (h : XStep Γ (some Δ)) : XPrioStep Γ Δ
  | /-- `Discard`, which turns an environment rule into the equation that makes it redundant. -/
    discard {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M N : Term S α τ} {t : Val S α ι τ}
      (hded : XDed (xFactsSyn (Γ₁ ++ Γ₂)) N t) (hN : XRecipeOpen Γ₁ N)
      (hprec : XPrec (Γ₁ ++ XItem.know M t :: Γ₂) N M) :
      XPrioStep (Γ₁ ++ XItem.know M t :: Γ₂) (Γ₁ ++ XItem.eqn [] N M :: Γ₂)

/-- A `Discard` step of the priority phase is a main rule of the procedure. -/
theorem XPrioStep.toMainStep {R : Rules S α} {Γ Δ : XSystem S α ι} (h : XPrioStep Γ Δ) :
    XStep Γ (some Δ) ∨ XMainStep R Γ Δ := by
  cases h with
  | pre h => exact Or.inl h
  | discard hded hN hprec => exact Or.inr (.discard hded hN hprec)

/-- **A run of the priority rules.** -/
inductive XPrioStar : XSystem S α ι → XSystem S α ι → Prop
  | /-- The empty run. -/
    refl (Γ : XSystem S α ι) : XPrioStar Γ Γ
  | /-- One priority step more, at the run's end. -/
    tail {Γ Δ Θ : XSystem S α ι} (h : XPrioStar Γ Δ) (hstep : XPrioStep Δ Θ) : XPrioStar Γ Θ

/-- Such a run can be extended at its head. -/
theorem XPrioStar.head {Γ Δ Θ : XSystem S α ι} (hstep : XPrioStep Γ Δ) (h : XPrioStar Δ Θ) :
    XPrioStar Γ Θ := by
  induction h with
  | refl => exact (XPrioStar.refl Γ).tail hstep
  | tail _ hstep' ih => exact ih.tail hstep'

/-- And it is a derivation of the procedure. -/
theorem XPrioStar.toTransStar {R : Rules S α} {Γ Θ : XSystem S α ι} (h : XPrioStar Γ Θ) :
    XTransStar R Γ Θ := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    rcases hstep.toMainStep (R := R) with hpre | hmain
    · exact ih.tail (.pre hpre)
    · exact ih.tail (.main hmain)

/-- **A `Discard` step on its own.** The thesis' phase runs the pre-resolution rules to saturation
and *then* `Discard` ("et enfin le lemme~\ref{lem:comp_discard}"), which is also why
`cor:appl_relate` to `cor:appl_narrowing` are stated for runs of the three: `Discard` removes a
rule, so the transfer those corollaries rest on — every rule of the new system is an image of an old
one — is not available across it. -/
inductive XDiscardStep : XSystem S α ι → XSystem S α ι → Prop
  | /-- A rule of `Φ` whose value the rest of the system already derives, by a recipe no larger
    than its own, is replaced by the equation between the two recipes. The recipe is **guessed**,
    which makes this the one rule that searches over the facts. -/
    mk {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M N : Term S α τ} {t : Val S α ι τ}
      (hded : XDed (xFactsSyn (Γ₁ ++ Γ₂)) N t) (hN : XRecipeOpen Γ₁ N)
      (hprec : XPrec (Γ₁ ++ XItem.know M t :: Γ₂) N M) :
      XDiscardStep (Γ₁ ++ XItem.know M t :: Γ₂) (Γ₁ ++ XItem.eqn [] N M :: Γ₂)

/-- **A run of `Discard` steps.** -/
inductive XDiscardStar : XSystem S α ι → XSystem S α ι → Prop
  | /-- The empty run. -/
    refl (Γ : XSystem S α ι) : XDiscardStar Γ Γ
  | /-- One `Discard` more, at the run's end. -/
    tail {Γ Δ Θ : XSystem S α ι} (h : XDiscardStar Γ Δ) (hstep : XDiscardStep Δ Θ) :
      XDiscardStar Γ Θ

theorem XDiscardStar.head {Γ Δ Θ : XSystem S α ι} (hstep : XDiscardStep Γ Δ)
    (h : XDiscardStar Δ Θ) : XDiscardStar Γ Θ := by
  induction h with
  | refl => exact (XDiscardStar.refl Γ).tail hstep
  | tail _ hstep' ih => exact ih.tail hstep'

theorem XDiscardStar.trans {Γ Δ Θ : XSystem S α ι} (h : XDiscardStar Γ Δ)
    (h' : XDiscardStar Δ Θ) : XDiscardStar Γ Θ := by
  induction h' with
  | refl => exact h
  | tail _ hstep ih => exact ih.tail hstep

/-- **`Discard`'s premises at a position**: the rule standing between `Γ₁` and `Γ₂` has a recipe `N`
that deduces its value from the rest of the system, is open at the prefix, and precedes the rule's
own recipe. This is `XDiscardStep.mk`'s hypotheses with the position named, which is what a policy
on the *order* of `Discard` steps has to speak of. -/
def XDiscardable (Γ₁ : XSystem S α ι) {τ : S.Srt} (M : Term S α τ) (t : Val S α ι τ)
    (Γ₂ : XSystem S α ι) (N : Term S α τ) : Prop :=
  XDed (xFactsSyn (Γ₁ ++ Γ₂)) N t ∧ XRecipeOpen Γ₁ N ∧ XPrec (Γ₁ ++ XItem.know M t :: Γ₂) N M

/-- The step those premises make. -/
theorem XDiscardable.toStep {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M N : Term S α τ}
    {t : Val S α ι τ} (h : XDiscardable Γ₁ M t Γ₂ N) :
    XDiscardStep (Γ₁ ++ XItem.know M t :: Γ₂) (Γ₁ ++ XItem.eqn [] N M :: Γ₂) :=
  .mk h.1 h.2.1 h.2.2

/-- **Clause (3) of a standard derivation, read at one cut** (procedure.tex:1950–1953). The clause
now names the rule a `Context-1` step adds, by the position at which the step inserts it, which is
what this cut is — the thesis used to ask instead that `Discard` prefer "the environment rules most
recently added", and carried a creation order on `Φ` to say it.
A `Discard` run from `Δ` respects the clause at the cut `k` when, if the rule standing at
`k` — the `k`-th **frame** item, the frame items being those no pre-resolution rule creates or
removes (`XItem.isFrame`) — has a recipe that is not a variable and `Discard` can remove it,
the run removes it **first**, by some recipe, and goes on from there. Nothing is asked when no rule
stands there, when its recipe is a variable, or when it cannot be removed.

The cut is the one §4.5's `Context-1` case tests the stopping condition at: the position where the
step inserted the block's rule (`measT_lt_context₁_cut_renClosureInj`). The clause is what makes
the pruning complete there — a source subsuming the cut subsumes the system the first `Discard`
leaves — and the recipe is asked not to be a variable so that the step keeps the solution
(`comp_discard`'s side condition, vacuous then). The block's rule has a non-variable recipe, so the
restriction costs the search nothing where the case arises. -/
def XPolicyRun (k : ℕ) (Δ Δ' : XSystem S α ι) : Prop :=
  XDiscardStar Δ Δ' ∧
    ∀ (Λ₁ Λ₂ : XSystem S α ι) (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ),
      Δ = Λ₁ ++ XItem.know M t :: Λ₂ → (xFrameList Λ₁).length = k →
      (∀ y : α τ, M ≠ Term.var y) → (∃ N : Term S α τ, XDiscardable Λ₁ M t Λ₂ N) →
      ∃ N : Term S α τ, XDiscardable Λ₁ M t Λ₂ N ∧
        XDiscardStar (Λ₁ ++ XItem.eqn [] N M :: Λ₂) Δ'

/-- The run itself. -/
theorem XPolicyRun.toStar {k : ℕ} {Δ Δ' : XSystem S α ι} (h : XPolicyRun k Δ Δ') :
    XDiscardStar Δ Δ' := h.1

/-- **More `Discard` at the end** keeps the clause, which speaks of the run's first step only. -/
theorem XPolicyRun.trans {k : ℕ} {Δ Δ' Δ'' : XSystem S α ι} (h : XPolicyRun k Δ Δ')
    (h' : XDiscardStar Δ' Δ'') : XPolicyRun k Δ Δ'' := by
  refine ⟨h.1.trans h', fun Λ₁ Λ₂ τ M t hΔ hlen hnv hdis => ?_⟩
  obtain ⟨N, hN, hrun⟩ := h.2 Λ₁ Λ₂ τ M t hΔ hlen hnv hdis
  exact ⟨N, hN, hrun.trans h'⟩

/-- **A run from a system where the clause asks nothing** respects it. -/
theorem xPolicyRun_of_not {k : ℕ} {Δ Δ' : XSystem S α ι}
    (hnot : ¬ ∃ (Λ₁ Λ₂ : XSystem S α ι) (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ)
      (N : Term S α τ), Δ = Λ₁ ++ XItem.know M t :: Λ₂ ∧ (xFrameList Λ₁).length = k ∧
        (∀ y : α τ, M ≠ Term.var y) ∧ XDiscardable Λ₁ M t Λ₂ N)
    (h : XDiscardStar Δ Δ') : XPolicyRun k Δ Δ' :=
  ⟨h, fun Λ₁ Λ₂ τ M t hΔ hlen hnv ⟨N, hN⟩ =>
    absurd ⟨Λ₁, Λ₂, τ, M, t, N, hΔ, hlen, hnv, hN⟩ hnot⟩

/-- **And a run that discards the rule at the cut first** respects it: the cut is pinned by its
position (`cut_unique_frame`), so the clause's quantifier meets the one decomposition the run was
made at. -/
theorem xPolicyRun_of_step {k : ℕ} {Δ Δ' Λ₁ Λ₂ : XSystem S α ι} {τ : S.Srt} {M N : Term S α τ}
    {t : Val S α ι τ} (hΔ : Δ = Λ₁ ++ XItem.know M t :: Λ₂) (hlen : (xFrameList Λ₁).length = k)
    (hN : XDiscardable Λ₁ M t Λ₂ N) (h : XDiscardStar (Λ₁ ++ XItem.eqn [] N M :: Λ₂) Δ') :
    XPolicyRun k Δ Δ' := by
  refine ⟨hΔ ▸ XDiscardStar.head hN.toStep h, fun Λ₁' Λ₂' τ' M' t' hΔ' hlen' _ _ => ?_⟩
  rw [hΔ] at hΔ'
  obtain ⟨rfl, hit, rfl⟩ := cut_unique_frame rfl rfl hΔ' (hlen.trans hlen'.symm)
  rw [XItem.know.injEq] at hit
  obtain ⟨rfl, hM, ht⟩ := hit
  rw [heq_eq_eq] at hM ht
  subst hM ht
  exact ⟨N, hN, h⟩

/-- A `Discard` step is a main rule of the procedure, and a priority rule. -/
theorem XDiscardStep.toMainStep {R : Rules S α} {Γ Δ : XSystem S α ι} (h : XDiscardStep Γ Δ) :
    XMainStep R Γ Δ := by
  cases h with
  | mk hded hN hprec => exact .discard hded hN hprec

theorem XDiscardStep.toPrioStep {Γ Δ : XSystem S α ι} (h : XDiscardStep Γ Δ) :
    XPrioStep Γ Δ := by
  cases h with
  | mk hded hN hprec => exact .discard hded hN hprec

/-- And such a run is a derivation. -/
theorem XDiscardStar.toTransStar {R : Rules S α} {Γ Θ : XSystem S α ι} (h : XDiscardStar Γ Θ) :
    XTransStar R Γ Θ := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.main hstep.toMainStep)

/-- **A `Discard` phase removes only environment rules**: every item of the system it starts from
that is not one is still there at the end. The thesis says it in passing — the steps between `Σ₂`
and `Σ'` "ne font que retirer des règles d'environnement" (procedure.tex:7222–7223) — and the
endgame spends it twice: on `𝒞`, `𝒩` and `σ`, which do not move, and on the equations of `Ψ`,
which is the premise `Ψρ ⊆ Ψ₂'`. -/
theorem mem_of_discardStar_of_ne_know {Γ Δ : XSystem S α ι} (h : XDiscardStar Γ Δ) :
    ∀ {it : XItem S α ι}, it ∈ Γ →
      (∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), it ≠ XItem.know M t) → it ∈ Δ := by
  induction h with
  | refl => exact fun hit _ => hit
  | @tail Δ Θ hrun hstep ih =>
    intro it hit hne
    have h1 := ih hit hne
    cases hstep with
    | @mk Γ₁ Γ₂ τ M N t hded hN hprec =>
      rcases List.mem_append.mp h1 with hc | hc
      · exact List.mem_append_left _ hc
      · rcases List.mem_cons.mp hc with heq | hc'
        · exact absurd heq (hne τ M t)
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hc')

/-- **And it adds none**: a rule of the system it ends at was one at the start. -/
theorem mem_know_of_discardStar {Γ Δ : XSystem S α ι} (h : XDiscardStar Γ Δ) :
    ∀ {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ},
      XItem.know M t ∈ Δ → XItem.know M t ∈ Γ := by
  induction h with
  | refl => exact fun hit => hit
  | @tail Δ Θ hrun hstep ih =>
    intro υ M₀ t₀ hit
    cases hstep with
    | @mk Γ₁ Γ₂ τ M N t hded hN hprec =>
      refine ih ?_
      rcases List.mem_append.mp hit with hc | hc
      · exact List.mem_append_left _ hc
      · rcases List.mem_cons.mp hc with heq | hc'
        · exact absurd heq (by simp)
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hc')

/-- **And it invents only equations**: an item of the system a `Discard` phase ends at was one at
the start, or is one of the equations the phase created. -/
theorem mem_or_eqn_of_discardStar {Γ Δ : XSystem S α ι} (h : XDiscardStar Γ Δ) :
    ∀ {it : XItem S α ι}, it ∈ Δ →
      it ∈ Γ ∨ ∃ (Zs : List (Sigma α)) (τ : S.Srt) (A B : Term S α τ),
        it = XItem.eqn Zs A B := by
  induction h with
  | refl => exact fun hit => Or.inl hit
  | @tail Δ Θ hrun hstep ih =>
    intro it hit
    cases hstep with
    | @mk Γ₁ Γ₂ τ M N t hded hN hprec =>
      rcases List.mem_append.mp hit with hc | hc
      · exact ih (List.mem_append_left _ hc)
      · rcases List.mem_cons.mp hc with heq | hc'
        · exact Or.inr ⟨[], τ, N, M, heq⟩
        · exact ih (List.mem_append_right _ (List.mem_cons_of_mem _ hc'))

/-- **So a constraint of the system it ends at was one at the start.** -/
theorem mem_ded_of_discardStar {Γ Δ : XSystem S α ι} (h : XDiscardStar Γ Δ) {τ : S.Srt}
    {X : α τ} {t : Val S α ι τ} (hit : XItem.ded X t ∈ Δ) : XItem.ded X t ∈ Γ := by
  rcases mem_or_eqn_of_discardStar h hit with hc | ⟨Zs, υ, A, B, heq⟩
  · exact hc
  · exact absurd heq (by simp)

/-- **And it adds no first-order variable to the values**: the equations it creates carry none. -/
theorem xValVars_subset_of_discardStar {Γ Δ : XSystem S α ι} (h : XDiscardStar Γ Δ) :
    xValVars Δ ⊆ xValVars Γ := by
  intro p hp
  obtain ⟨it, hit, hp'⟩ := Set.mem_iUnion₂.mp hp
  rcases mem_or_eqn_of_discardStar h hit with hc | ⟨Zs, υ, A, B, rfl⟩
  · exact Set.mem_biUnion hc hp'
  · exact absurd hp' (by simp [XItem.valVars])

/-- **`Discard` leaves the system pre-resolved**, which is §4.1.3's own remark: it replaces a rule
by an equation, and neither is a constraint — so neither covers anything. -/
theorem xPreResolved_discard {Γ Δ : XSystem S α ι} (hstep : XDiscardStep Γ Δ)
    (hpre : XPreResolved Γ) : XPreResolved Δ := by
  cases hstep with
  | @mk Γ₁ Γ₂ τ M N t hded hN hprec =>
    have hrest : XPreResolved (Γ₁ ++ Γ₂) := xPreResolved_remove hpre
    have hins := xPreResolved_insert (Δ := [XItem.eqn (ι := ι) [] N M]) hrest
      (fun jt hjt => by
        obtain rfl : jt = XItem.eqn (ι := ι) [] N M := by simpa using hjt
        trivial)
      (by simp)
      (fun jt hjt kt _ => by
        obtain rfl : jt = XItem.eqn (ι := ι) [] N M := by simpa using hjt
        rw [show XItem.covered (XItem.eqn (ι := ι) [] N M) = ∅ from by simp [XItem.covered]]
        exact disjoint_bot_left)
    simpa using hins

/-- **And so a whole run of them does.** -/
theorem xPreResolved_of_discardStar {Γ Γ' : XSystem S α ι} (hrun : XDiscardStar Γ Γ')
    (hpre : XPreResolved Γ) : XPreResolved Γ' := by
  induction hrun with
  | refl => exact hpre
  | tail _ hstep ih => exact xPreResolved_discard hstep ih

/-- A run of the pre-resolution rules is one of the priority rules. -/
theorem XPreStar.toPrioStar {Γ Γ' : XSystem S α ι} (h : XPreStar Γ Γ') : XPrioStar Γ Γ' := by
  induction h with
  | refl => exact .refl Γ
  | tail _ hstep ih => exact ih.tail (.pre hstep)

/-- And a `Discard` phase is one too. -/
theorem XDiscardStar.toPrioStar {Γ Γ' : XSystem S α ι} (h : XDiscardStar Γ Γ') :
    XPrioStar Γ Γ' := by
  induction h with
  | refl => exact .refl Γ
  | @tail Δ Θ _ hstep ih =>
    cases hstep with
    | @mk Δ₁ Δ₂ τ M N t hded hN hprec => exact ih.tail (.discard hded hN hprec)

/-- **So the phase a standard derivation runs — the pre-resolution rules to saturation, then
`Discard` — is a run of the priority rules**, which is the form §4.5's bounds are read along. -/
theorem XPrioStar.trans {Γ Δ Θ : XSystem S α ι} (h : XPrioStar Γ Δ) (h' : XPrioStar Δ Θ) :
    XPrioStar Γ Θ := by
  induction h' with
  | refl => exact h
  | tail _ hstep ih => exact ih.tail hstep

/-- Such a run is a derivation. -/
theorem XPreStar.toTransStar {R : Rules S α} {Γ Γ' : XSystem S α ι} (h : XPreStar Γ Γ') :
    XTransStar R Γ Γ' := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.pre hstep)

theorem XPrePlus.toTransStar {R : Rules S α} {Γ Γ' : XSystem S α ι} (h : XPrePlus Γ Γ') :
    XTransStar R Γ Γ' := by
  induction h with
  | single hstep => exact Relation.ReflTransGen.single (.pre hstep)
  | tail _ hstep ih => exact ih.tail (.pre hstep)

end Runs

/-! ## `cor:appl_relate`: the run that follows `Relate` -/

section AfterRelate

variable [DecidableEq (Sigma α)] [Nonempty ι] {Γ Γ' Δ : XSystem S α ι}

/-- **A pre-resolved system has nothing not pre-resolved**: the easy half of §4.3.1's remark, which
needs no well-formedness — two constraints on the same variable would have their covered variables
meet. -/
theorem xNps_eq_empty_of_preResolved (hpre : XPreResolved Δ) : xNps Δ = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro ⟨υ, u⟩ hp
  rcases hp with ⟨Y, hmem, hvaru⟩ | ⟨Y, Z, hY, hZ, hYZ⟩
  · obtain ⟨y, hy⟩ := hpre.varRhs _ hmem
    exact hvaru y hy
  · obtain ⟨y, hy'⟩ := hpre.varRhs _ hY
    have hy : u = fun _ => Term.var y := hy'
    obtain ⟨A, B, C, hsplit⟩ := exists_split hY hZ (by
      intro hc
      rw [XItem.ded.injEq] at hc
      exact hYZ (eq_of_heq hc.2.1))
    have hcov : (⟨υ, y⟩ : Sigma α) ∈ XItem.covered (XItem.ded Y u) := by
      rw [XItem.covered, hy]
      exact Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, by simp⟩
    rcases hsplit with h | h
    · exact Set.disjoint_left.mp (hpre.disj A B C _ _ h) hcov hcov
    · exact Set.disjoint_left.mp (hpre.disj A B C _ _ h) hcov hcov

/-- **What a block inserted into a pre-resolved system leaves not pre-resolved**: only the terms its
own constraints ask for. -/
theorem valsIn_xNps_insert {Δ : XSystem S α ι} {T : Set (XVal S α ι)}
    (hpre : XPreResolved (Γ₁ ++ Γ₂))
    (hblock : ∀ (υ : S.Srt) (Y : α υ) (u : Val S α ι υ), XItem.ded Y u ∈ Δ →
      ∀ i : ι, (⟨υ, u i⟩ : (ω : S.Srt) × Term S α ω) ∈ termSubs T) :
    ValsIn (xNps (Γ₁ ++ Δ ++ Γ₂)) T := by
  have hmid : ∀ (υ : S.Srt) (Y : α υ) (u : Val S α ι υ), XItem.ded Y u ∈ Γ₁ ++ Δ ++ Γ₂ →
      XItem.ded Y u ∈ Δ ∨ XItem.ded Y u ∈ Γ₁ ++ Γ₂ := by
    intro υ Y u hmem
    rcases List.mem_append.mp hmem with h | h
    · rcases List.mem_append.mp h with h' | h'
      · exact Or.inr (List.mem_append_left _ h')
      · exact Or.inl h'
    · exact Or.inr (List.mem_append_right _ h)
  rintro ⟨υ, u⟩ hp i
  rcases hp with ⟨Y, hmem, hvaru⟩ | ⟨Y, Z, hY, hZ, hYZ⟩
  · rcases hmid _ _ _ hmem with hΔ | hold
    · exact hblock _ Y _ hΔ i
    · obtain ⟨y, hy⟩ := hpre.varRhs _ hold
      exact absurd hy (hvaru y)
  · rcases hmid _ _ _ hY with hΔ | holdY
    · exact hblock _ Y _ hΔ i
    rcases hmid _ _ _ hZ with hΔ | holdZ
    · exact hblock _ Z _ hΔ i
    have hmem' : (⟨υ, u⟩ : XVal S α ι) ∈ xNps (Γ₁ ++ Γ₂) := Or.inr ⟨Y, Z, holdY, holdZ, hYZ⟩
    rw [xNps_eq_empty_of_preResolved hpre] at hmem'
    exact absurd hmem' (Set.notMem_empty _)

/-- **What a `Relate` step leaves**: exactly one value not pre-resolved — the one it published —
with exactly one constraint asking for it, and the same environment rules as before. These are the
three hypotheses `lem:nps`(ii) reads, and `lem:comp_prio`'s property (a) is what makes the first two
true: the published value is no variable, so no constraint of the pre-resolved system already asks
for it. -/
theorem single_of_relate {τ₀ : S.Srt} {X₀ : α τ₀} {M₀ : Term S α τ₀} {t₀ : Val S α ι τ₀}
    (hdec : Γ = Δ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀])
    (hpre : XPreResolved Δ) (ht₀ : XRule Δ M₀ t₀)
    (hΦ : ∀ (υ : S.Srt) (M : Term S α υ) (u : Val S α ι υ), XRule Δ M u →
      ∀ (i : ι) (y : α υ), u i ≠ Term.var y) :
    (∀ p ∈ xNps Γ, p = (⟨τ₀, t₀⟩ : XVal S α ι)) ∧
      (∀ Y Z : α τ₀, XItem.ded Y t₀ ∈ Γ → XItem.ded Z t₀ ∈ Γ → Y = Z) ∧
      ∀ (υ : S.Srt) (M : Term S α υ) (u : Val S α ι υ), XRule Γ M u →
        ∀ (i : ι) (y : α υ), u i ≠ Term.var y := by
  subst hdec
  have hvar : ∀ (i : ι) (y : α τ₀), t₀ i ≠ Term.var y := hΦ _ M₀ t₀ ht₀
  -- the constraints of the system `Relate` produced are those of `Δ` and the new one
  have hcases : ∀ (υ : S.Srt) (Y : α υ) (u : Val S α ι υ),
      XItem.ded Y u ∈ Δ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀] →
      XItem.ded Y u ∈ Δ ∨
        ((⟨υ, Y⟩ : Sigma α) = ⟨τ₀, X₀⟩ ∧ (⟨υ, u⟩ : XVal S α ι) = ⟨τ₀, t₀⟩) := by
    intro υ Y u hmem
    rcases List.mem_append.mp hmem with h | h
    · exact Or.inl h
    · rcases List.mem_cons.mp h with heq | h1
      · rw [XItem.ded.injEq] at heq
        obtain ⟨rfl, hY, hu⟩ := heq
        exact Or.inr ⟨by rw [eq_of_heq hY], by rw [eq_of_heq hu]⟩
      · rcases List.mem_cons.mp h1 with heq | h2
        · exact absurd heq (by simp)
        · rw [List.mem_singleton] at h2
          exact absurd h2 (by simp)
  -- so the only term it leaves not pre-resolved is `t₀`, and one constraint asks for it
  have hsingle : ∀ p ∈ xNps (Δ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀,
      XItem.norm t₀]), p = (⟨τ₀, t₀⟩ : XVal S α ι) := by
    rintro ⟨υ, u⟩ hp
    rcases hp with ⟨Y, hmem, hvaru⟩ | ⟨Y, Z, hY, hZ, hYZ⟩
    · rcases hcases _ _ _ hmem with hΔ | ⟨-, hu⟩
      · obtain ⟨y, hy⟩ := hpre.varRhs _ hΔ
        exact absurd hy (hvaru y)
      · exact hu
    · exfalso
      rcases hcases _ _ _ hY with hΔY | ⟨hYX, huY⟩
      · rcases hcases _ _ _ hZ with hΔZ | ⟨hZX, huZ⟩
        · have hmem' : (⟨υ, u⟩ : XVal S α ι) ∈ xNps Δ := Or.inr ⟨Y, Z, hΔY, hΔZ, hYZ⟩
          rw [xNps_eq_empty_of_preResolved hpre] at hmem'
          exact absurd hmem' (Set.notMem_empty _)
        · obtain ⟨y, hy⟩ := hpre.varRhs _ hΔY
          rw [Sigma.mk.injEq] at huZ
          obtain ⟨rfl, huZ'⟩ := huZ
          rw [eq_of_heq huZ'] at hy
          exact hvar (Classical.arbitrary ι) y (by rw [hy])
      · rcases hcases _ _ _ hZ with hΔZ | ⟨hZX, huZ⟩
        · obtain ⟨y, hy⟩ := hpre.varRhs _ hΔZ
          rw [Sigma.mk.injEq] at huY
          obtain ⟨rfl, huY'⟩ := huY
          rw [eq_of_heq huY'] at hy
          exact hvar (Classical.arbitrary ι) y (by rw [hy])
        · rw [Sigma.mk.injEq] at hYX hZX
          obtain ⟨rfl, hY'⟩ := hYX
          obtain ⟨-, hZ'⟩ := hZX
          exact hYZ ((eq_of_heq hY').trans (eq_of_heq hZ').symm)
  have hone : ∀ Y Z : α τ₀,
      XItem.ded Y t₀ ∈ Δ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀] →
      XItem.ded Z t₀ ∈ Δ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀] →
      Y = Z := by
    intro Y Z hY hZ
    have hnotΔ : ∀ W : α τ₀, XItem.ded W t₀ ∉ Δ := by
      intro W hW
      obtain ⟨y, hy⟩ := hpre.varRhs _ hW
      exact hvar (Classical.arbitrary ι) y (by rw [hy])
    rcases hcases _ _ _ hY with hΔY | ⟨hYX, -⟩
    · exact absurd hΔY (hnotΔ Y)
    rcases hcases _ _ _ hZ with hΔZ | ⟨hZX, -⟩
    · exact absurd hΔZ (hnotΔ Z)
    rw [Sigma.mk.injEq] at hYX hZX
    exact (eq_of_heq hYX.2).trans (eq_of_heq hZX.2).symm
  -- and its environment rules are those of `Δ`
  have hΦ' : ∀ (υ : S.Srt) (M : Term S α υ) (u : Val S α ι υ),
      XRule (Δ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) M u →
      ∀ (i : ι) (y : α υ), u i ≠ Term.var y := by
    intro υ M u hrule
    refine hΦ υ M u ?_
    rcases List.mem_append.mp hrule with h | h
    · exact h
    · rcases List.mem_cons.mp h with heq | h1
      · exact absurd heq (by simp)
      · rcases List.mem_cons.mp h1 with heq | h2
        · exact absurd heq (by simp)
        · rw [List.mem_singleton] at h2
          exact absurd h2 (by simp)
  exact ⟨hsingle, hone, hΦ'⟩

variable [Kinds S]

/-- **`cor:appl_relate`**: after a `Relate` step on a rule `M₀ ▷ t₀` of a pre-resolved system whose
rules all have non-variable values, the pre-resolution rules that follow leave only *strict*
subterms of `t₀`, instantiated, not pre-resolved. The first step is `lem:nps`(ii) — the system has
exactly one term not pre-resolved, the one `Relate` published, and one constraint asking for it —
and the rest is `lem:nps`(i), a subterm of a strict subterm being a strict subterm. -/
theorem xNps_strict_of_relate {τ₀ : S.Srt} {X₀ : α τ₀} {M₀ : Term S α τ₀} {t₀ : Val S α ι τ₀}
    (hwf : XSysWF (Δ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]))
    (hpre : XPreResolved Δ) (ht₀ : XRule Δ M₀ t₀)
    (hΦ : ∀ (υ : S.Srt) (M : Term S α υ) (u : Val S α ι υ), XRule Δ M u →
      ∀ (i : ι) (y : α υ), u i ≠ Term.var y)
    (hder : XPrePlus (Δ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) Γ') :
    ∃ μ : Subst S α α, ValsInStrict (xNps Γ') (valImg μ {(⟨τ₀, t₀⟩ : XVal S α ι)}) := by
  obtain ⟨hsingle, hone, hΦ'⟩ := single_of_relate (X₀ := X₀) (M₀ := M₀) rfl hpre ht₀ hΦ
  -- the first step is `lem:nps`(ii), the rest `lem:nps`(i)
  induction hder with
  | single hstep => exact xNps_strict_of_single hwf hsingle hone hΦ' hstep
  | tail _ hstep ih =>
    obtain ⟨μ, hstrict⟩ := ih
    obtain ⟨μ', hin⟩ := xNps_of_pre hstep
    refine ⟨compSo μ μ', ?_⟩
    rw [← valImg_comp]
    exact hin.trans_strict (hstrict.subst μ')

end AfterRelate

section Semantic

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-- **The semantic reading of `cor:appl_relate`**: what the run leaves not pre-resolved is, under an
assignment that absorbs the records, a *strict* subterm of the value the `Relate` step published.
This is the form the progression lemma uses it in — it is what confines the pre-resolution rules
that follow a `Relate` step to the subterms of one value, and so makes `Coalesce`'s semantic
condition hold wherever that rule applies syntactically.

The indices are where the encoding is more careful than the thesis: `ValsInStrict` relates a
component of one value to a component of *another*, so what comes out is a strict subterm of the
`j`-th component of `t₀` **read at the index `i` the left-hand side was read at**. For `ι = Unit`
that is the thesis' statement; for a bi-process it is the honest version of it. -/
theorem isProperSubterm_of_valsInStrict {T : Set (XVal S α ι)} {μ : Subst S α α}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {τ₀ : S.Srt} {t₀ : Val S α ι τ₀}
    (hlv : compFo μ lv = lv) (h : ValsInStrict T (valImg μ {(⟨τ₀, t₀⟩ : XVal S α ι)}))
    {p : XVal S α ι} (hp : p ∈ T) (i : ι) :
    ∃ j : ι, IsProperSubterm (Val.isubst lv p.2 i)
      ((t₀ j).subst fun υ y => lv υ y i) := by
  classical
  obtain ⟨q, hq, j, hsub⟩ := h p hp i
  obtain ⟨r, hr, rfl⟩ := hq
  obtain rfl : r = (⟨τ₀, t₀⟩ : XVal S α ι) := hr
  -- the unifier the run applied is absorbed, so it leaves the instances where they were
  have hcomp : ∀ {υ : S.Srt} (C : Term S α υ),
      (C.subst μ).subst (fun υ' y => lv υ' y i) = C.subst fun υ' y => lv υ' y i := by
    intro υ C
    rw [Term.subst_subst]
    exact Term.subst_congr fun r _ => congrFun (congrFun (congrFun hlv r.1) r.2) i
  refine ⟨j, ?_⟩
  have h1 : IsProperSubterm ((p.2 i).subst fun υ' y => lv υ' y i)
      (((t₀ j).subst μ).subst fun υ' y => lv υ' y i) := hsub.subst _
  rw [hcomp (t₀ j)] at h1
  exact h1

end Semantic

/-! ## `cor:appl_context`: the run that follows a `Context` rule -/

section AfterContext

variable [Kinds S] [DecidableEq (Sigma α)] {Γ₁ Γ₂ Γ' : XSystem S α ι} {μ : Subst S α α}
  {xs : List (Sigma α)} {τ₀ : S.Srt} {l : Term S α τ₀}

/-- Only the constraints of a `Context-1` block are constraints. -/
theorem ded_mem_block₁ (d : Decomp l) (Ys : (q : Sigma (Hole S α)) → α q.1)
    (rcp rcp' : Subst S (Hole S α) α) (r : Term S α τ₀) {υ : S.Srt} {Y : α υ}
    {u : Val S α ι υ} (h : XItem.ded Y u ∈ d.block₁ (ι := ι) Ys rcp rcp' r) :
    XItem.ded Y u ∈ d.constraints (ι := ι) Ys := by
  rw [Decomp.block₁] at h
  rcases List.mem_append.mp h with h1 | h1
  · rcases List.mem_append.mp h1 with h2 | h2
    · exact h2
    · obtain ⟨q, -, hq⟩ := List.mem_map.mp h2
      exact absurd hq (by simp)
  · rcases List.mem_cons.mp h1 with heq | h2
    · exact absurd heq (by simp)
    · rw [List.mem_singleton] at h2
      exact absurd h2 (by simp)

/-- And of a `Context-2` block. -/
theorem ded_mem_block₂ (d : Decomp l) (Ys : (q : Sigma (Hole S α)) → α q.1)
    (rcp : Subst S (Hole S α) α) (ctx' : Term S (Hole S α) τ₀) {υ : S.Srt} {Y : α υ}
    {u : Val S α ι υ} (h : XItem.ded Y u ∈ d.block₂ (ι := ι) Ys rcp ctx') :
    XItem.ded Y u ∈ d.constraints (ι := ι) Ys := by
  rw [Decomp.block₂] at h
  rcases List.mem_append.mp h with h1 | h1
  · rcases List.mem_append.mp h1 with h2 | h2
    · exact h2
    · obtain ⟨q, -, hq⟩ := List.mem_map.mp h2
      exact absurd hq (by simp)
  · rw [List.mem_singleton] at h1
    exact absurd h1 (by simp)

/-- The constraints a `Context` block inserts ask for variables of the rule's left-hand sides, which
the terms it normalises cover. -/
theorem termSubs_constraints (d : Decomp l) (Ys : (q : Sigma (Hole S α)) → α q.1)
    {υ : S.Srt} {Y : α υ} {u : Val S α ι υ} (h : XItem.ded Y u ∈ d.constraints (ι := ι) Ys)
    (i : ι) : (⟨υ, u i⟩ : (ω : S.Srt) × Term S α ω) ∈ termSubs (xNormVals (d.norms (ι := ι))) := by
  obtain ⟨q, hq, heq⟩ := List.mem_map.mp h
  rw [XItem.ded.injEq] at heq
  obtain ⟨rfl, -, hu⟩ := heq
  obtain ⟨p, hp, y, hy, hyp⟩ := d.ysVar q hq
  refine ⟨⟨p.1, fun _ => p.2⟩, List.mem_map.mpr ⟨p, hp, rfl⟩, i, ?_⟩
  have hui : u i = q.2 := by rw [← eq_of_heq hu]
  have h1 := mem_subterms_of_mem_varFinset (σ := (Term.idSubst : Subst S α α)) hyp
  rw [Term.subst_id] at h1
  dsimp only
  rw [hui, hy]
  exact h1

/-- And the unifier's images are subterms of those terms, instantiated. -/
theorem valsIn_varImg_context (d : Decomp l) {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset) :
    ValsIn (varImg μ xs) (valImg μ (xNormVals (d.norms (ι := ι)))) := by
  rintro p ⟨r, hr, rfl⟩ i
  obtain ⟨q, hq, hcase⟩ := hxs r hr
  refine ⟨⟨q.1, Val.isubst (diag μ) fun _ => q.2⟩,
    mem_valImg (p := (⟨q.1, fun _ => q.2⟩ : XVal S α ι)) (List.mem_map.mpr ⟨q, hq, rfl⟩), ?_⟩
  rcases hcase with hv | hv
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
    refine ⟨j, ?_⟩
    dsimp only
    rw [← hunif q hq, isubst_diag_apply]
    exact mem_subterms_of_mem_varFinset (Finset.mem_coe.mp hj)
  · refine ⟨i, ?_⟩
    dsimp only
    rw [isubst_diag_apply]
    exact mem_subterms_of_mem_varFinset (Finset.mem_coe.mp hv)

variable [Nonempty ι]

/-- **The `Context` step itself**: what it leaves not pre-resolved is covered by the terms it
normalises — the left-hand sides of the rule it cut. -/
theorem valsIn_xNps_context (d : Decomp l) (Ys : (q : Sigma (Hole S α)) → α q.1)
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {Δ : XSystem S α ι}
    (hpre : XPreResolved (Γ₁ ++ Γ₂))
    (hblock : ∀ (υ : S.Srt) (Y : α υ) (u : Val S α ι υ), XItem.ded Y u ∈ Δ →
      XItem.ded Y u ∈ d.constraints (ι := ι) Ys)
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2) :
    ValsIn (xNps (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂) ++ xRecordsFo xs μ))
      (valImg μ (xNormVals (d.norms (ι := ι)))) := by
  have hrec : xNps (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂) ++ xRecordsFo xs μ)
      ⊆ xNps (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂)) := by
    refine xNps_mono_ded fun υ Y u hmem => ?_
    rcases List.mem_append.mp hmem with h | h
    · exact h
    · obtain ⟨q, -, hq⟩ := List.mem_map.mp h
      exact absurd hq (by simp)
  have hins : ValsIn (xNps (Γ₁ ++ Δ ++ Γ₂)) (xNormVals (d.norms (ι := ι))) :=
    valsIn_xNps_insert hpre fun υ Y u hmem =>
      termSubs_constraints d Ys (hblock _ _ _ hmem)
  intro p hp i
  rcases (xNps_xSubstFo hsupp) (hrec hp) with hcase | hcase
  · obtain ⟨q, hq, rfl⟩ := hcase
    exact (hins.subst μ) _ (mem_valImg hq) i
  · exact valsIn_varImg_context d hunif hxs _ hcase i

/-- **`cor:appl_context`'s first conclusion**: and the pre-resolution rules that follow keep it so,
since each of them leaves not pre-resolved only instances of what was not pre-resolved before. -/
theorem xNps_of_context (d : Decomp l) (Ys : (q : Sigma (Hole S α)) → α q.1)
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {Δ : XSystem S α ι}
    (hpre : XPreResolved (Γ₁ ++ Γ₂))
    (hblock : ∀ (υ : S.Srt) (Y : α υ) (u : Val S α ι υ), XItem.ded Y u ∈ Δ →
      XItem.ded Y u ∈ d.constraints (ι := ι) Ys)
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hder : XPreStar (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂) ++ xRecordsFo xs μ) Γ') :
    ∃ μ' : Subst S α α, ValsIn (xNps Γ') (valImg μ' (xNormVals (d.norms (ι := ι)))) := by
  induction hder with
  | refl => exact ⟨μ, valsIn_xNps_context d Ys hpre hblock hunif hxs hsupp⟩
  | tail _ hstep ih =>
    obtain ⟨μ', hin⟩ := ih
    obtain ⟨μ'', hin'⟩ := xNps_of_pre hstep
    refine ⟨compSo μ' μ'', ?_⟩
    rw [← valImg_comp]
    exact hin'.trans (hin.subst μ'')

end AfterContext



/-! ## Normality under the assignment

`prop:inv_calN` says that everything the system leaves not pre-resolved, and everything its records
bind, is a subterm of a term of `𝒩`. A solution makes `𝒩`'s terms `R`-reduced, so it makes all of
those reduced too — which is the observation `lem:comp_coalesce`'s proof opens with, and what lets
the progression lemma read `Rfun` at reduced values only.
-/

section Normal

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ : XSystem S α ι}

/-- **A normalised value of a satisfied system is normal** under the assignment. -/
theorem normal_of_mem_norm (hsat : XSatBy E R false rc lv Γ) {τ : S.Srt} {t : Val S α ι τ}
    (hit : XItem.norm t ∈ Γ) (i : ι) : Normal R (Val.isubst lv t i) := by
  obtain ⟨pre, -, hok⟩ := XRunsFrom.exists_ok_of_mem hsat _ hit
  exact hok i

/-- **And so is every term a record binds**, which is `prop:inv_calN` read under the assignment: the
records of `σ` are subterms of the normalised terms, and a subterm of a normal term is normal. The
indices are where the encoding asks a shade more than the thesis — `st(𝒩)` is a set of *terms*, so
the invariant relates a component of a value to a component of *another*, and the two have to be
brought to the same index. `hdiag` is what does it: the normalised values a procedure system carries
are diagonal, `𝒩` being a set of terms in the first place. -/
theorem normal_of_mem_solFo (hsat : XSatBy E R false rc lv Γ) (hnps : XNpsOk Γ)
    (hdiag : ∀ {υ : S.Srt} (u : Val S α ι υ), XItem.norm u ∈ Γ → ∀ i j : ι, u i = u j)
    {τ : S.Srt} {x : α τ} {t : Val S α ι τ} (hit : XItem.solFo x t ∈ Γ) (i : ι) :
    Normal R (Val.isubst lv t i) := by
  obtain ⟨u, hu, i', hsub⟩ := hnps.sol ⟨τ, t⟩ ⟨x, hit⟩ i
  rw [hdiag u.2 hu i' i] at hsub
  exact normal_of_mem_subterms (normal_of_mem_norm hsat hu i)
    (Term.mem_subterms_subst (fun υ z => lv υ z i) hsub)

/-- **And so is every value the system leaves not pre-resolved**, which is the observation
`lem:comp_coalesce`'s proof opens with: "`tλ` est bien `R`-réduit du fait que `θ,λ ⊨ Σ` et `t ∈
nps(Σ) ⊆ st(𝒩)`". It is why `Coalesce`'s semantic condition asks for nothing about the *rules*: the
thesis' `Rfun` is read at closed `R`-reduced values only, and the values the rule fires at are
reduced for this reason. -/
theorem normal_of_mem_xNps (hsat : XSatBy E R false rc lv Γ) (hnps : XNpsOk Γ)
    (hdiag : ∀ {υ : S.Srt} (u : Val S α ι υ), XItem.norm u ∈ Γ → ∀ i j : ι, u i = u j)
    {q : XVal S α ι} (hq : q ∈ xNps Γ) (i : ι) : Normal R (Val.isubst lv q.2 i) := by
  obtain ⟨u, hu, i', hsub⟩ := hnps.nps q hq i
  rw [hdiag u.2 hu i' i] at hsub
  exact normal_of_mem_subterms (normal_of_mem_norm hsat hu i)
    (Term.mem_subterms_subst (fun υ z => lv υ z i) hsub)

end Normal

end Procedure
