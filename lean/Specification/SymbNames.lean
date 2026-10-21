import Specification.Symbolic
import Specification.Renaming

/-!
# Renaming names in the symbolic semantics: the name half of `lem:renom_sem_symb`

`Specification/SymbRename.lean` proves the *variable* half of `lem:renom_sem_symb` — a bijection of
the variables acts on everything and the symbolic semantics is compatible with it. This file does
the same for the *names*, with `Renaming S` of §3.1.1, the permutation of symbols that maps names to
names of the same sort and fixes everything else, whose action on terms is chapter 2's replacement
of free constants.

Names behave better than variables here, for two reasons. A *recipe* is a public term, and names are
not public, so a renaming leaves the recipes of a solution alone; and the side conditions of (recv)
and (send) are about variables, so a renaming of names does not touch them. What has to be
transported is the freshness condition of (new), exactly as in `lem:renom_sem2`
(`Transition.rename`).

Together with `Specification/Replay.lean`, which shows the variables (recv) and (send) choose to be
immaterial up to renaming, this closes the third counting fact behind `th:dec_sem_symb` and
`th:dec_access` at the level of the *choices*. The payoff is at the end of the file:
`SymbConfig.NamesIn` is `def:config`'s name invariant extended to the constraint system,
`SymbTransition.namesIn` shows the semantics keeps it, and under it `exists_rename_new` says two
(new) steps on the same process reach configurations that differ by a renaming — hence
`symbDivergesStar_new_iff`, the two lead to a divergent configuration along the same runs, so the
search may fix one fresh name per (new). Counting the successors themselves would still need to
enumerate them and quotient.
-/

namespace Specification

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι ι' : Type} [Kinds S]

/-! ## Renaming an item and a system -/

/-- A renaming acts on an item through its values: the parameter and the variable of a `ded` are
variables, which a renaming of names does not touch. -/
noncomputable def Item.rename (ρ : Renaming S) : Item S α ι → Item S α ι
  | .pub w t => .pub w (Val.rename ρ t)
  | .ded x => .ded x
  | .eq u v => .eq (Val.rename ρ u) (Val.rename ρ v)
  | .neq u v => .neq (Val.rename ρ u) (Val.rename ρ v)

/-- And on a system, item by item. -/
noncomputable def csRename (ρ : Renaming S) (Γ : CSystem S α ι) : CSystem S α ι :=
  Γ.map (Item.rename ρ)

@[simp] theorem csRename_nil (ρ : Renaming S) : csRename ρ ([] : CSystem S α ι) = [] := rfl

@[simp] theorem csRename_append (ρ : Renaming S) (Γ Δ : CSystem S α ι) :
    csRename ρ (Γ ++ Δ) = csRename ρ Γ ++ csRename ρ Δ := List.map_append ..

@[simp] theorem csRename_singleton (ρ : Renaming S) (it : Item S α ι) :
    csRename ρ [it] = [Item.rename ρ it] := rfl

@[simp] theorem Item.rename_symm_rename (ρ : Renaming S) (it : Item S α ι) :
    Item.rename (ρ.symm) (Item.rename ρ it) = it := by
  have hval : ∀ {τ : S.Srt} (u : Val S α ι τ),
      Val.rename ρ.symm (Val.rename ρ u) = u :=
    fun u => funext fun i => renameTerm_symm_renameTerm ρ (u i)
  cases it with
  | pub w t => rw [Item.rename, Item.rename, hval]
  | ded x => rfl
  | eq u v => rw [Item.rename, Item.rename, hval, hval]
  | neq u v => rw [Item.rename, Item.rename, hval, hval]

@[simp] theorem csRename_symm_csRename (ρ : Renaming S) (Γ : CSystem S α ι) :
    csRename ρ.symm (csRename ρ Γ) = Γ := by
  simp only [csRename, List.map_map, Function.comp_def, Item.rename_symm_rename]
  exact List.map_id Γ

/-- The renaming leaves the variables of a system alone, so it publishes the same parameters. -/
@[simp] theorem csPars_csRename (ρ : Renaming S) (Γ : CSystem S α ι) :
    csPars (csRename ρ Γ) = csPars Γ := by
  induction Γ using List.reverseRecOn with
  | nil => rfl
  | append_singleton Γ it ih =>
    rw [csRename_append, csRename_singleton, csPars_append, csPars_append, ih]
    cases it <;> rfl

@[simp] theorem csBound_csRename (ρ : Renaming S) (Γ : CSystem S α ι) :
    csBound (csRename ρ Γ) = csBound Γ := by
  induction Γ using List.reverseRecOn with
  | nil => rfl
  | append_singleton Γ it ih =>
    rw [csRename_append, csRename_singleton, csBound_append, csBound_append, ih]
    cases it <;> rfl

@[simp] theorem csDed_csRename (ρ : Renaming S) (Γ : CSystem S α ι) :
    csDed (csRename ρ Γ) = csDed Γ := by
  induction Γ using List.reverseRecOn with
  | nil => rfl
  | append_singleton Γ it ih =>
    rw [csRename_append, csRename_singleton, csDed_append, csDed_append, ih]
    cases it <;> rfl

/-- Renaming commutes with reindexing, so it commutes with the two projections. -/
@[simp] theorem csRename_csMap (ρ : Renaming S) (f : ι' → ι) (Γ : CSystem S α ι) :
    csRename ρ (csMap f Γ) = csMap f (csRename ρ Γ) := by
  simp only [csRename, csMap, List.map_map, Function.comp_def]
  refine List.map_congr_left fun it _ => ?_
  cases it <;> rfl

/-- The test that S-equivalence appends has no names in it. -/
@[simp] theorem csRename_sTest (ρ : Renaming S) {τ : S.Srt} (x y : α τ) :
    csRename ρ (sTest (α := α) (ι := ι) x y) = sTest x y := by
  rw [sTest, csRename]
  simp only [List.map_cons, List.map_nil, Item.rename, Val.rename_const, renameTerm_var]

/-! ## Renaming does not touch variables or publicity -/

theorem pubTerm_renameTerm_iff (ρ : Renaming S) {τ : S.Srt} {t : Term S α τ} :
    PubTerm (renameTerm ρ t) ↔ PubTerm t := by
  constructor
  · intro h
    have h1 : renameTerm ρ.symm (renameTerm ρ t) = t := renameTerm_symm_renameTerm ρ t
    rw [renameTerm_of_pub ρ.symm h] at h1
    rw [← h1]
    exact h
  · intro h
    rw [renameTerm_of_pub ρ h]
    exact h

@[simp] theorem varFinset_renameTerm [DecidableEq (Sigma α)] (ρ : Renaming S) {τ : S.Srt}
    (t : Term S α τ) : (renameTerm ρ t).varFinset = t.varFinset := by
  induction t with
  | var x => rfl
  | app f hf ts ih =>
    by_cases hnm : Kinds.Nm f
    · subst hf
      rw [renameTerm_app_nm ρ hnm]
      have h0 : ∀ (g : S.Op) (hg : Kinds.Nm g) (h : S.resSort g = S.resSort f)
          (us : (i : Fin (S.arity g)) → Term S α (S.argSort g i)),
          (Term.app g h us : Term S α (S.resSort f)).varFinset = ∅ := by
        intro g hg h us
        rw [Term.varFinset_app]
        refine Finset.eq_empty_of_forall_notMem fun q hq => ?_
        rw [Finset.mem_biUnion] at hq
        obtain ⟨i, -, -⟩ := hq
        exact (Fin.cast (Kinds.nm_arity g hg) i).elim0
      rw [nameTerm, constTerm, h0 _ (ρ.nm f hnm) _ _, h0 _ hnm _ ts]
    · rw [renameTerm_app_not_nm ρ hnm, Term.varFinset_app, Term.varFinset_app]
      exact Finset.biUnion_congr rfl fun i _ => ih i

/-- The inverse of the inverse renaming. -/
@[simp] theorem Renaming.symm_symm (ρ : Renaming S) : ρ.symm.symm = ρ := rfl

/-- A renaming undoes its inverse. -/
@[simp] theorem renameTerm_rename_symm (ρ : Renaming S) {τ : S.Srt} (t : Term S α τ) :
    renameTerm ρ (renameTerm ρ.symm t) = t := by
  have h := renameTerm_symm_renameTerm (α := α) ρ.symm t
  rwa [Renaming.symm_symm] at h

/-! ## Renaming the first-order solution -/

section Fo

/-- The renaming, on a substitution of recipes. -/
noncomputable def renameSubst (ρ : Renaming S) (θ : Subst S α α) : Subst S α α :=
  fun τ x => renameTerm ρ (θ τ x)

@[simp] theorem renameSubst_symm_renameSubst (ρ : Renaming S) (θ : Subst S α α) :
    renameSubst ρ.symm (renameSubst ρ θ) = θ :=
  funext fun τ => funext fun x => renameTerm_symm_renameTerm ρ (θ τ x)

theorem isubst_rename (ρ : Renaming S) (ρ' : ∀ τ : S.Srt, α τ → Val S α ι τ) {τ : S.Srt}
    (u : Val S α ι τ) :
    Val.isubst (fun υ y => Val.rename ρ (ρ' υ y)) (Val.rename ρ u)
      = Val.rename ρ (Val.isubst ρ' u) :=
  funext fun i => (renameTerm_subst ρ (u i) _).symm

theorem dsubst_rename (ρ : Renaming S) (ρ' : ∀ τ : S.Srt, α τ → Val S α ι τ) {τ : S.Srt}
    (M : Term S α τ) :
    dsubst (fun υ y => Val.rename ρ (ρ' υ y)) (renameTerm ρ M)
      = Val.rename ρ (dsubst ρ' M) :=
  funext fun _ => (renameTerm_subst ρ M _).symm

variable [DecidableEq (Sigma α)]

/-- **The first-order solution of a renamed system is the renamed first-order solution.** -/
theorem fo_csRename (ρ : Renaming S) {θ : Subst S α α} : ∀ {Γ : CSystem S α ι},
    fo (renameSubst ρ θ) (csRename ρ Γ) = fun τ x => Val.rename ρ (fo θ Γ τ x) := by
  intro Γ
  induction Γ using List.reverseRecOn with
  | nil => rfl
  | append_singleton Γ it ih =>
    cases it with
    | pub w t =>
      rw [csRename_append, csRename_singleton, Item.rename, fo_append_pub, fo_append_pub, ih,
        isubst_rename]
      funext τ x
      by_cases hx : (⟨τ, x⟩ : Sigma α) = ⟨_, w⟩
      · obtain ⟨rfl, hx'⟩ := Sigma.ext_iff.mp hx
        obtain rfl := eq_of_heq hx'
        rw [updSubst_self, updSubst_self]
      · rw [updSubst_of_ne _ _ _ _ hx, updSubst_of_ne _ _ _ _ hx]
    | ded y =>
      rw [csRename_append, csRename_singleton, Item.rename, fo_append_ded, fo_append_ded, ih]
      funext τ x
      by_cases hx : (⟨τ, x⟩ : Sigma α) = ⟨_, y⟩
      · obtain ⟨rfl, hx'⟩ := Sigma.ext_iff.mp hx
        obtain rfl := eq_of_heq hx'
        rw [updSubst_self, updSubst_self, renameSubst, dsubst_rename]
      · rw [updSubst_of_ne _ _ _ _ hx, updSubst_of_ne _ _ _ _ hx]
    | eq u v =>
      rw [csRename_append, csRename_singleton, Item.rename, fo_append_eq, fo_append_eq, ih]
    | neq u v =>
      rw [csRename_append, csRename_singleton, Item.rename, fo_append_neq, fo_append_neq, ih]

end Fo

/-! ## Renaming preserves solutions, satisfiability and S-equivalence -/

section Conv

variable [∀ τ : S.Srt, Infinite (α τ)] {E : Rules S α}

theorem Val.eqv_rename_iff (ρ : Renaming S) (hfree : FreeNames E) {τ : S.Srt}
    {u v : Val S α ι τ} : Val.Eqv E (Val.rename ρ u) (Val.rename ρ v) ↔ Val.Eqv E u v :=
  ⟨fun h i => (conv_renameTerm_iff ρ hfree).mp (h i),
    fun h i => (conv_renameTerm_iff ρ hfree).mpr (h i)⟩

theorem Val.neqv_rename_iff (ρ : Renaming S) (hfree : FreeNames E) {τ : S.Srt}
    {u v : Val S α ι τ} : Val.Neqv E (Val.rename ρ u) (Val.rename ρ v) ↔ Val.Neqv E u v :=
  ⟨fun h i hc => h i ((conv_renameTerm_iff ρ hfree).mpr hc),
    fun h i hc => h i ((conv_renameTerm_iff ρ hfree).mp hc)⟩

end Conv

section Sol

variable [DecidableEq (Sigma α)]

theorem recipe_csRename (ρ : Renaming S) {Γ : CSystem S α ι} {τ : S.Srt} {M : Term S α τ} :
    Recipe (csRename ρ Γ) (renameTerm ρ M) ↔ Recipe Γ M := by
  rw [Recipe, Recipe, csPars_csRename, pubTerm_renameTerm_iff, varFinset_renameTerm]

variable [∀ τ : S.Srt, Infinite (α τ)] {E : Rules S α} {θ : Subst S α α}

theorem itemOk_csRename (ρ : Renaming S) (hfree : FreeNames E) {Γ : CSystem S α ι}
    {it : Item S α ι} :
    ItemOk E (renameSubst ρ θ) (csRename ρ Γ) (Item.rename ρ it) ↔ ItemOk E θ Γ it := by
  cases it with
  | pub w t => exact Iff.rfl
  | ded x => rw [Item.rename, ItemOk, ItemOk, renameSubst, recipe_csRename]
  | eq u v =>
    rw [Item.rename, ItemOk, ItemOk, fo_csRename, isubst_rename, isubst_rename,
      Val.eqv_rename_iff ρ hfree]
  | neq u v =>
    rw [Item.rename, ItemOk, ItemOk, fo_csRename, isubst_rename, isubst_rename,
      Val.neqv_rename_iff ρ hfree]

/-- **Renaming the names of a system renames its solutions.** -/
theorem Sol_csRename (ρ : Renaming S) (hfree : FreeNames E) {Γ : CSystem S α ι} :
    Sol E (csRename ρ Γ) (renameSubst ρ θ) ↔ Sol E Γ θ := by
  induction Γ using List.reverseRecOn with
  | nil => simp
  | append_singleton Γ it ih =>
    rw [csRename_append, csRename_singleton, Sol_snoc, Sol_snoc, ih,
      itemOk_csRename ρ hfree]

theorem satisfiable_csRename (ρ : Renaming S) (hfree : FreeNames E) {Γ : CSystem S α ι} :
    Satisfiable E (csRename ρ Γ) ↔ Satisfiable E Γ := by
  constructor
  · rintro ⟨θ', hθ⟩
    refine ⟨renameSubst ρ.symm θ', ?_⟩
    have h1 : renameSubst ρ (renameSubst ρ.symm θ') = θ' :=
      funext fun τ => funext fun x => renameTerm_rename_symm ρ (θ' τ x)
    rw [← Sol_csRename ρ hfree, h1]
    exact hθ
  · rintro ⟨θ', hθ⟩
    exact ⟨renameSubst ρ θ', (Sol_csRename ρ hfree).mpr hθ⟩

theorem cEquiv_csRename (ρ : Renaming S) (hfree : FreeNames E) {Γ₁ Γ₂ : CSystem S α ι} :
    CEquiv E (csRename ρ Γ₁) (csRename ρ Γ₂) ↔ CEquiv E Γ₁ Γ₂ := by
  constructor
  · intro h θ'
    rw [← Sol_csRename ρ hfree (Γ := Γ₁), ← Sol_csRename ρ hfree (Γ := Γ₂)]
    exact h _
  · intro h θ'
    have h1 := h (renameSubst ρ.symm θ')
    have h2 : renameSubst ρ (renameSubst ρ.symm θ') = θ' :=
      funext fun τ => funext fun x => renameTerm_rename_symm ρ (θ' τ x)
    rw [← Sol_csRename ρ hfree (Γ := Γ₁), ← Sol_csRename ρ hfree (Γ := Γ₂), h2] at h1
    exact h1

/-- **And its S-equivalence**: the test S-equivalence appends has no names in it. -/
theorem sEquiv_csRename (ρ : Renaming S) (hfree : FreeNames E) {Γ₁ Γ₂ : CSystem S α ι} :
    SEquiv E (csRename ρ Γ₁) (csRename ρ Γ₂) ↔ SEquiv E Γ₁ Γ₂ := by
  constructor
  · intro h τ x y hxy hx₁ hy₁ hx₂ hy₂
    have h1 := h τ x y hxy (by rwa [csBound_csRename]) (by rwa [csBound_csRename])
      (by rwa [csBound_csRename]) (by rwa [csBound_csRename])
    rw [← csRename_sTest ρ x y, ← csRename_append, ← csRename_append,
      cEquiv_csRename ρ hfree] at h1
    exact h1
  · intro h τ x y hxy hx₁ hy₁ hx₂ hy₂
    rw [csBound_csRename] at hx₁ hy₁ hx₂ hy₂
    have h1 := h τ x y hxy hx₁ hy₁ hx₂ hy₂
    rw [← cEquiv_csRename ρ hfree, csRename_append, csRename_append, csRename_sTest] at h1
    exact h1

end Sol

/-! ## A renaming that fixes a configuration's names fixes it -/

/-- A renaming fixing the names of a term fixes the term. -/
theorem renameTerm_eq_self_of_namesIn (ρ : Renaming S) {F : Finset S.Op}
    (hfix : ∀ f ∈ F, ρ.perm f = f) : ∀ {τ : S.Srt} {t : Term S α τ}, NamesIn F t →
      renameTerm ρ t = t := by
  intro τ t
  induction t with
  | var x => intro _; rfl
  | app f hf ts ih =>
    intro ht
    by_cases hnm : Kinds.Nm f
    · subst hf
      obtain rfl : ts = fun i => (Fin.cast (Kinds.nm_arity f hnm) i).elim0 :=
        funext fun i => (Fin.cast (Kinds.nm_arity f hnm) i).elim0
      rw [renameTerm_app_nm' ρ hnm]
      refine app_eq_app_of_eq ?_ (Kinds.nm_arity f hnm) _ _ _ _
      exact hfix f (ht f hnm (Occurs.head rfl _))
    · rw [renameTerm_app_not_nm ρ hnm]
      refine congrArg _ (funext fun i => ih i fun g hg hocc => ?_)
      exact ht g hg (Occurs.arg ts i hocc)

/-- The same for a value. -/
theorem Val.rename_eq_self_of_namesIn (ρ : Renaming S) {N : ι → Finset S.Op}
    (hfix : ∀ (i : ι), ∀ f ∈ N i, ρ.perm f = f) {τ : S.Srt} {u : Val S α ι τ}
    (hu : u.NamesIn N) : Val.rename ρ u = u :=
  funext fun i => renameTerm_eq_self_of_namesIn ρ (hfix i) (hu i)

/-- And for a process. -/
theorem Proc.rename_eq_self_of_namesIn (ρ : Renaming S) {N : ι → Finset S.Op}
    (hfix : ∀ (i : ι), ∀ f ∈ N i, ρ.perm f = f) : ∀ {P : Proc S α ι}, P.NamesIn N →
      P.rename ρ = P := by
  intro P
  induction P with
  | nil => intro _; rfl
  | par P Q ihP ihQ => intro h; rw [Proc.rename_par, ihP h.1, ihQ h.2]
  | repl P ih => intro h; rw [Proc.rename_repl, ih h]
  | input u x P ih =>
    intro h
    rw [Proc.rename_input, Val.rename_eq_self_of_namesIn ρ hfix h.1, ih h.2]
  | output u v P ih =>
    intro h
    rw [Proc.rename_output, Val.rename_eq_self_of_namesIn ρ hfix h.1,
      Val.rename_eq_self_of_namesIn ρ hfix h.2.1, ih h.2.2]
  | ite u v P Q ihP ihQ =>
    intro h
    rw [Proc.rename_ite, Val.rename_eq_self_of_namesIn ρ hfix h.1,
      Val.rename_eq_self_of_namesIn ρ hfix h.2.1, ihP h.2.2.1, ihQ h.2.2.2]
  | new x P ih => intro h; rw [Proc.rename_new, ih h]
  | wait P ih => intro h; rw [Proc.rename_wait, ih h]

/-- The names an item mentions. -/
def Item.NamesIn (N : ι → Finset S.Op) : Item S α ι → Prop
  | .pub _ t => t.NamesIn N
  | .ded _ => True
  | .eq u v => u.NamesIn N ∧ v.NamesIn N
  | .neq u v => u.NamesIn N ∧ v.NamesIn N

/-- And those a system mentions. -/
def csNamesIn (N : ι → Finset S.Op) (Γ : CSystem S α ι) : Prop :=
  ∀ it ∈ Γ, Item.NamesIn N it

theorem csRename_eq_self_of_namesIn (ρ : Renaming S) {N : ι → Finset S.Op}
    (hfix : ∀ (i : ι), ∀ f ∈ N i, ρ.perm f = f) {Γ : CSystem S α ι} (hΓ : csNamesIn N Γ) :
    csRename ρ Γ = Γ := by
  rw [csRename]
  refine (List.map_congr_left fun it hit => ?_).trans (List.map_id Γ)
  have h := hΓ it hit
  simp only [id_eq]
  cases it with
  | pub w t => rw [Item.rename, Val.rename_eq_self_of_namesIn ρ hfix h]
  | ded x => rfl
  | eq u v =>
    rw [Item.rename, Val.rename_eq_self_of_namesIn ρ hfix h.1,
      Val.rename_eq_self_of_namesIn ρ hfix h.2]
  | neq u v =>
    rw [Item.rename, Val.rename_eq_self_of_namesIn ρ hfix h.2,
      Val.rename_eq_self_of_namesIn ρ hfix h.1]

/-- Recording more names keeps an item's names recorded. -/
theorem Item.NamesIn.mono {N N' : ι → Finset S.Op} (hsub : ∀ i, N i ⊆ N' i) :
    ∀ {it : Item S α ι}, it.NamesIn N → it.NamesIn N'
  | .pub _ _, h => fun i m hm hocc => hsub i (h i m hm hocc)
  | .ded _, _ => trivial
  | .eq _ _, h => ⟨fun i m hm hocc => hsub i (h.1 i m hm hocc),
      fun i m hm hocc => hsub i (h.2 i m hm hocc)⟩
  | .neq _ _, h => ⟨fun i m hm hocc => hsub i (h.1 i m hm hocc),
      fun i m hm hocc => hsub i (h.2 i m hm hocc)⟩

theorem csNamesIn.mono {N N' : ι → Finset S.Op} (hsub : ∀ i, N i ⊆ N' i) {Γ : CSystem S α ι}
    (h : csNamesIn N Γ) : csNamesIn N' Γ := fun it hit => (h it hit).mono hsub

@[simp] theorem csNamesIn_append {N : ι → Finset S.Op} {Γ Δ : CSystem S α ι} :
    csNamesIn N (Γ ++ Δ) ↔ csNamesIn N Γ ∧ csNamesIn N Δ := by
  simp only [csNamesIn, List.mem_append]
  exact ⟨fun h => ⟨fun it hit => h it (Or.inl hit), fun it hit => h it (Or.inr hit)⟩,
    fun h it hit => hit.elim (h.1 it) (h.2 it)⟩

/-! ## The identity renaming -/

/-- A renaming that fixes every symbol fixes every term. -/
theorem renameTerm_eq_self_of_fix (ρ : Renaming S) (hfix : ∀ f, ρ.perm f = f) :
    ∀ {τ : S.Srt} (t : Term S α τ), renameTerm ρ t = t := by
  intro τ t
  induction t with
  | var x => rfl
  | app f hf ts ih =>
    by_cases hnm : Kinds.Nm f
    · subst hf
      obtain rfl : ts = fun i => (Fin.cast (Kinds.nm_arity f hnm) i).elim0 :=
        funext fun i => (Fin.cast (Kinds.nm_arity f hnm) i).elim0
      rw [renameTerm_app_nm' ρ hnm]
      refine app_eq_app_of_eq ?_ (Kinds.nm_arity f hnm) _ _ _ _
      exact hfix f
    · rw [renameTerm_app_not_nm ρ hnm]
      exact congrArg _ (funext fun i => ih i)

/-- The identity renaming, the witness that `≅nam` is reflexive. -/
def Renaming.id : Renaming S where
  perm := Equiv.refl _
  nm _ hn := hn
  resSort _ _ := rfl
  fix _ _ := rfl

@[simp] theorem renameTerm_id {τ : S.Srt} (t : Term S α τ) :
    renameTerm (Renaming.id (S := S)) t = t := renameTerm_eq_self_of_fix _ (fun _ => rfl) t

@[simp] theorem Val.rename_id {τ : S.Srt} (u : Val S α ι τ) :
    Val.rename (Renaming.id (S := S)) u = u := funext fun i => renameTerm_id (u i)

@[simp] theorem Proc.rename_id (P : Proc S α ι) : P.rename (Renaming.id (S := S)) = P := by
  induction P with
  | nil => rfl
  | par P Q ihP ihQ => rw [Proc.rename_par, ihP, ihQ]
  | repl P ih => rw [Proc.rename_repl, ih]
  | input u x P ih => rw [Proc.rename_input, ih, Val.rename_id]
  | output u v P ih => rw [Proc.rename_output, ih, Val.rename_id, Val.rename_id]
  | ite u v P Q ihP ihQ => rw [Proc.rename_ite, ihP, ihQ, Val.rename_id, Val.rename_id]
  | new x P ih => rw [Proc.rename_new, ih]
  | wait P ih => rw [Proc.rename_wait, ih]

@[simp] theorem Item.rename_id (it : Item S α ι) :
    Item.rename (Renaming.id (S := S)) it = it := by
  cases it <;> simp only [Item.rename, Val.rename_id]

@[simp] theorem csRename_id (Γ : CSystem S α ι) : csRename (Renaming.id (S := S)) Γ = Γ :=
  (List.map_congr_left fun it _ => Item.rename_id it).trans (List.map_id Γ)

/-! ## Renaming a symbolic configuration -/

/-- Renaming the names a process binds changes nothing about the variables it binds. -/
@[simp] theorem Proc.boundVars_rename (ρ : Renaming S) (P : Proc S α ι) :
    (P.rename ρ).boundVars = P.boundVars := by
  induction P with
  | nil => rfl
  | par P Q ihP ihQ => rw [Proc.rename_par, Proc.boundVars, Proc.boundVars, ihP, ihQ]
  | repl P ih => rw [Proc.rename_repl, Proc.boundVars, Proc.boundVars, ih]
  | input u x P ih => rw [Proc.rename_input, Proc.boundVars, Proc.boundVars, ih]
  | output u v P ih => rw [Proc.rename_output, Proc.boundVars, Proc.boundVars, ih]
  | ite u v P Q ihP ihQ => rw [Proc.rename_ite, Proc.boundVars, Proc.boundVars, ihP, ihQ]
  | new x P ih => rw [Proc.rename_new, Proc.boundVars, Proc.boundVars, ih]
  | wait P ih => rw [Proc.rename_wait, Proc.boundVars, Proc.boundVars, ih]

variable [DecidableEq S.Op]

@[simp] theorem PreConfig.boundVars_rename (ρ : Renaming S) (K : PreConfig S α ι) :
    (K.rename ρ).boundVars = K.boundVars := by
  ext p
  simp only [PreConfig.mem_boundVars_iff, PreConfig.rename_running, PreConfig.rename_waiting,
    Multiset.mem_map]
  constructor
  · rintro (⟨R, ⟨Q, hQ, rfl⟩, hp⟩ | ⟨R, ⟨Q, hQ, rfl⟩, hp⟩)
    · exact Or.inl ⟨Q, hQ, by rwa [Proc.boundVars_rename] at hp⟩
    · exact Or.inr ⟨Q, hQ, by rwa [Proc.boundVars_rename] at hp⟩
  · rintro (⟨Q, hQ, hp⟩ | ⟨Q, hQ, hp⟩)
    · exact Or.inl ⟨Q.rename ρ, ⟨Q, hQ, rfl⟩, by rwa [Proc.boundVars_rename]⟩
    · exact Or.inr ⟨Q.rename ρ, ⟨Q, hQ, rfl⟩, by rwa [Proc.boundVars_rename]⟩

/-- The renamed configuration of a rule that acts on one process. -/
theorem boundVars_rename_cons (ρ : Renaming S) (N : ι → Finset S.Op) (R : Proc S α ι)
    (Pe Pa : Multiset (Proc S α ι)) :
    (⟨fun i => (N i).image ρ.perm, R.rename ρ ::ₘ Pe.map (Proc.rename ρ),
        Pa.map (Proc.rename ρ)⟩ : PreConfig S α ι).boundVars
      = (⟨N, R ::ₘ Pe, Pa⟩ : PreConfig S α ι).boundVars := by
  have h1 : (⟨fun i => (N i).image ρ.perm, R.rename ρ ::ₘ Pe.map (Proc.rename ρ),
      Pa.map (Proc.rename ρ)⟩ : PreConfig S α ι)
      = (⟨N, R ::ₘ Pe, Pa⟩ : PreConfig S α ι).rename ρ := by
    simp [PreConfig.rename]
  rw [h1, PreConfig.boundVars_rename]

/-- A renaming acts on a symbolic configuration: on its names and processes as in §3.1.1, on its
system item by item. -/
noncomputable def SymbConfig.rename (ρ : Renaming S) (J : SymbConfig S α ι) :
    SymbConfig S α ι := ⟨J.config.rename ρ, csRename ρ J.sys⟩

@[simp] theorem SymbConfig.rename_mk (ρ : Renaming S) (K : PreConfig S α ι)
    (Γ : CSystem S α ι) :
    SymbConfig.rename ρ ⟨K, Γ⟩ = ⟨K.rename ρ, csRename ρ Γ⟩ := rfl

@[simp] theorem PreConfig.rename_id (K : PreConfig S α ι) :
    K.rename (Renaming.id (S := S)) = K := by
  obtain ⟨N, Pe, Pa⟩ := K
  simp only [PreConfig.rename, PreConfig.mk.injEq]
  refine ⟨funext fun i => ?_, ?_, ?_⟩
  · exact Finset.image_id
  · exact (Multiset.map_congr rfl fun P _ => Proc.rename_id P).trans (Multiset.map_id Pe)
  · exact (Multiset.map_congr rfl fun P _ => Proc.rename_id P).trans (Multiset.map_id Pa)

@[simp] theorem SymbConfig.rename_id (J : SymbConfig S α ι) :
    J.rename (Renaming.id (S := S)) = J := by
  obtain ⟨K, Γ⟩ := J
  rw [SymbConfig.rename_mk, PreConfig.rename_id, csRename_id]

@[simp] theorem SymbConfig.rename_symm_rename (ρ : Renaming S) (J : SymbConfig S α ι) :
    (J.rename ρ).rename ρ.symm = J := by
  obtain ⟨K, Γ⟩ := J
  rw [SymbConfig.rename_mk, SymbConfig.rename_mk, PreConfig.rename_symm_rename,
    csRename_symm_csRename]

section Steps

variable [DecidableEq (Sigma α)] {E : Rules S α}

/-- **`lem:renom_sem_symb`, the name half**: a symbolic transition survives a renaming of names. -/
theorem SymbTransition.rename (ρ : Renaming S) {J J' : SymbConfig S α ι}
    (h : SymbTransition J J') : SymbTransition (J.rename ρ) (J'.rename ρ) := by
  cases h with
  | @nil N Pe Pa Γ => simpa [SymbConfig.rename, PreConfig.rename] using SymbTransition.nil
  | @par N Pe Pa P Q Γ => simpa [SymbConfig.rename, PreConfig.rename] using SymbTransition.par
  | @repl N Pe Pa P Γ => simpa [SymbConfig.rename, PreConfig.rename] using SymbTransition.repl
  | @comm N Pe Pa τ υ u v x t P Q Γ =>
    simpa [SymbConfig.rename, PreConfig.rename, Proc.rename_substVar, csRename, Item.rename]
      using SymbTransition.comm (S := S) (N := fun i => (N i).image ρ.perm)
        (Pe := Pe.map (Proc.rename ρ)) (Pa := Pa.map (Proc.rename ρ)) (u := Val.rename ρ u)
        (v := Val.rename ρ v) (x := x) (t := Val.rename ρ t) (P := P.rename ρ)
        (Q := Q.rename ρ) (Γ := csRename ρ Γ)
  | @test_true N Pe Pa τ u v P Q Γ =>
    simpa [SymbConfig.rename, PreConfig.rename, csRename, Item.rename] using
      SymbTransition.test_true (S := S) (N := fun i => (N i).image ρ.perm)
        (Pe := Pe.map (Proc.rename ρ)) (Pa := Pa.map (Proc.rename ρ)) (u := Val.rename ρ u)
        (v := Val.rename ρ v) (P := P.rename ρ) (Q := Q.rename ρ) (Γ := csRename ρ Γ)
  | @test_false N Pe Pa τ u v P Q Γ =>
    simpa [SymbConfig.rename, PreConfig.rename, csRename, Item.rename] using
      SymbTransition.test_false (S := S) (N := fun i => (N i).image ρ.perm)
        (Pe := Pe.map (Proc.rename ρ)) (Pa := Pa.map (Proc.rename ρ)) (u := Val.rename ρ u)
        (v := Val.rename ρ v) (P := P.rename ρ) (Q := Q.rename ρ) (Γ := csRename ρ Γ)
  | @new N Pe Pa τ x P Γ n hn hτ hfresh =>
    have hfresh' : ∀ i, ρ.perm n ∉ (N i).image ρ.perm := fun i hc => by
      obtain ⟨m, hm, hmeq⟩ := Finset.mem_image.mp hc
      exact hfresh i (ρ.perm.injective hmeq ▸ hm)
    have hstep := SymbTransition.new (S := S) (N := fun i => (N i).image ρ.perm)
      (Pe := Pe.map (Proc.rename ρ)) (Pa := Pa.map (Proc.rename ρ)) (x := x)
      (P := P.rename ρ) (Γ := csRename ρ Γ) (ρ.nm n hn) ((ρ.resSort n hn).trans hτ) hfresh'
    simpa [SymbConfig.rename, PreConfig.rename, Proc.rename_substVar, Finset.image_insert,
      Val.rename, renameTerm_app_nm ρ hn, cast_app, nameTerm, constTerm] using hstep
  | @wait N Pe Pa P Γ => simpa [SymbConfig.rename, PreConfig.rename] using SymbTransition.wait
  | @next N Pe Pa Γ hPa =>
    have hstep := SymbTransition.next (S := S) (N := fun i => (N i).image ρ.perm)
      (Pe := Pe.map (Proc.rename ρ)) (Pa := Pa.map (Proc.rename ρ)) (Γ := csRename ρ Γ)
      (by simpa using hPa)
    simpa [SymbConfig.rename, PreConfig.rename] using hstep
  | @recv N Pe Pa τ υ u x y z P Γ hy hz hyz hyb hzb =>
    have hstep := SymbTransition.recv (S := S) (N := fun i => (N i).image ρ.perm)
      (Pe := Pe.map (Proc.rename ρ)) (Pa := Pa.map (Proc.rename ρ)) (u := Val.rename ρ u)
      (x := x) (y := y) (z := z) (P := P.rename ρ) (Γ := csRename ρ Γ)
      (by rwa [csBound_csRename]) (by rwa [csBound_csRename]) hyz
      (by rw [show Proc.input (Val.rename ρ u) x (Proc.rename ρ P)
          = (Proc.input u x P).rename ρ from rfl, boundVars_rename_cons]; exact hyb)
      (by rw [show Proc.input (Val.rename ρ u) x (Proc.rename ρ P)
          = (Proc.input u x P).rename ρ from rfl, boundVars_rename_cons]; exact hzb)
    simpa [SymbConfig.rename, PreConfig.rename, Proc.rename_substVar, csRename, Item.rename,
      Val.rename] using hstep
  | @send N Pe Pa τ υ u t z w Q Γ hz hw hzw hzb hwb =>
    have hstep := SymbTransition.send (S := S) (N := fun i => (N i).image ρ.perm)
      (Pe := Pe.map (Proc.rename ρ)) (Pa := Pa.map (Proc.rename ρ)) (u := Val.rename ρ u)
      (t := Val.rename ρ t) (z := z) (w := w) (Q := Q.rename ρ) (Γ := csRename ρ Γ)
      (by rwa [csBound_csRename]) (by rwa [csBound_csRename]) hzw
      (by rw [show Proc.output (Val.rename ρ u) (Val.rename ρ t) (Proc.rename ρ Q)
          = (Proc.output u t Q).rename ρ from rfl, boundVars_rename_cons]; exact hzb)
      (by rw [show Proc.output (Val.rename ρ u) (Val.rename ρ t) (Proc.rename ρ Q)
          = (Proc.output u t Q).rename ρ from rfl, boundVars_rename_cons]; exact hwb)
    simpa [SymbConfig.rename, PreConfig.rename, csRename, Item.rename, Val.rename] using hstep

theorem SymbTransitions.rename (ρ : Renaming S) {J J' : SymbConfig S α ι}
    (h : SymbTransitions J J') : SymbTransitions (J.rename ρ) (J'.rename ρ) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hstep.rename ρ)

/-- In the `iff` form: renaming changes neither `→s` nor, below, `↑s`. -/
theorem symbTransition_rename_iff (ρ : Renaming S) {J J' : SymbConfig S α ι} :
    SymbTransition (J.rename ρ) (J'.rename ρ) ↔ SymbTransition J J' := by
  refine ⟨fun h => ?_, SymbTransition.rename ρ⟩
  have h1 := h.rename ρ.symm
  rwa [SymbConfig.rename_symm_rename, SymbConfig.rename_symm_rename] at h1

variable [∀ τ : S.Srt, Infinite (α τ)]

/-- Divergence survives a renaming: the two projections of the renamed system are the renamed
projections. -/
theorem symbDiverges_rename (ρ : Renaming S) (hfree : FreeNames E)
    {J : SymbConfig S α Bool} : SymbDiverges E (J.rename ρ) ↔ SymbDiverges E J := by
  rw [SymbDiverges, SymbDiverges]
  refine not_congr ?_
  obtain ⟨K, Γ⟩ := J
  rw [SymbConfig.rename_mk]
  rw [show (⟨K.rename ρ, csRename ρ Γ⟩ : SymbConfig S α Bool).sys = csRename ρ Γ from rfl,
    show (⟨K, Γ⟩ : SymbConfig S α Bool).sys = Γ from rfl, csFst, csSnd, ← csRename_csMap,
    ← csRename_csMap, sEquiv_csRename ρ hfree]

/-- And so does reaching a divergent configuration. -/
theorem symbDivergesStar_rename (ρ : Renaming S) (hfree : FreeNames E)
    {J : SymbConfig S α Bool} (h : SymbDivergesStar E J) :
    SymbDivergesStar E (J.rename ρ) := by
  obtain ⟨J', hsteps, hdiv⟩ := h
  exact ⟨J'.rename ρ, hsteps.rename ρ, (symbDiverges_rename ρ hfree).mpr hdiv⟩

/-- In the `iff` form, as for variables. -/
theorem symbDivergesStar_rename_iff (ρ : Renaming S) (hfree : FreeNames E)
    {J : SymbConfig S α Bool} : SymbDivergesStar E (J.rename ρ) ↔ SymbDivergesStar E J := by
  refine ⟨fun h => ?_, symbDivergesStar_rename ρ hfree⟩
  have h1 := symbDivergesStar_rename ρ.symm hfree h
  rwa [SymbConfig.rename_symm_rename] at h1

end Steps

/-! ## The name (new) chooses is immaterial

This is the third counting fact for the one rule that chooses a *name*. The configuration's names
being recorded in its name sets — the invariant the semantics maintains — a name fresh for them is
fresh for everything, so the transposition of two such names fixes the configuration and carries
one choice to the other. -/

section Choice

variable [DecidableEq (Sigma α)]

/-- **`def:config`'s name invariant for symbolic configurations**: the processes and the constraint
system the run has built mention only recorded names. -/
def SymbConfig.NamesIn (J : SymbConfig S α ι) : Prop :=
  J.config.AllNamesIn ∧ csNamesIn J.config.names J.sys

/-- **The symbolic semantics keeps the names recorded.** The rules (comm), (test-1) and
(test-2) record values taken from the processes, (recv) and (send) add variables and a message
the processes emit, and (new) adds its own name to the recorded ones. -/
theorem SymbTransition.namesIn {J J' : SymbConfig S α ι} (h : SymbTransition J J')
    (hJ : J.NamesIn) : J'.NamesIn := by
  obtain ⟨⟨hrun, hwait⟩, hsys⟩ := hJ
  induction h with
  | @nil N Pe Pa Γ => exact ⟨⟨fun R hR => hrun R (Multiset.mem_cons_of_mem hR), hwait⟩, hsys⟩
  | @par N Pe Pa P Q Γ =>
    refine ⟨⟨fun R hR => ?_, hwait⟩, hsys⟩
    have h0 := hrun _ (Multiset.mem_cons_self (Proc.par P Q) Pe)
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact h0.1
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact h0.2
      · exact hrun R (Multiset.mem_cons_of_mem hR)
  | @repl N Pe Pa P Γ =>
    refine ⟨⟨fun R hR => ?_, hwait⟩, hsys⟩
    have h0 := hrun _ (Multiset.mem_cons_self (Proc.repl P) Pe)
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact h0
    · exact hrun R hR
  | @comm N Pe Pa τ υ u v x t P Q Γ =>
    have hin := hrun _ (Multiset.mem_cons_self (Proc.input u x P) _)
    have hout := hrun _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self (Proc.output v t Q) Pe))
    refine ⟨⟨fun R hR => ?_, hwait⟩, csNamesIn_append.mpr ⟨hsys, fun it hit => ?_⟩⟩
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact Proc.NamesIn.substVar hout.2.1 hin.2
      · rcases Multiset.mem_cons.mp hR with rfl | hR
        · exact hout.2.2
        · exact hrun R (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hR))
    · rcases List.mem_cons.mp hit with rfl | hit
      · exact ⟨hin.1, hout.1⟩
      · exact absurd hit (by simp)
  | @test_true N Pe Pa τ u v P Q Γ =>
    have h0 := hrun _ (Multiset.mem_cons_self (Proc.ite u v P Q) Pe)
    refine ⟨⟨fun R hR => ?_, hwait⟩, csNamesIn_append.mpr ⟨hsys, fun it hit => ?_⟩⟩
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact h0.2.2.1
      · exact hrun R (Multiset.mem_cons_of_mem hR)
    · rcases List.mem_cons.mp hit with rfl | hit
      · exact ⟨h0.1, h0.2.1⟩
      · exact absurd hit (by simp)
  | @test_false N Pe Pa τ u v P Q Γ =>
    have h0 := hrun _ (Multiset.mem_cons_self (Proc.ite u v P Q) Pe)
    refine ⟨⟨fun R hR => ?_, hwait⟩, csNamesIn_append.mpr ⟨hsys, fun it hit => ?_⟩⟩
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact h0.2.2.2
      · exact hrun R (Multiset.mem_cons_of_mem hR)
    · rcases List.mem_cons.mp hit with rfl | hit
      · exact ⟨h0.1, h0.2.1⟩
      · exact absurd hit (by simp)
  | @new N Pe Pa τ x P Γ n hn hτ hfresh =>
    have hmono : ∀ i, N i ⊆ insert n (N i) := fun i => Finset.subset_insert _ _
    have hnm : Val.NamesIn (fun i => insert n (N i))
        (fun _ : ι => nameTerm hn hτ : Val S α ι τ) := fun i m _ hocc => by
      have hmn : m = n := eq_of_occurs_constTerm (Kinds.nm_arity n hn) hτ hocc
      subst hmn
      exact Finset.mem_insert_self _ _
    have h0 := hrun _ (Multiset.mem_cons_self (Proc.new x P) Pe)
    refine ⟨⟨fun R hR => ?_, fun R hR => (hwait R hR).mono hmono⟩, hsys.mono hmono⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact Proc.NamesIn.substVar hnm (h0.mono hmono)
    · exact (hrun R (Multiset.mem_cons_of_mem hR)).mono hmono
  | @wait N Pe Pa P Γ =>
    refine ⟨⟨fun R hR => hrun R (Multiset.mem_cons_of_mem hR), fun R hR => ?_⟩, hsys⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact hrun (Proc.wait R) (Multiset.mem_cons_self _ _)
    · exact hwait R hR
  | @next N Pe Pa Γ hPa => exact ⟨⟨hwait, by simp⟩, hsys⟩
  | @recv N Pe Pa τ υ u x y z P Γ hy hz hyz hyb hzb =>
    have h0 := hrun _ (Multiset.mem_cons_self (Proc.input u x P) Pe)
    have hvar : ∀ {ν : S.Srt} (w : α ν), Val.NamesIn N (fun _ : ι => .var w : Val S α ι ν) :=
      fun w i => (pubTerm_var w).namesIn (N i)
    refine ⟨⟨fun R hR => ?_, hwait⟩, csNamesIn_append.mpr ⟨hsys, fun it hit => ?_⟩⟩
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact Proc.NamesIn.substVar (hvar y) h0.2
      · exact hrun R (Multiset.mem_cons_of_mem hR)
    · rcases List.mem_cons.mp hit with rfl | hit
      · trivial
      · rcases List.mem_cons.mp hit with rfl | hit
        · trivial
        · rcases List.mem_cons.mp hit with rfl | hit
          · exact ⟨hvar z, h0.1⟩
          · exact absurd hit (by simp)
  | @send N Pe Pa τ υ u t z w Q Γ hz hw hzw hzb hwb =>
    have h0 := hrun _ (Multiset.mem_cons_self (Proc.output u t Q) Pe)
    have hvar : Val.NamesIn N (fun _ : ι => .var z : Val S α ι τ) :=
      fun i => (pubTerm_var z).namesIn (N i)
    refine ⟨⟨fun R hR => ?_, hwait⟩, csNamesIn_append.mpr ⟨hsys, fun it hit => ?_⟩⟩
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact h0.2.2
      · exact hrun R (Multiset.mem_cons_of_mem hR)
    · rcases List.mem_cons.mp hit with rfl | hit
      · trivial
      · rcases List.mem_cons.mp hit with rfl | hit
        · exact ⟨hvar, h0.1⟩
        · rcases List.mem_cons.mp hit with rfl | hit
          · exact h0.2.1
          · exact absurd hit (by simp)

theorem SymbTransitions.namesIn {J J' : SymbConfig S α ι} (h : SymbTransitions J J')
    (hJ : J.NamesIn) : J'.NamesIn := by
  induction h with
  | refl => exact hJ
  | tail _ hstep ih => exact hstep.namesIn ih

/-- **The name (new) chooses is immaterial up to renaming**: two (new) steps from the same
configuration on the same process reach configurations that differ by a renaming, namely the
transposition of the two names. -/
theorem exists_rename_new {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)}
    {Γ : CSystem S α ι} {τ : S.Srt} {x : α τ} {P : Proc S α ι} {n n' : S.Op}
    (hn : Kinds.Nm n) (hτ : S.resSort n = τ) (hfresh : ∀ i, n ∉ N i)
    (hn' : Kinds.Nm n') (hτ' : S.resSort n' = τ) (hfresh' : ∀ i, n' ∉ N i)
    (hrun : ∀ R ∈ (Proc.new x P ::ₘ Pe), R.NamesIn N) (hwait : ∀ R ∈ Pa, R.NamesIn N)
    (hΓ : csNamesIn N Γ) :
    ∃ ρ : Renaming S,
      (⟨⟨fun i => insert n' (N i), P.substVar x (fun _ => nameTerm hn' hτ') ::ₘ Pe, Pa⟩, Γ⟩ :
          SymbConfig S α ι)
        = (⟨⟨fun i => insert n (N i), P.substVar x (fun _ => nameTerm hn hτ) ::ₘ Pe, Pa⟩, Γ⟩ :
          SymbConfig S α ι).rename ρ := by
  have hsort : S.resSort n = S.resSort n' := hτ.trans hτ'.symm
  refine ⟨Renaming.swap hn hn' hsort, ?_⟩
  set ρ := Renaming.swap hn hn' hsort with hρ
  have hfix : ∀ (i : ι), ∀ f ∈ N i, ρ.perm f = f := by
    intro i f hf
    rw [hρ, Renaming.swap]
    exact Equiv.swap_apply_of_ne_of_ne (fun hc => hfresh i (hc ▸ hf))
      (fun hc => hfresh' i (hc ▸ hf))
  have hnames : ∀ i : ι, (insert n (N i)).image ρ.perm = insert n' (N i) := by
    intro i
    rw [Finset.image_insert, hρ, Renaming.swap_perm_left]
    refine congrArg (insert n') ?_
    exact (Finset.image_congr fun f hf => hfix i f hf).trans Finset.image_id
  have hPnames : P.NamesIn N := hrun (Proc.new x P) (Multiset.mem_cons_self _ _)
  have hP : P.rename ρ = P := Proc.rename_eq_self_of_namesIn ρ hfix hPnames
  have hPe : Pe.map (Proc.rename ρ) = Pe := by
    rw [Multiset.map_congr rfl fun R hR =>
      Proc.rename_eq_self_of_namesIn ρ hfix (hrun R (Multiset.mem_cons_of_mem hR))]
    exact Multiset.map_id Pe
  have hPa : Pa.map (Proc.rename ρ) = Pa := by
    rw [Multiset.map_congr rfl fun R hR => Proc.rename_eq_self_of_namesIn ρ hfix (hwait R hR)]
    exact Multiset.map_id Pa
  have hname : Val.rename ρ (fun _ : ι => (nameTerm hn hτ : Term S α τ))
      = fun _ : ι => (nameTerm hn' hτ' : Term S α τ) := by
    funext i
    rw [Val.rename, renameTerm_nameTerm ρ hn hτ]
    subst hτ
    rw [hρ]
    refine app_eq_app_of_eq ?_ (Kinds.nm_arity n' hn') _ _ _ _
    exact Renaming.swap_perm_left hn hn' hsort
  have hK : (⟨fun i => insert n (N i), P.substVar x (fun _ => nameTerm hn hτ) ::ₘ Pe, Pa⟩ :
        PreConfig S α ι).rename ρ
      = ⟨fun i => insert n' (N i), P.substVar x (fun _ => nameTerm hn' hτ') ::ₘ Pe, Pa⟩ := by
    simp only [PreConfig.rename, PreConfig.mk.injEq]
    refine ⟨funext fun i => hnames i, ?_, hPa⟩
    rw [Multiset.map_cons, Proc.rename_substVar, hP, hname, hPe]
  rw [SymbConfig.rename_mk, csRename_eq_self_of_namesIn ρ hfix hΓ, hK]

/-- **The name (new) chooses is immaterial for the search**: from a configuration that records
its names, two (new) steps reach configurations that diverge along the same runs. This is what
lets the decision procedure of §3.5.2 fix one fresh name per (new) instead of exploring them
all. -/
theorem symbDivergesStar_new_iff [∀ τ : S.Srt, Infinite (α τ)] {E : Rules S α}
    (hfree : FreeNames E) {N : Bool → Finset S.Op} {Pe Pa : Multiset (Proc S α Bool)}
    {Γ : CSystem S α Bool} {τ : S.Srt} {x : α τ} {P : Proc S α Bool} {n n' : S.Op}
    (hn : Kinds.Nm n) (hτ : S.resSort n = τ) (hfresh : ∀ i, n ∉ N i)
    (hn' : Kinds.Nm n') (hτ' : S.resSort n' = τ) (hfresh' : ∀ i, n' ∉ N i)
    (hJ : SymbConfig.NamesIn (⟨⟨N, .new x P ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α Bool)) :
    SymbDivergesStar E (⟨⟨fun i => insert n' (N i),
          P.substVar x (fun _ => nameTerm hn' hτ') ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α Bool) ↔
      SymbDivergesStar E (⟨⟨fun i => insert n (N i),
          P.substVar x (fun _ => nameTerm hn hτ) ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α Bool) := by
  obtain ⟨ρ, hρ⟩ := exists_rename_new hn hτ hfresh hn' hτ' hfresh' hJ.1.1 hJ.1.2 hJ.2
  rw [hρ]
  refine ⟨fun h => ?_, symbDivergesStar_rename ρ hfree⟩
  have h1 := symbDivergesStar_rename ρ.symm hfree h
  rwa [SymbConfig.rename_symm_rename] at h1

end Choice

end Specification
