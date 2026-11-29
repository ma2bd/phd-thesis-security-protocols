import Specification.Symbolic

/-!
# `lem:renom_sem_symb`: the symbolic semantics is compatible with renaming

The thesis defines `≅nam` on symbolic configurations — equality up to a bijective renaming of the
names and of the variables — and states (`lem:renom_sem_symb`) that `↑s` is invariant under it and
that `→s` transports along it. It is what lets §3.5 work with configurations modulo renaming, and
hence with a finitely branching transition relation.

This file proves the *variable* half: the names are left alone, and a renaming is a bijection of the
variables of each sort (`VRen`). That is the half the rest of §3.5 needs, since the rules (recv) and
(send) are the ones that choose fresh variables. The name half is `lem:renom_sem2`, proved for the
ordinary semantics in `Specification/Renaming.lean`.

A renaming acts on everything a configuration is made of: terms and values, the items of a
constraint system (its bound variable included), processes (their binders included), and solutions —
a recipe has to be renamed too, since it is written over the parameters of the frame. The file then
proves, in order, that renaming preserves solutions (`Sol_csVren`), satisfiability, S-equivalence
and divergence, and that it transports every rule of `tab:sem_symb`.
-/

namespace Specification

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι ι' : Type}

/-- A renaming of variables: a bijection of the variables of each sort. -/
abbrev VRen {S : Signature} (α : S.Srt → Type) : Type := ∀ τ : S.Srt, α τ ≃ α τ

namespace VRen

/-- The inverse renaming. -/
def symm (r : VRen α) : VRen α := fun τ => (r τ).symm

/-- A renaming acts on a variable with its sort. -/
def onSig (r : VRen α) (p : Sigma α) : Sigma α := ⟨p.1, r p.1 p.2⟩

@[simp] theorem onSig_mk (r : VRen α) {τ : S.Srt} (x : α τ) :
    r.onSig ⟨τ, x⟩ = ⟨τ, r τ x⟩ := rfl

theorem onSig_injective (r : VRen α) : Function.Injective r.onSig := by
  rintro ⟨τ, x⟩ ⟨υ, y⟩ h
  obtain ⟨rfl, hxy⟩ := Sigma.ext_iff.mp h
  obtain rfl := (r τ).injective (eq_of_heq hxy)
  rfl

@[simp] theorem onSig_symm_onSig (r : VRen α) (p : Sigma α) :
    (VRen.symm r).onSig (r.onSig p) = p := by
  obtain ⟨τ, x⟩ := p
  exact congrArg (fun a => (⟨τ, a⟩ : Sigma α)) ((r τ).symm_apply_apply x)

/-- The substitution a renaming is. -/
def toSubst (r : VRen α) : Subst S α α := fun τ x => .var (r τ x)

end VRen

/-- A renaming acts on a term. -/
def Term.vren (r : VRen α) {τ : S.Srt} (t : Term S α τ) : Term S α τ := t.subst r.toSubst

@[simp] theorem Term.vren_var (r : VRen α) {τ : S.Srt} (x : α τ) :
    Term.vren r (Term.var x) = Term.var (r τ x) := rfl

@[simp] theorem Term.vren_app (r : VRen α) {τ : S.Srt} (f : S.Op) (hf : S.resSort f = τ)
    (ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) :
    Term.vren r (Term.app f hf ts) = Term.app f hf fun i => Term.vren r (ts i) := Term.subst_app ..

@[simp] theorem Term.vren_symm_vren (r : VRen α) {τ : S.Srt} (t : Term S α τ) :
    Term.vren (VRen.symm r) (Term.vren r t) = t := by
  induction t with
  | var x => simp [VRen.symm]
  | app f hf ts ih => rw [Term.vren_app, Term.vren_app]; exact congrArg _ (funext ih)

@[simp] theorem Term.vren_vren_symm (r : VRen α) {τ : S.Srt} (t : Term S α τ) :
    Term.vren r (Term.vren (VRen.symm r) t) = t := by
  induction t with
  | var x => simp [VRen.symm]
  | app f hf ts ih => rw [Term.vren_app, Term.vren_app]; exact congrArg _ (funext ih)

/-- Renaming a term does not change the symbols it contains. -/
@[simp] theorem occurs_vren (r : VRen α) {f : S.Op} {τ : S.Srt} {t : Term S α τ} :
    Occurs f (Term.vren r t) ↔ Occurs f t := by
  induction t with
  | var x =>
    simp only [Term.vren_var]
    constructor
    · intro h
      cases h
    · intro h
      cases h
  | app g hg ts ih =>
    rw [Term.vren_app]
    constructor
    · intro h
      rcases h.app_inv with rfl | ⟨i, hi⟩
      · exact .head hg ts
      · exact .arg ts i ((ih i).mp hi)
    · intro h
      rcases h.app_inv with rfl | ⟨i, hi⟩
      · exact .head hg _
      · exact .arg _ i ((ih i).mpr hi)

theorem pubTerm_vren [Kinds S] (r : VRen α) {τ : S.Srt} {t : Term S α τ} :
    PubTerm (Term.vren r t) ↔ PubTerm t := by
  constructor
  · exact fun h g hg => h g ((occurs_vren r).mpr hg)
  · exact fun h g hg => h g ((occurs_vren r).mp hg)

@[simp] theorem varFinset_vren [DecidableEq (Sigma α)] (r : VRen α) {τ : S.Srt}
    (t : Term S α τ) : (Term.vren r t).varFinset = t.varFinset.image r.onSig := by
  induction t with
  | var x => simp
  | app f hf ts ih =>
    ext p
    simp only [Term.vren_app, Term.varFinset_app, ih, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, q, hq, rfl⟩
      exact ⟨q, ⟨i, hq⟩, rfl⟩
    · rintro ⟨q, ⟨i, hq⟩, rfl⟩
      exact ⟨i, q, hq, rfl⟩

/-- Conversion does not see a renaming of the variables. -/
theorem conv_vren_iff {E : Rules S α} (r : VRen α) {τ : S.Srt} {s t : Term S α τ} :
    Conv E (Term.vren r s) (Term.vren r t) ↔ Conv E s t := by
  constructor
  · intro h
    have hc := conv_subst h (VRen.symm r).toSubst
    rwa [show Term.subst (VRen.symm r).toSubst (Term.vren r s) = s from
        Term.vren_symm_vren r s,
      show Term.subst (VRen.symm r).toSubst (Term.vren r t) = t from
        Term.vren_symm_vren r t] at hc
  · intro h
    exact conv_subst h r.toSubst

/-- A renaming acts on a value, component by component. -/
def Val.vren (r : VRen α) {τ : S.Srt} (u : Val S α ι τ) : Val S α ι τ :=
  fun i => Term.vren r (u i)

@[simp] theorem Val.vren_apply (r : VRen α) {τ : S.Srt} (u : Val S α ι τ) (i : ι) :
    Val.vren r u i = Term.vren r (u i) := rfl

@[simp] theorem Val.vren_const (r : VRen α) {τ : S.Srt} (t : Term S α τ) :
    Val.vren (ι := ι) r (fun _ => t) = fun _ => Term.vren r t := rfl

@[simp] theorem Val.vren_map (r : VRen α) (f : ι' → ι) {τ : S.Srt} (u : Val S α ι τ) :
    Val.vren r (Val.map f u) = Val.map f (Val.vren r u) := rfl

theorem Val.eqv_vren_iff {E : Rules S α} (r : VRen α) {τ : S.Srt} {u v : Val S α ι τ} :
    Val.Eqv E (Val.vren r u) (Val.vren r v) ↔ Val.Eqv E u v :=
  forall_congr' fun _ => conv_vren_iff r

theorem Val.neqv_vren_iff {E : Rules S α} (r : VRen α) {τ : S.Srt} {u v : Val S α ι τ} :
    Val.Neqv E (Val.vren r u) (Val.vren r v) ↔ Val.Neqv E u v :=
  forall_congr' fun _ => not_congr (conv_vren_iff r)

/-! ## Renaming a constraint system -/

/-- A renaming acts on an item, the variable it binds included. -/
def Item.vren (r : VRen α) : Item S α ι → Item S α ι
  | .pub w t => .pub (r _ w) (Val.vren r t)
  | .ded x => .ded (r _ x)
  | .eq u v => .eq (Val.vren r u) (Val.vren r v)
  | .neq u v => .neq (Val.vren r u) (Val.vren r v)

/-- A renaming acts on a system, item by item. -/
def csVren (r : VRen α) (Γ : CSystem S α ι) : CSystem S α ι := Γ.map (Item.vren r)

@[simp] theorem csVren_nil (r : VRen α) : csVren r ([] : CSystem S α ι) = [] := rfl

@[simp] theorem csVren_append (r : VRen α) (Γ Δ : CSystem S α ι) :
    csVren r (Γ ++ Δ) = csVren r Γ ++ csVren r Δ := List.map_append ..

@[simp] theorem csVren_singleton (r : VRen α) (it : Item S α ι) :
    csVren r [it] = [Item.vren r it] := rfl

@[simp] theorem Item.vren_vren_symm (r : VRen α) (it : Item S α ι) :
    Item.vren (VRen.symm r) (Item.vren r it) = it := by
  have hval : ∀ {τ : S.Srt} (u : Val S α ι τ), Val.vren (VRen.symm r) (Val.vren r u) = u :=
    fun u => funext fun i => Term.vren_symm_vren r (u i)
  have hvar : ∀ {τ : S.Srt} (x : α τ), VRen.symm r τ (r τ x) = x :=
    fun x => (r _).symm_apply_apply x
  cases it with
  | pub w t => rw [Item.vren, Item.vren, hvar, hval]
  | ded x => rw [Item.vren, Item.vren, hvar]
  | eq u v => rw [Item.vren, Item.vren, hval, hval]
  | neq u v => rw [Item.vren, Item.vren, hval, hval]

@[simp] theorem csVren_symm_csVren (r : VRen α) (Γ : CSystem S α ι) :
    csVren (VRen.symm r) (csVren r Γ) = Γ := by
  simp only [csVren, List.map_map, Function.comp_def, Item.vren_vren_symm]
  exact List.map_id Γ

@[simp] theorem csMap_csVren (f : ι' → ι) (r : VRen α) (Γ : CSystem S α ι) :
    csMap f (csVren r Γ) = csVren r (csMap f Γ) := by
  simp only [csMap, csVren, List.map_map, Function.comp_def]
  exact List.map_congr_left fun it _ => by cases it <;> rfl

@[simp] theorem Item.par_vren (r : VRen α) (it : Item S α ι) :
    Item.par (Item.vren r it) = (Item.par it).map r.onSig := by cases it <;> rfl

@[simp] theorem Item.bound_vren (r : VRen α) (it : Item S α ι) :
    Item.bound (Item.vren r it) = (Item.bound it).map r.onSig := by cases it <;> rfl

@[simp] theorem Item.dedVar_vren (r : VRen α) (it : Item S α ι) :
    Item.dedVar (Item.vren r it) = (Item.dedVar it).map r.onSig := by cases it <;> rfl

private theorem mem_vren_aux {r : VRen α} {g : Item S α ι → Option (Sigma α)}
    (hg : ∀ it : Item S α ι, g (Item.vren r it) = (g it).map r.onSig) {Γ : CSystem S α ι}
    {p : Sigma α} : some (r.onSig p) ∈ (csVren r Γ).map g ↔ some p ∈ Γ.map g := by
  simp only [csVren, List.map_map, Function.comp_def, hg, List.mem_map]
  constructor
  · rintro ⟨it, hit, h⟩
    rcases Option.map_eq_some_iff.mp h with ⟨q, hq, hqp⟩
    exact ⟨it, hit, by rw [hq, r.onSig_injective hqp]⟩
  · rintro ⟨it, hit, h⟩
    exact ⟨it, hit, by rw [h]; rfl⟩

@[simp] theorem mem_csPars_vren {r : VRen α} {Γ : CSystem S α ι} {p : Sigma α} :
    r.onSig p ∈ csPars (csVren r Γ) ↔ p ∈ csPars Γ := mem_vren_aux (Item.par_vren r)

@[simp] theorem mem_csBound_vren {r : VRen α} {Γ : CSystem S α ι} {p : Sigma α} :
    r.onSig p ∈ csBound (csVren r Γ) ↔ p ∈ csBound Γ := mem_vren_aux (Item.bound_vren r)

@[simp] theorem mem_csDed_vren {r : VRen α} {Γ : CSystem S α ι} {p : Sigma α} :
    r.onSig p ∈ csDed (csVren r Γ) ↔ p ∈ csDed Γ := mem_vren_aux (Item.dedVar_vren r)

/-! ## Renaming a solution -/

namespace VRen

/-- Transporting a solution along a renaming: a recipe is renamed too, being written over the
parameters of the frame. -/
def onSubst (r : VRen α) (θ : Subst S α α) : Subst S α α :=
  fun τ y => Term.vren r (θ τ ((r τ).symm y))

/-- Transporting a first-order solution along a renaming. -/
def onFo (r : VRen α) (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ) : ∀ τ : S.Srt, α τ → Val S α ι τ :=
  fun τ y => Val.vren r (ρ τ ((r τ).symm y))

@[simp] theorem onSubst_apply (r : VRen α) (θ : Subst S α α) (τ : S.Srt) (x : α τ) :
    r.onSubst θ τ (r τ x) = Term.vren r (θ τ x) := by simp [onSubst]

@[simp] theorem onFo_apply (r : VRen α) (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ) (τ : S.Srt)
    (x : α τ) : r.onFo ρ τ (r τ x) = Val.vren r (ρ τ x) := by simp [onFo]

@[simp] theorem onSubst_symm_onSubst (r : VRen α) (θ : Subst S α α) :
    r.onSubst ((VRen.symm r).onSubst θ) = θ := by
  funext τ y
  simp [onSubst, symm]

end VRen

section Fo

theorem dsubst_onFo (r : VRen α) (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ) {τ : S.Srt}
    (M : Term S α τ) : dsubst (r.onFo ρ) (Term.vren r M) = Val.vren r (dsubst ρ M) := by
  funext i
  simp only [dsubst, Term.vren, Val.vren_apply, Term.subst_subst]
  exact congrArg (fun σ => Term.subst σ M) (funext fun υ => funext fun x => by
    simp [VRen.toSubst, VRen.onFo, Val.vren, Term.vren])

theorem isubst_onFo (r : VRen α) (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ) {τ : S.Srt}
    (u : Val S α ι τ) :
    Val.isubst (r.onFo ρ) (Val.vren r u) = Val.vren r (Val.isubst ρ u) := by
  funext i
  simp only [Val.isubst, Val.vren_apply, Term.vren, Term.subst_subst]
  exact congrArg (fun σ => Term.subst σ (u i)) (funext fun υ => funext fun x => by
    simp [VRen.toSubst, VRen.onFo, Val.vren, Term.vren])

variable [DecidableEq (Sigma α)]

theorem onFo_updSubst (r : VRen α) (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ) {υ₀ : S.Srt}
    (x : α υ₀) (v : Val S α ι υ₀) :
    r.onFo (updSubst ρ x v) = updSubst (r.onFo ρ) (r υ₀ x) (Val.vren r v) := by
  funext υ y
  by_cases h : (⟨υ, (r υ).symm y⟩ : Sigma α) = ⟨υ₀, x⟩
  · obtain ⟨rfl, hy⟩ := Sigma.ext_iff.mp h
    obtain rfl := eq_of_heq hy
    simp [VRen.onFo]
  · have h2 : (⟨υ, y⟩ : Sigma α) ≠ ⟨υ₀, r υ₀ x⟩ := by
      intro hc
      refine h ?_
      have hs := congrArg (VRen.symm r).onSig hc
      simpa [VRen.onSig, VRen.symm] using hs
    simp only [VRen.onFo, updSubst_of_ne _ _ _ _ h, updSubst_of_ne _ _ _ _ h2]

/-- The first-order solution of a renamed system is the renamed first-order solution. -/
theorem fo_csVren (r : VRen α) {θ : Subst S α α} {Γ : CSystem S α ι} :
    fo (r.onSubst θ) (csVren r Γ) = r.onFo (fo θ Γ) := by
  induction Γ using List.reverseRecOn with
  | nil =>
    funext τ y
    funext i
    simp [VRen.onFo, Val.vren, Term.vren, dsubstVars, VRen.toSubst]
  | append_singleton Γ it ih =>
    cases it with
    | pub w t =>
      rw [csVren_append, csVren_singleton, Item.vren, fo_append_pub, ih, fo_append_pub,
        onFo_updSubst, isubst_onFo]
    | ded x =>
      rw [csVren_append, csVren_singleton, Item.vren, fo_append_ded, ih, fo_append_ded,
        onFo_updSubst, VRen.onSubst_apply, dsubst_onFo]
    | eq u v =>
      rw [csVren_append, csVren_singleton, Item.vren, fo_append_eq, fo_append_eq, ih]
    | neq u v =>
      rw [csVren_append, csVren_singleton, Item.vren, fo_append_neq, fo_append_neq, ih]

end Fo

/-! ## Renaming preserves solutions, satisfiability and S-equivalence -/

section Sol

variable [Kinds S] [DecidableEq (Sigma α)] {E : Rules S α} {θ : Subst S α α}

theorem recipe_csVren (r : VRen α) {Γ : CSystem S α ι} {τ : S.Srt} {M : Term S α τ} :
    Recipe (csVren r Γ) (Term.vren r M) ↔ Recipe Γ M := by
  rw [Recipe, Recipe, pubTerm_vren]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h q hq
    have := h (by
      rw [Finset.mem_coe, varFinset_vren]
      exact Finset.mem_image_of_mem _ hq)
    rwa [mem_csPars_vren] at this
  · intro h q hq
    rw [Finset.mem_coe, varFinset_vren, Finset.mem_image] at hq
    obtain ⟨q', hq', rfl⟩ := hq
    exact mem_csPars_vren.mpr (h hq')

theorem itemOk_csVren (r : VRen α) {Γ : CSystem S α ι} {it : Item S α ι} :
    ItemOk E (r.onSubst θ) (csVren r Γ) (Item.vren r it) ↔ ItemOk E θ Γ it := by
  cases it with
  | pub w t => exact Iff.rfl
  | ded x => rw [Item.vren, ItemOk, ItemOk, VRen.onSubst_apply, recipe_csVren]
  | eq u v =>
    rw [Item.vren, ItemOk, ItemOk, fo_csVren, isubst_onFo, isubst_onFo, Val.eqv_vren_iff]
  | neq u v =>
    rw [Item.vren, ItemOk, ItemOk, fo_csVren, isubst_onFo, isubst_onFo, Val.neqv_vren_iff]

/-- Renaming the variables of a system renames its solutions. -/
theorem Sol_csVren (r : VRen α) {Γ : CSystem S α ι} :
    Sol E (csVren r Γ) (r.onSubst θ) ↔ Sol E Γ θ := by
  induction Γ using List.reverseRecOn with
  | nil => simp
  | append_singleton Γ it ih =>
    rw [csVren_append, csVren_singleton, Sol_snoc, Sol_snoc, ih, itemOk_csVren]

theorem satisfiable_csVren (r : VRen α) {Γ : CSystem S α ι} :
    Satisfiable E (csVren r Γ) ↔ Satisfiable E Γ := by
  constructor
  · rintro ⟨θ', hθ⟩
    refine ⟨(VRen.symm r).onSubst θ', ?_⟩
    rw [← Sol_csVren r, VRen.onSubst_symm_onSubst]
    exact hθ
  · rintro ⟨θ', hθ⟩
    exact ⟨r.onSubst θ', (Sol_csVren r).mpr hθ⟩

variable [∀ τ : S.Srt, Infinite (α τ)]

theorem sEquiv_of_csVren (r : VRen α) {Γ₁ Γ₂ : CSystem S α ι}
    (h : SEquiv E (csVren r Γ₁) (csVren r Γ₂)) : SEquiv E Γ₁ Γ₂ := by
  intro τ
  refine sEquivAt_iff.mpr fun M N θ' => ?_
  have key := sEquivAt_iff.mp (h τ) (Term.vren r M) (Term.vren r N) (r.onSubst θ')
  rw [Sol_csVren, Sol_csVren, recipe_csVren, recipe_csVren, recipe_csVren, recipe_csVren,
    fo_csVren, fo_csVren, dsubst_onFo, dsubst_onFo, dsubst_onFo, dsubst_onFo,
    Val.eqv_vren_iff, Val.eqv_vren_iff] at key
  exact key

/-- **S-equivalence does not see a renaming of the variables.** -/
theorem sEquiv_csVren (r : VRen α) {Γ₁ Γ₂ : CSystem S α ι} :
    SEquiv E (csVren r Γ₁) (csVren r Γ₂) ↔ SEquiv E Γ₁ Γ₂ :=
  ⟨sEquiv_of_csVren r, fun h => sEquiv_of_csVren (VRen.symm r) (by rwa [csVren_symm_csVren,
    csVren_symm_csVren])⟩

end Sol

/-! ## Renaming a process and a configuration -/

namespace VRen

theorem mk_eq_iff (r : VRen α) {υ υ₀ : S.Srt} (y : α υ) (x : α υ₀) :
    (⟨υ, r υ y⟩ : Sigma α) = ⟨υ₀, r υ₀ x⟩ ↔ (⟨υ, y⟩ : Sigma α) = ⟨υ₀, x⟩ :=
  ⟨fun h => r.onSig_injective h, fun h => congrArg r.onSig h⟩

end VRen

/-- A renaming acts on a process, its binders included. -/
def Proc.vren (r : VRen α) : Proc S α ι → Proc S α ι
  | .nil => .nil
  | .par P Q => .par (P.vren r) (Q.vren r)
  | .repl P => .repl (P.vren r)
  | .input u x P => .input (Val.vren r u) (r _ x) (P.vren r)
  | .output u v P => .output (Val.vren r u) (Val.vren r v) (P.vren r)
  | .ite u v P Q => .ite (Val.vren r u) (Val.vren r v) (P.vren r) (Q.vren r)
  | .new x P => .new (r _ x) (P.vren r)
  | .wait P => .wait (P.vren r)

@[simp] theorem Proc.vren_nil (r : VRen α) : (Proc.nil : Proc S α ι).vren r = .nil := rfl

@[simp] theorem Proc.vren_par (r : VRen α) (P Q : Proc S α ι) :
    (P.par Q).vren r = .par (P.vren r) (Q.vren r) := rfl

@[simp] theorem Proc.vren_repl (r : VRen α) (P : Proc S α ι) :
    P.repl.vren r = .repl (P.vren r) := rfl

@[simp] theorem Proc.vren_input (r : VRen α) {τ υ : S.Srt} (u : Val S α ι τ) (x : α υ)
    (P : Proc S α ι) : (Proc.input u x P).vren r = .input (Val.vren r u) (r υ x) (P.vren r) :=
  rfl

@[simp] theorem Proc.vren_output (r : VRen α) {τ υ : S.Srt} (u : Val S α ι τ)
    (v : Val S α ι υ) (P : Proc S α ι) :
    (Proc.output u v P).vren r = .output (Val.vren r u) (Val.vren r v) (P.vren r) := rfl

@[simp] theorem Proc.vren_ite (r : VRen α) {τ : S.Srt} (u v : Val S α ι τ) (P Q : Proc S α ι) :
    (Proc.ite u v P Q).vren r = .ite (Val.vren r u) (Val.vren r v) (P.vren r) (Q.vren r) := rfl

@[simp] theorem Proc.vren_new (r : VRen α) {τ : S.Srt} (x : α τ) (P : Proc S α ι) :
    (Proc.new x P).vren r = .new (r τ x) (P.vren r) := rfl

@[simp] theorem Proc.vren_wait (r : VRen α) (P : Proc S α ι) :
    P.wait.vren r = .wait (P.vren r) := rfl

/-- A renaming acts on a pre-configuration. -/
def PreConfig.vren (r : VRen α) (K : PreConfig S α ι) : PreConfig S α ι :=
  ⟨K.names, K.running.map (Proc.vren r), K.waiting.map (Proc.vren r)⟩

@[simp] theorem PreConfig.vren_mk (r : VRen α) (N : ι → Finset S.Op)
    (Pe Pa : Multiset (Proc S α ι)) :
    PreConfig.vren r ⟨N, Pe, Pa⟩ = ⟨N, Pe.map (Proc.vren r), Pa.map (Proc.vren r)⟩ := rfl

/-- A renaming acts on a symbolic configuration. -/
def SymbConfig.vren (r : VRen α) (J : SymbConfig S α ι) : SymbConfig S α ι :=
  ⟨PreConfig.vren r J.config, csVren r J.sys⟩

@[simp] theorem SymbConfig.vren_mk (r : VRen α) (K : PreConfig S α ι) (Γ : CSystem S α ι) :
    SymbConfig.vren r ⟨K, Γ⟩ = ⟨PreConfig.vren r K, csVren r Γ⟩ := rfl

@[simp] theorem Val.vren_symm_vren (r : VRen α) {τ : S.Srt} (u : Val S α ι τ) :
    Val.vren (VRen.symm r) (Val.vren r u) = u :=
  funext fun i => Term.vren_symm_vren r (u i)

@[simp] theorem Proc.vren_symm_vren (r : VRen α) (P : Proc S α ι) :
    (P.vren r).vren (VRen.symm r) = P := by
  have hvar : ∀ {τ : S.Srt} (x : α τ), VRen.symm r τ (r τ x) = x :=
    fun x => (r _).symm_apply_apply x
  induction P with
  | nil => rfl
  | par P Q ihP ihQ => rw [Proc.vren_par, Proc.vren_par, ihP, ihQ]
  | repl P ih => rw [Proc.vren_repl, Proc.vren_repl, ih]
  | input u x P ih => rw [Proc.vren_input, Proc.vren_input, ih, hvar, Val.vren_symm_vren]
  | output u v P ih =>
    rw [Proc.vren_output, Proc.vren_output, ih, Val.vren_symm_vren, Val.vren_symm_vren]
  | ite u v P Q ihP ihQ =>
    rw [Proc.vren_ite, Proc.vren_ite, ihP, ihQ, Val.vren_symm_vren, Val.vren_symm_vren]
  | new x P ih => rw [Proc.vren_new, Proc.vren_new, ih, hvar]
  | wait P ih => rw [Proc.vren_wait, Proc.vren_wait, ih]

@[simp] theorem PreConfig.vren_symm_vren (r : VRen α) (K : PreConfig S α ι) :
    (K.vren r).vren (VRen.symm r) = K := by
  obtain ⟨N, Pe, Pa⟩ := K
  simp only [PreConfig.vren_mk, Multiset.map_map, Function.comp_def, Proc.vren_symm_vren,
    PreConfig.mk.injEq, true_and]
  exact ⟨Multiset.map_id Pe, Multiset.map_id Pa⟩

@[simp] theorem SymbConfig.vren_symm_vren (r : VRen α) (J : SymbConfig S α ι) :
    (J.vren r).vren (VRen.symm r) = J := by
  obtain ⟨K, Γ⟩ := J
  rw [SymbConfig.vren_mk, SymbConfig.vren_mk, PreConfig.vren_symm_vren, csVren_symm_csVren]

section Subst

variable [DecidableEq (Sigma α)]

theorem Val.vren_substVar (r : VRen α) {τ υ₀ : S.Srt} (u : Val S α ι τ) (x : α υ₀)
    (t : Val S α ι υ₀) :
    Val.vren r (u.substVar x t) = (Val.vren r u).substVar (r υ₀ x) (Val.vren r t) := by
  funext i
  simp only [Val.substVar, Val.vren_apply, Term.vren, Term.subst_subst]
  refine congrArg (fun σ => Term.subst σ (u i)) (funext fun υ => funext fun y => ?_)
  by_cases h : (⟨υ, y⟩ : Sigma α) = ⟨υ₀, x⟩
  · obtain ⟨rfl, hy⟩ := Sigma.ext_iff.mp h
    obtain rfl := eq_of_heq hy
    simp [VRen.toSubst]
  · rw [Term.substVar_of_ne _ _ _ h]
    simp only [VRen.toSubst, Term.subst_var]
    rw [Term.substVar_of_ne _ _ _ fun hc => h ((r.mk_eq_iff y x).mp hc)]

theorem Proc.vren_substVar (r : VRen α) {υ₀ : S.Srt} (x : α υ₀) (t : Val S α ι υ₀)
    (P : Proc S α ι) :
    (P.substVar x t).vren r = (P.vren r).substVar (r υ₀ x) (Val.vren r t) := by
  induction P with
  | nil => rfl
  | par P Q ihP ihQ => simp only [Proc.substVar, Proc.vren_par, ihP, ihQ]
  | repl P ih => simp only [Proc.substVar, Proc.vren_repl, ih]
  | input u y P ih =>
    simp only [Proc.substVar, Proc.vren_input, Val.vren_substVar]
    by_cases h : (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α)
    · rw [ite_eq_left h, ite_eq_left ((r.mk_eq_iff y x).mpr h)]
    · rw [ite_eq_right h, ite_eq_right fun hc => h ((r.mk_eq_iff y x).mp hc), ih]
  | output u v P ih => simp only [Proc.substVar, Proc.vren_output, Val.vren_substVar, ih]
  | ite u v P Q ihP ihQ =>
    simp only [Proc.substVar, Proc.vren_ite, Val.vren_substVar, ihP, ihQ]
  | new y P ih =>
    simp only [Proc.substVar, Proc.vren_new]
    by_cases h : (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α)
    · rw [ite_eq_left h, ite_eq_left ((r.mk_eq_iff y x).mpr h)]
    · rw [ite_eq_right h, ite_eq_right fun hc => h ((r.mk_eq_iff y x).mp hc), ih]
  | wait P ih => simp only [Proc.substVar, Proc.vren_wait, ih]

end Subst

section Bound

@[simp] theorem mem_boundVars_vren (r : VRen α) {P : Proc S α ι} {p : Sigma α} :
    r.onSig p ∈ (P.vren r).boundVars ↔ p ∈ P.boundVars := by
  induction P with
  | nil => simp [Proc.boundVars]
  | par P Q ihP ihQ => simp [Proc.boundVars, ihP, ihQ]
  | repl P ih => simpa [Proc.boundVars] using ih
  | input u y P ih =>
    simp only [Proc.vren_input, Proc.boundVars, Set.mem_insert_iff, ih]
    exact or_congr_left ⟨fun h => r.onSig_injective h, fun h => congrArg r.onSig h⟩
  | output u v P ih => simpa [Proc.boundVars] using ih
  | ite u v P Q ihP ihQ => simp [Proc.boundVars, ihP, ihQ]
  | new y P ih =>
    simp only [Proc.vren_new, Proc.boundVars, Set.mem_insert_iff, ih]
    exact or_congr_left ⟨fun h => r.onSig_injective h, fun h => congrArg r.onSig h⟩
  | wait P ih => simpa [Proc.boundVars] using ih

@[simp] theorem mem_boundVars_preConfig_vren (r : VRen α) {K : PreConfig S α ι} {p : Sigma α} :
    r.onSig p ∈ (PreConfig.vren r K).boundVars ↔ p ∈ K.boundVars := by
  simp only [PreConfig.boundVars, PreConfig.vren, Set.mem_union, Set.mem_iUnion,
    Multiset.mem_map]
  constructor
  · rintro (⟨P, ⟨Q, hQ, rfl⟩, hP⟩ | ⟨P, ⟨Q, hQ, rfl⟩, hP⟩)
    · exact Or.inl ⟨Q, hQ, (mem_boundVars_vren r).mp hP⟩
    · exact Or.inr ⟨Q, hQ, (mem_boundVars_vren r).mp hP⟩
  · rintro (⟨P, hP, hp⟩ | ⟨P, hP, hp⟩)
    · exact Or.inl ⟨P.vren r, ⟨P, hP, rfl⟩, (mem_boundVars_vren r).mpr hp⟩
    · exact Or.inr ⟨P.vren r, ⟨P, hP, rfl⟩, (mem_boundVars_vren r).mpr hp⟩

end Bound

/-! ## The identity, composition, and transpositions -/

namespace VRen

/-- The renaming that changes nothing. -/
def id : VRen α := fun _ => Equiv.refl _

/-- Renaming twice. -/
def comp (r r' : VRen α) : VRen α := fun τ => (r τ).trans (r' τ)

@[simp] theorem comp_apply (r r' : VRen α) (τ : S.Srt) (x : α τ) :
    r.comp r' τ x = r' τ (r τ x) := rfl

@[simp] theorem id_apply (τ : S.Srt) (x : α τ) : VRen.id τ x = x := rfl

end VRen

@[simp] theorem Term.vren_id {τ : S.Srt} (t : Term S α τ) : Term.vren VRen.id t = t := by
  induction t with
  | var x => rfl
  | app f hf ts ih => rw [Term.vren_app]; exact congrArg _ (funext ih)

@[simp] theorem Term.vren_comp (r r' : VRen α) {τ : S.Srt} (t : Term S α τ) :
    Term.vren (r.comp r') t = Term.vren r' (Term.vren r t) := by
  induction t with
  | var x => rfl
  | app f hf ts ih => rw [Term.vren_app, Term.vren_app, Term.vren_app]; exact congrArg _ (funext ih)

@[simp] theorem Val.vren_id {τ : S.Srt} (u : Val S α ι τ) : Val.vren VRen.id u = u :=
  funext fun i => Term.vren_id (u i)

@[simp] theorem Val.vren_comp (r r' : VRen α) {τ : S.Srt} (u : Val S α ι τ) :
    Val.vren (r.comp r') u = Val.vren r' (Val.vren r u) :=
  funext fun i => Term.vren_comp r r' (u i)

@[simp] theorem Item.vren_id (it : Item S α ι) : Item.vren VRen.id it = it := by
  cases it <;> simp [Item.vren]

@[simp] theorem csVren_id (Γ : CSystem S α ι) : csVren VRen.id Γ = Γ :=
  (List.map_congr_left fun it _ => Item.vren_id it).trans (List.map_id Γ)

@[simp] theorem csVren_comp (r r' : VRen α) (Γ : CSystem S α ι) :
    csVren (r.comp r') Γ = csVren r' (csVren r Γ) := by
  simp only [csVren, List.map_map, Function.comp_def]
  exact List.map_congr_left fun it _ => by cases it <;> simp [Item.vren]

@[simp] theorem Proc.vren_id (P : Proc S α ι) : P.vren VRen.id = P := by
  induction P with
  | nil => rfl
  | par P Q ihP ihQ => rw [Proc.vren_par, ihP, ihQ]
  | repl P ih => rw [Proc.vren_repl, ih]
  | input u x P ih => rw [Proc.vren_input, ih, Val.vren_id, VRen.id_apply]
  | output u v P ih => rw [Proc.vren_output, ih, Val.vren_id, Val.vren_id]
  | ite u v P Q ihP ihQ => rw [Proc.vren_ite, ihP, ihQ, Val.vren_id, Val.vren_id]
  | new x P ih => rw [Proc.vren_new, ih, VRen.id_apply]
  | wait P ih => rw [Proc.vren_wait, ih]

@[simp] theorem Proc.vren_comp (r r' : VRen α) (P : Proc S α ι) :
    P.vren (r.comp r') = (P.vren r).vren r' := by
  induction P with
  | nil => rfl
  | par P Q ihP ihQ => rw [Proc.vren_par, Proc.vren_par, Proc.vren_par, ihP, ihQ]
  | repl P ih => rw [Proc.vren_repl, Proc.vren_repl, Proc.vren_repl, ih]
  | input u x P ih =>
    rw [Proc.vren_input, Proc.vren_input, Proc.vren_input, ih, Val.vren_comp, VRen.comp_apply]
  | output u v P ih =>
    rw [Proc.vren_output, Proc.vren_output, Proc.vren_output, ih, Val.vren_comp, Val.vren_comp]
  | ite u v P Q ihP ihQ =>
    rw [Proc.vren_ite, Proc.vren_ite, Proc.vren_ite, ihP, ihQ, Val.vren_comp, Val.vren_comp]
  | new x P ih => rw [Proc.vren_new, Proc.vren_new, Proc.vren_new, ih, VRen.comp_apply]
  | wait P ih => rw [Proc.vren_wait, Proc.vren_wait, Proc.vren_wait, ih]

@[simp] theorem PreConfig.vren_id (K : PreConfig S α ι) : K.vren VRen.id = K := by
  obtain ⟨N, Pe, Pa⟩ := K
  simp only [PreConfig.vren_mk, Proc.vren_id, PreConfig.mk.injEq, true_and]
  exact ⟨Multiset.map_id Pe, Multiset.map_id Pa⟩

@[simp] theorem PreConfig.vren_comp (r r' : VRen α) (K : PreConfig S α ι) :
    K.vren (r.comp r') = (K.vren r).vren r' := by
  obtain ⟨N, Pe, Pa⟩ := K
  simp only [PreConfig.vren_mk, Multiset.map_map, Function.comp_def, Proc.vren_comp]

@[simp] theorem SymbConfig.vren_id (J : SymbConfig S α ι) : J.vren VRen.id = J := by
  obtain ⟨K, Γ⟩ := J
  rw [SymbConfig.vren_mk, PreConfig.vren_id, csVren_id]

@[simp] theorem SymbConfig.vren_comp (r r' : VRen α) (J : SymbConfig S α ι) :
    J.vren (r.comp r') = (J.vren r).vren r' := by
  obtain ⟨K, Γ⟩ := J
  rw [SymbConfig.vren_mk, SymbConfig.vren_mk, SymbConfig.vren_mk, PreConfig.vren_comp,
    csVren_comp]

section Swap

variable [DecidableEq (Sigma α)]

/-- The function exchanging two variables of one sort and fixing every other variable. -/
noncomputable def swapFun {υ : S.Srt} (a b : α υ) : ∀ τ : S.Srt, α τ → α τ := fun τ x =>
  if h : (⟨τ, x⟩ : Sigma α) = ⟨υ, a⟩ then cast (congrArg α (congrArg Sigma.fst h).symm) b
  else if h : (⟨τ, x⟩ : Sigma α) = ⟨υ, b⟩ then cast (congrArg α (congrArg Sigma.fst h).symm) a
  else x

@[simp] theorem swapFun_left {υ : S.Srt} (a b : α υ) : swapFun (α := α) a b υ a = b := by
  simp [swapFun]

@[simp] theorem swapFun_right {υ : S.Srt} (a b : α υ) : swapFun (α := α) a b υ b = a := by
  by_cases h : b = a
  · subst h
    simp [swapFun]
  · simp [swapFun, fun hc => h (by simpa using hc)]

theorem swapFun_of_ne {υ τ : S.Srt} (a b : α υ) (x : α τ)
    (ha : (⟨τ, x⟩ : Sigma α) ≠ ⟨υ, a⟩) (hb : (⟨τ, x⟩ : Sigma α) ≠ ⟨υ, b⟩) :
    swapFun a b τ x = x := by
  simp [swapFun, ha, hb]

theorem swapFun_involutive {υ : S.Srt} (a b : α υ) (τ : S.Srt) :
    Function.Involutive (swapFun (α := α) a b τ) := by
  intro x
  by_cases ha : (⟨τ, x⟩ : Sigma α) = ⟨υ, a⟩
  · obtain ⟨rfl, hx⟩ := Sigma.ext_iff.mp ha
    obtain rfl := eq_of_heq hx
    rw [swapFun_left, swapFun_right]
  · by_cases hb : (⟨τ, x⟩ : Sigma α) = ⟨υ, b⟩
    · obtain ⟨rfl, hx⟩ := Sigma.ext_iff.mp hb
      obtain rfl := eq_of_heq hx
      rw [swapFun_right, swapFun_left]
    · rw [swapFun_of_ne a b x ha hb, swapFun_of_ne a b x ha hb]

/-- The renaming that exchanges two variables of one sort and fixes everything else. -/
noncomputable def VRen.swapVar {υ : S.Srt} (a b : α υ) : VRen α :=
  fun τ => Function.Involutive.toPerm _ (swapFun_involutive a b τ)

@[simp] theorem VRen.swapVar_apply {υ τ : S.Srt} (a b : α υ) (x : α τ) :
    VRen.swapVar a b τ x = swapFun a b τ x := rfl

@[simp] theorem VRen.swapVar_left {υ : S.Srt} (a b : α υ) : VRen.swapVar (α := α) a b υ a = b :=
  swapFun_left a b

@[simp] theorem VRen.swapVar_right {υ : S.Srt} (a b : α υ) :
    VRen.swapVar (α := α) a b υ b = a := swapFun_right a b

theorem VRen.swapVar_of_ne {υ τ : S.Srt} (a b : α υ) (x : α τ)
    (ha : (⟨τ, x⟩ : Sigma α) ≠ ⟨υ, a⟩) (hb : (⟨τ, x⟩ : Sigma α) ≠ ⟨υ, b⟩) :
    VRen.swapVar a b τ x = x := swapFun_of_ne a b x ha hb

end Swap

/-! ## When two renamings agree -/

section Congr

variable [DecidableEq (Sigma α)] {r r' : VRen α}

theorem Term.vren_congr {τ : S.Srt} {t : Term S α τ}
    (h : ∀ p ∈ t.varFinset, r' p.1 p.2 = r p.1 p.2) : Term.vren r' t = Term.vren r t :=
  subst_congr_of_vars fun υ y hy => congrArg Term.var (h ⟨υ, y⟩ hy)

theorem Val.vren_congr {τ : S.Srt} {u : Val S α ι τ}
    (h : ∀ p ∈ u.vars, r' p.1 p.2 = r p.1 p.2) : Val.vren r' u = Val.vren r u :=
  funext fun i => Term.vren_congr fun p hp =>
    h p (Set.mem_iUnion.mpr ⟨i, by exact_mod_cast hp⟩)

theorem Proc.vren_congr {P : Proc S α ι}
    (hf : ∀ p ∈ P.freeVars, r' p.1 p.2 = r p.1 p.2)
    (hb : ∀ p ∈ P.boundVars, r' p.1 p.2 = r p.1 p.2) : P.vren r' = P.vren r := by
  induction P with
  | nil => rfl
  | par P Q ihP ihQ =>
    rw [Proc.vren_par, Proc.vren_par,
      ihP (fun p hp => hf p (Or.inl hp)) fun p hp => hb p (Or.inl hp),
      ihQ (fun p hp => hf p (Or.inr hp)) fun p hp => hb p (Or.inr hp)]
  | repl P ih => rw [Proc.vren_repl, Proc.vren_repl, ih hf hb]
  | input u x P ih =>
    have hx : r' _ x = r _ x := hb ⟨_, x⟩ (Set.mem_insert _ _)
    rw [Proc.vren_input, Proc.vren_input, hx,
      Val.vren_congr (fun p hp => hf p (Or.inl hp)),
      ih (fun p hp => ?_) fun p hp => hb p (Set.mem_insert_of_mem _ hp)]
    by_cases hpx : p = ⟨_, x⟩
    · rw [hpx]; exact hx
    · exact hf p (Or.inr ⟨hp, hpx⟩)
  | output u v P ih =>
    rw [Proc.vren_output, Proc.vren_output,
      Val.vren_congr (fun p hp => hf p (Or.inl (Or.inl hp))),
      Val.vren_congr (fun p hp => hf p (Or.inl (Or.inr hp))),
      ih (fun p hp => hf p (Or.inr hp)) hb]
  | ite u v P Q ihP ihQ =>
    rw [Proc.vren_ite, Proc.vren_ite,
      Val.vren_congr (fun p hp => hf p (Or.inl (Or.inl (Or.inl hp)))),
      Val.vren_congr (fun p hp => hf p (Or.inl (Or.inl (Or.inr hp)))),
      ihP (fun p hp => hf p (Or.inl (Or.inr hp))) (fun p hp => hb p (Or.inl hp)),
      ihQ (fun p hp => hf p (Or.inr hp)) fun p hp => hb p (Or.inr hp)]
  | new x P ih =>
    have hx : r' _ x = r _ x := hb ⟨_, x⟩ (Set.mem_insert _ _)
    rw [Proc.vren_new, Proc.vren_new, hx,
      ih (fun p hp => ?_) fun p hp => hb p (Set.mem_insert_of_mem _ hp)]
    by_cases hpx : p = ⟨_, x⟩
    · rw [hpx]; exact hx
    · exact hf p ⟨hp, hpx⟩
  | wait P ih => rw [Proc.vren_wait, Proc.vren_wait, ih hf hb]

theorem Item.vren_congr {it : Item S α ι}
    (hv : ∀ p ∈ Item.varSet it, r' p.1 p.2 = r p.1 p.2)
    (hb : ∀ p, Item.bound it = some p → r' p.1 p.2 = r p.1 p.2) :
    Item.vren r' it = Item.vren r it := by
  cases it with
  | pub w t => rw [Item.vren, Item.vren, hb _ rfl, Val.vren_congr hv]
  | ded x => rw [Item.vren, Item.vren, hb _ rfl]
  | eq u v =>
    rw [Item.vren, Item.vren, Val.vren_congr (fun p hp => hv p (Or.inl hp)),
      Val.vren_congr fun p hp => hv p (Or.inr hp)]
  | neq u v =>
    rw [Item.vren, Item.vren, Val.vren_congr (fun p hp => hv p (Or.inl hp)),
      Val.vren_congr fun p hp => hv p (Or.inr hp)]

end Congr

theorem csVren_congr {r r' : VRen α} {Γ : CSystem S α ι}
    (h : ∀ it ∈ Γ, Item.vren r' it = Item.vren r it) : csVren r' Γ = csVren r Γ :=
  List.map_congr_left h

/-! ## `lem:renom_sem_symb` -/

@[simp] theorem Term.vren_constTerm (r : VRen α) {f : S.Op} (h0 : S.arity f = 0) {τ : S.Srt}
    (hτ : S.resSort f = τ) : Term.vren r (constTerm h0 hτ : Term S α τ) = constTerm h0 hτ :=
  constTerm_subst h0 hτ _

section Lemma316

variable [Kinds S] [DecidableEq (Sigma α)] {E : Rules S α}

/-- **`lem:renom_sem_symb`, first half** (for variables): divergence does not see a renaming. -/
theorem symbDiverges_vren [∀ τ : S.Srt, Infinite (α τ)] (r : VRen α)
    {J : SymbConfig S α Bool} : SymbDiverges E (J.vren r) ↔ SymbDiverges E J := by
  simp only [SymbDiverges, SymbConfig.vren, csMap_csVren]
  exact not_congr (sEquiv_csVren r)

variable [DecidableEq S.Op]

/-- **`lem:renom_sem_symb`, second half** (for variables): a renaming transports every rule of
`tab:sem_symb`. A renaming being bijective, the renamed configuration makes the very same step,
which is the thesis' `∃ 𝒥₂'` with `𝒥₂' = 𝒥₂ρ`. -/
theorem SymbTransition.vren (r : VRen α) {J J' : SymbConfig S α ι}
    (h : SymbTransition J J') : SymbTransition (J.vren r) (J'.vren r) := by
  induction h with
  | @nil N Pe Pa Γ =>
    simp only [SymbConfig.vren_mk, PreConfig.vren_mk, Multiset.map_cons, Proc.vren_nil]
    exact .nil
  | @par N Pe Pa P Q Γ =>
    simp only [SymbConfig.vren_mk, PreConfig.vren_mk, Multiset.map_cons, Proc.vren_par]
    exact .par
  | @repl N Pe Pa P Γ =>
    simp only [SymbConfig.vren_mk, PreConfig.vren_mk, Multiset.map_cons, Proc.vren_repl]
    exact .repl
  | @comm N Pe Pa τ υ u v x t P Q Γ =>
    simp only [SymbConfig.vren_mk, PreConfig.vren_mk, Multiset.map_cons, Proc.vren_input,
      Proc.vren_output, Proc.vren_substVar, csVren_append, csVren_singleton, Item.vren]
    exact .comm
  | @test_true N Pe Pa τ u v P Q Γ =>
    simp only [SymbConfig.vren_mk, PreConfig.vren_mk, Multiset.map_cons, Proc.vren_ite,
      csVren_append, csVren_singleton, Item.vren]
    exact .test_true
  | @test_false N Pe Pa τ u v P Q Γ =>
    simp only [SymbConfig.vren_mk, PreConfig.vren_mk, Multiset.map_cons, Proc.vren_ite,
      csVren_append, csVren_singleton, Item.vren]
    exact .test_false
  | @new N Pe Pa τ x P Γ n hn hτ hfresh =>
    simp only [SymbConfig.vren_mk, PreConfig.vren_mk, Multiset.map_cons, Proc.vren_new,
      Proc.vren_substVar, Val.vren_const, nameTerm, Term.vren_constTerm]
    exact .new hn hτ hfresh
  | @wait N Pe Pa P Γ =>
    simp only [SymbConfig.vren_mk, PreConfig.vren_mk, Multiset.map_cons, Proc.vren_wait]
    exact .wait
  | @next N Pe Pa Γ hPa =>
    simp only [SymbConfig.vren_mk, PreConfig.vren_mk, Multiset.map_zero]
    exact .next fun hc => hPa (Multiset.map_eq_zero.mp hc)
  | @recv N Pe Pa τ υ u x y z P Γ hy hz hyz hyb hzb =>
    simp only [SymbConfig.vren_mk, PreConfig.vren_mk, Multiset.map_cons, Proc.vren_input,
      Proc.vren_substVar, Val.vren_const, Term.vren_var, csVren_append]
    refine SymbTransition.recv (u := Val.vren r u) ?_ ?_ ?_ ?_ ?_
    · exact fun hc => hy (mem_csBound_vren.mp hc)
    · exact fun hc => hz (mem_csBound_vren.mp hc)
    · exact fun hc => hyz ((r.mk_eq_iff y z).mp hc)
    · intro hc
      refine hyb ?_
      have := (mem_boundVars_preConfig_vren (r := r)
        (K := ⟨N, .input u x P ::ₘ Pe, Pa⟩) (p := ⟨υ, y⟩)).mp ?_
      · exact this
      · simpa [PreConfig.vren, Proc.vren] using hc
    · intro hc
      refine hzb ?_
      have := (mem_boundVars_preConfig_vren (r := r)
        (K := ⟨N, .input u x P ::ₘ Pe, Pa⟩) (p := ⟨τ, z⟩)).mp ?_
      · exact this
      · simpa [PreConfig.vren, Proc.vren] using hc
  | @send N Pe Pa τ υ u t z w Q Γ hz hw hzw hzb hwb =>
    simp only [SymbConfig.vren_mk, PreConfig.vren_mk, Multiset.map_cons, Proc.vren_output,
      csVren_append]
    refine SymbTransition.send (u := Val.vren r u) (t := Val.vren r t) ?_ ?_ ?_ ?_ ?_
    · exact fun hc => hz (mem_csBound_vren.mp hc)
    · exact fun hc => hw (mem_csBound_vren.mp hc)
    · exact fun hc => hzw ((r.mk_eq_iff z w).mp hc)
    · intro hc
      refine hzb ?_
      have := (mem_boundVars_preConfig_vren (r := r)
        (K := ⟨N, .output u t Q ::ₘ Pe, Pa⟩) (p := ⟨τ, z⟩)).mp ?_
      · exact this
      · simpa [PreConfig.vren, Proc.vren] using hc
    · intro hc
      refine hwb ?_
      have := (mem_boundVars_preConfig_vren (r := r)
        (K := ⟨N, .output u t Q ::ₘ Pe, Pa⟩) (p := ⟨υ, w⟩)).mp ?_
      · exact this
      · simpa [PreConfig.vren, Proc.vren] using hc

/-- The reflexive transitive closure transports too. -/
theorem SymbTransitions.vren (r : VRen α) {J J' : SymbConfig S α ι}
    (h : SymbTransitions J J') : SymbTransitions (J.vren r) (J'.vren r) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hstep.vren r)

/-- **`lem:renom_sem_symb` for `⇑s`**: a renamed configuration diverges exactly when the original
does. -/
theorem symbDivergesStar_vren [∀ τ : S.Srt, Infinite (α τ)] (r : VRen α)
    {J : SymbConfig S α Bool} : SymbDivergesStar E (J.vren r) ↔ SymbDivergesStar E J := by
  constructor
  · rintro ⟨J', hsteps, hdiv⟩
    refine ⟨J'.vren (VRen.symm r), ?_, ?_⟩
    · have := hsteps.vren (VRen.symm r)
      rwa [SymbConfig.vren_symm_vren] at this
    · rwa [symbDiverges_vren]
  · rintro ⟨J', hsteps, hdiv⟩
    exact ⟨J'.vren r, hsteps.vren r, (symbDiverges_vren r).mpr hdiv⟩

end Lemma316

end Specification
