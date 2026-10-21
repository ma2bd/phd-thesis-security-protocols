import Specification.Equivalences

/-!
# Renaming names (§3.1.1), `prop:renom_diff` and `lem:renom_sem2`

A renaming is a bijective replacement of names by names (§3.1.1). Here it is a permutation of
the function symbols that maps names to names of the same sort and fixes everything else: the
thesis' bijections between two *finite* sets of names extend to such a permutation, there
being infinitely many names of each sort.

Renaming a term is chapter 2's replacement of free constants, so the stability of `=_E` under
renaming is `Preliminaires.conv_replaceConsts` — the point of the thesis' hypothesis that the
names are free in `E` (`FreeNames`). Everything else in this file is bookkeeping: renaming
commutes with substitution (names are closed terms), with reindexing, and with composition,
it fixes public configurations (they contain no name), and hence

* **`lem:renom_sem2`**: `→` and `↑` are compatible with renaming (`Transition.rename`,
  `Diverges.rename`, and the `iff` forms);
* **`prop:renom_diff`**: diff-equivalence is stable under renaming (`DiffEquiv.rename`).

The thesis states `prop:renom_diff` as `≈nam ⊆ ≈sel`, which relates configurations restricting
*different* sets of names; under the convention of §3.1.4 adopted here — a double
configuration restricts simple names — `≈sel` relates the two projections of one such
configuration, so the statement it can express is that `≈sel` is preserved by renaming both
sides, which is what "la diff-équivalence est stable par renommage" says.
-/

namespace Specification

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι ι' : Type}

/-- Transporting an application along an equality of sorts. -/
theorem cast_app {n : S.Op} {τ τ' : S.Srt} (h : τ = τ') (hτ : S.resSort n = τ)
    (ts : (i : Fin (S.arity n)) → Term S α (S.argSort n i)) :
    (h ▸ (Term.app n hτ ts : Term S α τ)) = Term.app n (hτ.trans h) ts := by
  subst h; rfl

/-- Two constants of the same symbol are equal: with no arguments there is nothing else to
compare, and the sort equations are proofs of the same proposition. -/
theorem app_eq_app_of_eq {m n : S.Op} (hmn : m = n) (h0 : S.arity n = 0) {τ : S.Srt}
    (hm : S.resSort m = τ) (hn : S.resSort n = τ)
    (ts : (i : Fin (S.arity m)) → Term S α (S.argSort m i))
    (us : (i : Fin (S.arity n)) → Term S α (S.argSort n i)) :
    (Term.app m hm ts : Term S α τ) = Term.app n hn us := by
  subst hmn
  exact congrArg _ (funext fun i => (Fin.cast h0 i).elim0)

section Kinds

variable [Kinds S]

/-- The names are free constants of `E` (§3.1.1). By chapter 2 this is exactly what makes
`=_E` stable under replacement of names, renamings included. -/
def FreeNames (E : Rules S α) : Prop := ∀ n, Kinds.Nm n → FreeSem E n

/-- A *renaming* of names (§3.1.1): a permutation of the symbols mapping names to names of
the same sort and fixing everything else. -/
structure Renaming (S : Signature) [Kinds S] where
  /-- The underlying permutation. -/
  perm : Equiv.Perm S.Op
  /-- Names go to names. -/
  nm : ∀ n, Kinds.Nm n → Kinds.Nm (perm n)
  /-- Sorts are preserved. -/
  resSort : ∀ n, Kinds.Nm n → S.resSort (perm n) = S.resSort n
  /-- Symbols other than names are fixed. -/
  fix : ∀ f, ¬ Kinds.Nm f → perm f = f

namespace Renaming

variable (ρ : Renaming S)

/-- The inverse renaming. -/
def symm : Renaming S where
  perm := ρ.perm.symm
  nm n hn := by
    by_contra hc
    rw [← ρ.fix _ hc, Equiv.apply_symm_apply] at hc
    exact hc hn
  resSort n hn := by
    have hn' : Kinds.Nm (ρ.perm.symm n) := by
      by_contra hc
      rw [← ρ.fix _ hc, Equiv.apply_symm_apply] at hc
      exact hc hn
    have := ρ.resSort _ hn'
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  fix f hf := ρ.perm.symm_apply_eq.mpr (ρ.fix f hf).symm

/-- Composing two renamings. -/
def comp (ρ σ : Renaming S) : Renaming S where
  perm := ρ.perm.trans σ.perm
  nm n hn := σ.nm _ (ρ.nm n hn)
  resSort n hn := by
    rw [Equiv.trans_apply, σ.resSort _ (ρ.nm n hn), ρ.resSort n hn]
  fix f hf := by rw [Equiv.trans_apply, ρ.fix f hf, σ.fix f hf]

/-- The renaming that swaps two names of the same sort. A family of these is what
`prop:equiv_att_dict` uses to replace the names a run created by the ones the attacker creates
itself. -/
def swap [DecidableEq S.Op] {m n : S.Op} (hm : Kinds.Nm m) (hn : Kinds.Nm n)
    (hsort : S.resSort m = S.resSort n) : Renaming S where
  perm := Equiv.swap m n
  nm f hf := by
    rcases eq_or_ne f m with rfl | hfm
    · simpa using hn
    · rcases eq_or_ne f n with rfl | hfn
      · simpa using hm
      · rwa [Equiv.swap_apply_of_ne_of_ne hfm hfn]
  resSort f _ := by
    rcases eq_or_ne f m with rfl | hfm
    · rw [Equiv.swap_apply_left, hsort]
    · rcases eq_or_ne f n with rfl | hfn
      · rw [Equiv.swap_apply_right, hsort]
      · rw [Equiv.swap_apply_of_ne_of_ne hfm hfn]
  fix f hf :=
    Equiv.swap_apply_of_ne_of_ne (fun h => hf (by rw [h]; exact hm))
      (fun h => hf (by rw [h]; exact hn))

@[simp] theorem swap_perm_left [DecidableEq S.Op] {m n : S.Op} (hm : Kinds.Nm m)
    (hn : Kinds.Nm n)
    (hsort : S.resSort m = S.resSort n) : (swap hm hn hsort).perm m = n :=
  Equiv.swap_apply_left m n

@[simp] theorem symm_perm_apply (f : S.Op) : ρ.symm.perm f = ρ.perm.symm f := rfl

@[simp] theorem perm_symm_perm (f : S.Op) : ρ.perm (ρ.symm.perm f) = f :=
  ρ.perm.apply_symm_apply f

@[simp] theorem symm_perm_perm (f : S.Op) : ρ.symm.perm (ρ.perm f) = f :=
  ρ.perm.symm_apply_apply f

open Classical in
/-- The replacement of free constants that a renaming performs: each name goes to its
image. -/
noncomputable def consts (α : S.Srt → Type) :
    ∀ f : S.Op, Option (Term S α (S.resSort f)) := fun f =>
  if h : Kinds.Nm f then some (nameTerm (ρ.nm f h) (ρ.resSort f h)) else none

theorem consts_eq_some {f : S.Op} (hf : Kinds.Nm f) :
    ρ.consts α f = some (nameTerm (ρ.nm f hf) (ρ.resSort f hf)) := by
  simp [consts, hf]

theorem consts_eq_none {f : S.Op} (hf : ¬ Kinds.Nm f) : ρ.consts α f = none := by
  simp [consts, hf]

theorem replaced_consts {f : S.Op} : Replaced (ρ.consts α) f ↔ Kinds.Nm f := by
  by_cases hf : Kinds.Nm f
  · simp [Replaced, ρ.consts_eq_some (α := α) hf, hf]
  · simp [Replaced, ρ.consts_eq_none (α := α) hf, hf]

end Renaming

/-- Substituting inside a name changes nothing: a name is a constant. -/
@[simp] theorem nameTerm_subst {n : S.Op} (hn : Kinds.Nm n) {τ : S.Srt}
    (hτ : S.resSort n = τ) (σ : Subst S α α) :
    (nameTerm hn hτ : Term S α τ).subst σ = nameTerm hn hτ := by
  simp [nameTerm]

/-- A name is a closed term. -/
@[simp] theorem varFinset_nameTerm [DecidableEq (Sigma α)] {n : S.Op} (hn : Kinds.Nm n)
    {τ : S.Srt} (hτ : S.resSort n = τ) : (nameTerm hn hτ : Term S α τ).varFinset = ∅ := by
  simp [nameTerm]

/-- The only symbol of a name is the name itself. -/
theorem occurs_nameTerm {n f : S.Op} (hn : Kinds.Nm n) {τ : S.Srt} (hτ : S.resSort n = τ)
    (h : Occurs f (nameTerm hn hτ : Term S α τ)) : f = n :=
  eq_of_occurs_constTerm (Kinds.nm_arity n hn) hτ h

/-! ## Renaming terms -/

/-- `t ρ`: the term `t` with its names renamed. -/
noncomputable def renameTerm (ρ : Renaming S) {τ : S.Srt} (t : Term S α τ) : Term S α τ :=
  replaceConsts (ρ.consts α) t

@[simp] theorem renameTerm_var (ρ : Renaming S) {τ : S.Srt} (x : α τ) :
    renameTerm ρ (.var x : Term S α τ) = .var x := rfl

theorem renameTerm_app_nm (ρ : Renaming S) {n : S.Op} (hn : Kinds.Nm n) {τ : S.Srt}
    (hτ : S.resSort n = τ) (ts : (i : Fin (S.arity n)) → Term S α (S.argSort n i)) :
    renameTerm ρ (.app n hτ ts) = hτ ▸ nameTerm (ρ.nm n hn) (ρ.resSort n hn) :=
  replaceConsts_app_some (ρ.consts_eq_some hn) hτ ts

theorem renameTerm_app_not_nm (ρ : Renaming S) {f : S.Op} (hf : ¬ Kinds.Nm f) {τ : S.Srt}
    (hτ : S.resSort f = τ) (ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) :
    renameTerm ρ (.app f hτ ts) = .app f hτ fun i => renameTerm ρ (ts i) :=
  replaceConsts_app_none (ρ.consts_eq_none hf) hτ ts

/-- The name case with the sort equation `rfl`, which is how it comes up in inductions. -/
theorem renameTerm_app_nm' (ρ : Renaming S) {n : S.Op} (hn : Kinds.Nm n)
    (ts : (i : Fin (S.arity n)) → Term S α (S.argSort n i)) :
    renameTerm ρ (.app n rfl ts) = nameTerm (ρ.nm n hn) (ρ.resSort n hn) :=
  replaceConsts_app_some (ρ.consts_eq_some hn) rfl ts

/-- Renaming a name renames it. -/
@[simp] theorem renameTerm_nameTerm (ρ : Renaming S) {n : S.Op} (hn : Kinds.Nm n)
    {τ : S.Srt} (hτ : S.resSort n = τ) :
    renameTerm ρ (nameTerm hn hτ : Term S α τ)
      = hτ ▸ nameTerm (ρ.nm n hn) (ρ.resSort n hn) :=
  renameTerm_app_nm ρ hn hτ _

/-- The inverse renaming undoes a renaming on a name. -/
theorem renameTerm_symm_nameTerm (ρ : Renaming S) {n : S.Op} (hn : Kinds.Nm n) :
    renameTerm ρ.symm (renameTerm ρ (nameTerm hn rfl : Term S α (S.resSort n)))
      = nameTerm hn rfl := by
  have h1 : renameTerm ρ (nameTerm hn rfl : Term S α (S.resSort n))
      = nameTerm (ρ.nm n hn) (ρ.resSort n hn) := renameTerm_app_nm' ρ hn _
  rw [h1, renameTerm_nameTerm ρ.symm (ρ.nm n hn) (ρ.resSort n hn)]
  simp only [nameTerm, constTerm]
  rw [cast_app]
  exact app_eq_app_of_eq (ρ.symm_perm_perm n) (Kinds.nm_arity n hn) _ _ _ _

/-- The inverse renaming undoes a renaming. -/
@[simp] theorem renameTerm_symm_renameTerm (ρ : Renaming S) {τ : S.Srt} (t : Term S α τ) :
    renameTerm ρ.symm (renameTerm ρ t) = t := by
  induction t with
  | var x => rfl
  | app f hf ts ih =>
    subst hf
    by_cases hnm : Kinds.Nm f
    · obtain rfl : ts = fun i => (Fin.cast (Kinds.nm_arity f hnm) i).elim0 :=
        funext fun i => (Fin.cast (Kinds.nm_arity f hnm) i).elim0
      exact renameTerm_symm_nameTerm ρ hnm
    · rw [renameTerm_app_not_nm ρ hnm, renameTerm_app_not_nm ρ.symm hnm]
      exact congrArg _ (funext fun i => ih i)

/-- Renaming a public term changes nothing: it contains no name. -/
theorem renameTerm_of_pub (ρ : Renaming S) {τ : S.Srt} {t : Term S α τ} (ht : PubTerm t) :
    renameTerm ρ t = t := by
  induction t with
  | var x => rfl
  | app f hf ts ih =>
    have hnm : ¬ Kinds.Nm f := fun hc =>
      Kinds.nm_not_pub f hc (ht f (Occurs.head hf ts))
    rw [renameTerm_app_not_nm ρ hnm]
    exact congrArg _ (funext fun i => ih i fun g hg => ht g (Occurs.arg ts i hg))

/-- Renaming commutes with substitution: a name is a closed term, so substituting into it
does nothing. -/
theorem renameTerm_subst (ρ : Renaming S) {τ : S.Srt} (t : Term S α τ) (σ : Subst S α α) :
    renameTerm ρ (t.subst σ) = (renameTerm ρ t).subst fun υ x => renameTerm ρ (σ υ x) := by
  induction t with
  | var x => rfl
  | app f hf ts ih =>
    subst hf
    by_cases hnm : Kinds.Nm f
    · rw [Term.subst_app, renameTerm_app_nm ρ hnm, renameTerm_app_nm ρ hnm]
      simp
    · rw [Term.subst_app, renameTerm_app_not_nm ρ hnm, renameTerm_app_not_nm ρ hnm,
        Term.subst_app]
      exact congrArg _ (funext fun i => ih i)

section Conv

variable {E : Rules S α} [∀ τ : S.Srt, Infinite (α τ)]

/-- **`=_E` is stable under renaming**, by chapter 2's replacement of free constants. -/
theorem conv_renameTerm (ρ : Renaming S) (hfree : FreeNames E) {τ : S.Srt}
    {s t : Term S α τ} (h : Conv E s t) : Conv E (renameTerm ρ s) (renameTerm ρ t) :=
  conv_replaceConsts (fun f hf => hfree f (ρ.replaced_consts.mp hf)) h

/-- Hence renaming reflects `=_E` as well, the inverse renaming being a renaming. -/
theorem conv_renameTerm_iff (ρ : Renaming S) (hfree : FreeNames E) {τ : S.Srt}
    {s t : Term S α τ} : Conv E (renameTerm ρ s) (renameTerm ρ t) ↔ Conv E s t := by
  refine ⟨fun h => ?_, conv_renameTerm ρ hfree⟩
  have := conv_renameTerm ρ.symm hfree h
  rwa [renameTerm_symm_renameTerm, renameTerm_symm_renameTerm] at this

end Conv

/-! ## Renaming values, processes and configurations -/

/-- Renaming the names of a value. -/
noncomputable def Val.rename (ρ : Renaming S) {τ : S.Srt} (u : Val S α ι τ) : Val S α ι τ :=
  fun i => renameTerm ρ (u i)

@[simp] theorem Val.rename_map (ρ : Renaming S) {τ : S.Srt} (u : Val S α ι τ) (f : ι' → ι) :
    (u.rename ρ).map f = (u.map f).rename ρ := rfl

@[simp] theorem Val.rename_const (ρ : Renaming S) {τ : S.Srt} (t : Term S α τ) :
    Val.rename ρ (fun _ : ι => t) = fun _ : ι => renameTerm ρ t := rfl

/-- Renaming a public value changes nothing. -/
theorem Val.rename_of_pub (ρ : Renaming S) {τ : S.Srt} {u : Val S α ι τ} (hu : u.Pub) :
    u.rename ρ = u := funext fun i => renameTerm_of_pub ρ (hu i)

/-- Renaming the names of a process. -/
noncomputable def Proc.rename (ρ : Renaming S) : Proc S α ι → Proc S α ι
  | .nil => .nil
  | .par P Q => .par (P.rename ρ) (Q.rename ρ)
  | .repl P => .repl (P.rename ρ)
  | .input u x P => .input (u.rename ρ) x (P.rename ρ)
  | .output u v P => .output (u.rename ρ) (v.rename ρ) (P.rename ρ)
  | .ite u v P Q => .ite (u.rename ρ) (v.rename ρ) (P.rename ρ) (Q.rename ρ)
  | .new x P => .new x (P.rename ρ)
  | .wait P => .wait (P.rename ρ)

@[simp] theorem Proc.rename_nil (ρ : Renaming S) :
    (Proc.nil : Proc S α ι).rename ρ = .nil := rfl

@[simp] theorem Proc.rename_par (ρ : Renaming S) (P Q : Proc S α ι) :
    (P.par Q).rename ρ = (P.rename ρ).par (Q.rename ρ) := rfl

@[simp] theorem Proc.rename_repl (ρ : Renaming S) (P : Proc S α ι) :
    P.repl.rename ρ = (P.rename ρ).repl := rfl

@[simp] theorem Proc.rename_input (ρ : Renaming S) {τ υ : S.Srt} (u : Val S α ι τ)
    (x : α υ) (P : Proc S α ι) :
    (Proc.input u x P).rename ρ = .input (u.rename ρ) x (P.rename ρ) := rfl

@[simp] theorem Proc.rename_output (ρ : Renaming S) {τ υ : S.Srt} (u : Val S α ι τ)
    (v : Val S α ι υ) (P : Proc S α ι) :
    (Proc.output u v P).rename ρ = .output (u.rename ρ) (v.rename ρ) (P.rename ρ) := rfl

@[simp] theorem Proc.rename_ite (ρ : Renaming S) {τ : S.Srt} (u v : Val S α ι τ)
    (P Q : Proc S α ι) :
    (Proc.ite u v P Q).rename ρ
      = .ite (u.rename ρ) (v.rename ρ) (P.rename ρ) (Q.rename ρ) := rfl

@[simp] theorem Proc.rename_new (ρ : Renaming S) {τ : S.Srt} (x : α τ) (P : Proc S α ι) :
    (Proc.new x P).rename ρ = .new x (P.rename ρ) := rfl

@[simp] theorem Proc.rename_wait (ρ : Renaming S) (P : Proc S α ι) :
    P.wait.rename ρ = (P.rename ρ).wait := rfl

/-- Renaming commutes with reindexing. -/
@[simp] theorem Proc.rename_map (ρ : Renaming S) (P : Proc S α ι) (f : ι' → ι) :
    (P.rename ρ).map f = (P.map f).rename ρ := by
  induction P <;> simp_all [Proc.rename, Proc.map]

/-- Renaming a public process changes nothing. -/
theorem Proc.rename_of_public (ρ : Renaming S) {P : Proc S α ι} (hP : P.Public) :
    P.rename ρ = P := by
  induction P with
  | _ =>
    simp_all [Proc.rename, Proc.Public,
      fun (u : Val S α ι _) => Val.rename_of_pub ρ (u := u)]

section Subst

variable [DecidableEq (Sigma α)]

/-- Renaming commutes with substitution of a value for a variable. -/
theorem Proc.rename_substVar (ρ : Renaming S) {υ₀ : S.Srt} (x : α υ₀) (t : Val S α ι υ₀)
    (P : Proc S α ι) :
    (P.substVar x t).rename ρ = (P.rename ρ).substVar x (t.rename ρ) := by
  have hval : ∀ (τ : S.Srt) (u : Val S α ι τ),
      (u.substVar x t).rename ρ = (u.rename ρ).substVar x (t.rename ρ) := by
    intro τ u
    funext i
    simp only [Val.substVar, Val.rename, renameTerm_subst]
    refine congrArg (fun σ => Term.subst σ (renameTerm ρ (u i)))
      (funext fun υ => funext fun w => ?_)
    by_cases hw : (⟨υ, w⟩ : Sigma α) = ⟨υ₀, x⟩
    · obtain ⟨rfl, hw'⟩ := Sigma.mk.injEq .. ▸ hw
      obtain rfl := eq_of_heq hw'
      simp [Term.substVar_self]
    · rw [Term.substVar_of_ne _ _ _ hw, Term.substVar_of_ne _ _ _ hw, renameTerm_var]
  induction P with
  | input u y P ih =>
    by_cases hy : (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α)
    · simp only [substVar, rename, ite_eq_left hy, hval]
    · simp only [substVar, rename, ite_eq_right hy, hval, ih]
  | new y P ih =>
    by_cases hy : (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α)
    · simp only [substVar, rename, ite_eq_left hy]
    · simp only [substVar, rename, ite_eq_right hy, ih]
  | _ => simp_all [substVar, rename]

end Subst

section Config

variable [DecidableEq S.Op]

/-- Renaming the names of a configuration, the restricted names included. -/
noncomputable def PreConfig.rename (ρ : Renaming S) (K : PreConfig S α ι) :
    PreConfig S α ι where
  names := fun i => (K.names i).image ρ.perm
  running := K.running.map (Proc.rename ρ)
  waiting := K.waiting.map (Proc.rename ρ)

@[simp] theorem PreConfig.rename_names (ρ : Renaming S) (K : PreConfig S α ι) (i : ι) :
    (K.rename ρ).names i = (K.names i).image ρ.perm := rfl

@[simp] theorem PreConfig.rename_running (ρ : Renaming S) (K : PreConfig S α ι) :
    (K.rename ρ).running = K.running.map (Proc.rename ρ) := rfl

@[simp] theorem PreConfig.rename_waiting (ρ : Renaming S) (K : PreConfig S α ι) :
    (K.rename ρ).waiting = K.waiting.map (Proc.rename ρ) := rfl

/-- Renaming commutes with reindexing. -/
@[simp] theorem PreConfig.rename_map (ρ : Renaming S) (K : PreConfig S α ι) (f : ι' → ι) :
    (K.rename ρ).map f = (K.map f).rename ρ := by
  simp [rename, map, Multiset.map_map, Function.comp_def]

/-- Renaming commutes with composition. -/
@[simp] theorem PreConfig.rename_comp (ρ : Renaming S) (K L : PreConfig S α ι) :
    (K.comp L).rename ρ = (K.rename ρ).comp (L.rename ρ) := by
  simp [rename, comp, Finset.image_union]

/-- Renaming a public configuration changes nothing. -/
theorem PreConfig.rename_of_public (ρ : Renaming S) {K : PreConfig S α ι} (hK : K.Public) :
    K.rename ρ = K := by
  obtain ⟨N, Pe, Pa⟩ := K
  have hN : (fun i => (N i).image ρ.perm) = N := funext fun i => by
    rw [show N i = ∅ from hK.names i]
    simp
  have hPe : Pe.map (Proc.rename ρ) = Pe :=
    (Multiset.map_congr (g := id) rfl fun P hP =>
      Proc.rename_of_public ρ (hK.running P hP)).trans (Multiset.map_id Pe)
  have hPa : Pa.map (Proc.rename ρ) = Pa :=
    (Multiset.map_congr (g := id) rfl fun P hP =>
      Proc.rename_of_public ρ (hK.waiting P hP)).trans (Multiset.map_id Pa)
  simp [rename, hN, hPe, hPa]

/-- Renaming keeps the names simple. -/
theorem PreConfig.SimpleNames.rename (ρ : Renaming S) {K : PreConfig S α ι}
    (h : K.SimpleNames) : (K.rename ρ).SimpleNames := fun i j => by simp [h i j]

/-- The inverse renaming undoes a renaming. -/
@[simp] theorem PreConfig.rename_symm_rename (ρ : Renaming S) (K : PreConfig S α ι) :
    (K.rename ρ).rename ρ.symm = K := by
  obtain ⟨N, Pe, Pa⟩ := K
  have hproc : ∀ P : Proc S α ι, (P.rename ρ).rename ρ.symm = P := by
    intro P
    induction P <;> simp_all [Proc.rename, Val.rename, funext_iff]
  have hN : (fun i => ((N i).image ρ.perm).image ρ.symm.perm) = N :=
    funext fun i => by simp [Finset.image_image, Function.comp_def]
  simp [rename, hN, Multiset.map_map, hproc]

end Config

/-! ## `lem:renom_sem2` and `prop:renom_diff` -/

section Semantics

variable {E : Rules S α} [∀ τ : S.Srt, Infinite (α τ)]

/-- Renaming preserves `=ᴱ` on values. -/
theorem Val.Eqv.rename (ρ : Renaming S) (hfree : FreeNames E) {τ : S.Srt}
    {u v : Val S α ι τ} (h : Val.Eqv E u v) : Val.Eqv E (u.rename ρ) (v.rename ρ) :=
  fun i => conv_renameTerm ρ hfree (h i)

/-- Renaming preserves `≠ᴱ` on values: this is where the names being free in `E` matters
twice over. -/
theorem Val.Neqv.rename (ρ : Renaming S) (hfree : FreeNames E) {τ : S.Srt}
    {u v : Val S α ι τ} (h : Val.Neqv E u v) : Val.Neqv E (u.rename ρ) (v.rename ρ) :=
  fun i hc => h i ((conv_renameTerm_iff ρ hfree).mp hc)

/-- Renaming preserves divergence of values. -/
theorem Val.Div.rename (ρ : Renaming S) (hfree : FreeNames E) {τ : S.Srt}
    {u v : Val S α ι τ} (h : Val.Div E u v) : Val.Div E (u.rename ρ) (v.rename ρ) := by
  refine ⟨fun hc => h.1 fun i => ?_, fun hc => h.2 fun i => ?_⟩
  · exact (conv_renameTerm_iff ρ hfree).mp (hc i)
  · exact fun hcc => hc i (conv_renameTerm ρ hfree hcc)

section Config

variable [DecidableEq S.Op]

/-- **`lem:renom_sem2`.** Divergence survives a renaming. -/
theorem Diverges.rename (ρ : Renaming S) (hfree : FreeNames E) {K : PreConfig S α ι}
    (h : Diverges E K) : Diverges E (K.rename ρ) := by
  cases h with
  | comm h => simpa [PreConfig.rename] using Diverges.comm (h.rename ρ hfree)
  | test h => simpa [PreConfig.rename] using Diverges.test (h.rename ρ hfree)

/-- **`lem:renom_sem2`**, in the `iff` form. -/
theorem diverges_rename_iff (ρ : Renaming S) (hfree : FreeNames E) {K : PreConfig S α ι} :
    Diverges E (K.rename ρ) ↔ Diverges E K := by
  refine ⟨fun h => ?_, Diverges.rename ρ hfree⟩
  have := h.rename ρ.symm hfree
  rwa [PreConfig.rename_symm_rename] at this

section Steps

variable [DecidableEq (Sigma α)]

/-- **`lem:renom_sem2`.** A transition survives a renaming. -/
theorem Transition.rename (ρ : Renaming S) (hfree : FreeNames E)
    {K K' : PreConfig S α ι} (h : Transition E K K') :
    Transition E (K.rename ρ) (K'.rename ρ) := by
  induction h with
  | nil => simpa [PreConfig.rename] using Transition.nil
  | par => simpa [PreConfig.rename] using Transition.par
  | repl => simpa [PreConfig.rename] using Transition.repl
  | comm h =>
    simpa [PreConfig.rename, Proc.rename_substVar] using
      Transition.comm (h.rename ρ hfree)
  | test_true h =>
    simpa [PreConfig.rename] using Transition.test_true (h.rename ρ hfree)
  | test_false h =>
    simpa [PreConfig.rename] using Transition.test_false (h.rename ρ hfree)
  | @new N Pe Pa τ x P n hn hτ hfresh =>
    have hfresh' : ∀ i, ρ.perm n ∉ (N i).image ρ.perm := fun i hc => by
      obtain ⟨m, hm, hmeq⟩ := Finset.mem_image.mp hc
      exact hfresh i (ρ.perm.injective hmeq ▸ hm)
    have hstep := Transition.new (E := E) (N := fun i => (N i).image ρ.perm)
      (Pe := Pe.map (Proc.rename ρ)) (Pa := Pa.map (Proc.rename ρ)) (x := x)
      (P := P.rename ρ) (ρ.nm n hn) ((ρ.resSort n hn).trans hτ) hfresh'
    simpa [PreConfig.rename, Proc.rename_substVar, Finset.image_insert, Val.rename,
      renameTerm_app_nm ρ hn, cast_app, nameTerm, constTerm] using hstep
  | wait => simpa [PreConfig.rename] using Transition.wait
  | next h => exact Transition.next (by simpa [PreConfig.rename] using h)

/-- **`lem:renom_sem2`.** Several transitions survive a renaming. -/
theorem Transitions.rename (ρ : Renaming S) (hfree : FreeNames E)
    {K K' : PreConfig S α ι} (h : Transitions E K K') :
    Transitions E (K.rename ρ) (K'.rename ρ) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hstep.rename ρ hfree)

/-- **`lem:renom_sem2`**, in the `iff` form the thesis states: renaming changes neither `→` nor `↑`.
-/
theorem transition_rename_iff (ρ : Renaming S) (hfree : FreeNames E)
    {K K' : PreConfig S α ι} :
    Transition E (K.rename ρ) (K'.rename ρ) ↔ Transition E K K' := by
  refine ⟨fun h => ?_, Transition.rename ρ hfree⟩
  have := h.rename ρ.symm hfree
  rwa [PreConfig.rename_symm_rename, PreConfig.rename_symm_rename] at this

/-- Reaching a divergent configuration survives a renaming. -/
theorem DivergesStar.rename (ρ : Renaming S) (hfree : FreeNames E) {K : PreConfig S α ι}
    (h : DivergesStar E K) : DivergesStar E (K.rename ρ) := by
  obtain ⟨K', hstep, hdiv⟩ := h
  exact ⟨K'.rename ρ, hstep.rename ρ hfree, hdiv.rename ρ hfree⟩

/-- **`prop:renom_diff`.** Diff-equivalence is stable under renaming. -/
theorem DiffEquiv.rename (ρ : Renaming S) (hfree : FreeNames E)
    {K₁ K₂ : PreConfig S α Unit} (h : DiffEquiv E K₁ K₂) :
    DiffEquiv E (K₁.rename ρ) (K₂.rename ρ) := by
  obtain ⟨K, hsimple, hnd, rfl, rfl⟩ := h
  refine ⟨K.rename ρ, hsimple.rename ρ, fun L hL hLcl hdiv => hnd L hL hLcl ?_, ?_, ?_⟩
  · -- a public attacker is not touched by the renaming, so the divergence renames back
    rw [show (diag L).comp (K.rename ρ) = ((diag L).comp K).rename ρ from by
      rw [PreConfig.rename_comp, PreConfig.rename_of_public ρ (diag_public hL)]] at hdiv
    have := hdiv.rename ρ.symm hfree
    rwa [PreConfig.rename_symm_rename] at this
  · simp
  · simp

end Steps

end Config

end Semantics

end Kinds

end Specification
