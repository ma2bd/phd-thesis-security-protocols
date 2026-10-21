import Specification.Renaming

/-!
# Publishing names (the relation `≼pub_n` of §3.3.2)

The completeness half of `th:cc_sem_ouv` has to turn the *attacker's* own restricted names into free
public constants: the attacker of the ordinary semantics may execute `new x`, while the attacker of
the open semantics has no such rule and can only use what lies in `ℱpub[𝒮]`. The thesis' relation
`𝒦₁ ≼pub_n 𝒦₂` performs that replacement.

A `Publication` is the data of the thesis' `ρ`: a finite set of names, each sent injectively to
a free public constant. `publish` is the replacement, `unpublish` the inverse one, and
`unpublish_publish` says they undo each other on terms that do not already mention the image
constants — which is what "constante libre publique n'apparaissant pas dans `𝒦₁`" is for.
Both replacements being of *free constants*, chapter 2's `conv_replaceConsts` gives

  `Conv E (publish ρ s) (publish ρ t) ↔ Conv E s t`

(`conv_publish_iff`), and the `iff` is what the rules (test-2) and (div-*) need, since they
assert a *failure* of `=_E`.
-/

namespace Specification

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-- Two replacements agreeing on the symbols of a term act on it the same way. -/
theorem replaceConsts_congr {g g' : ∀ f : S.Op, Option (Term S α (S.resSort f))}
    {τ : S.Srt} {t : Term S α τ} (h : ∀ f, Occurs f t → g f = g' f) :
    replaceConsts g t = replaceConsts g' t := by
  induction t with
  | var x => rfl
  | app f hf ts ih =>
    have hf' := h f (Occurs.head hf ts)
    cases hg : g f with
    | some u =>
      rw [replaceConsts_app_some hg hf ts, replaceConsts_app_some (hf'.symm.trans hg) hf ts]
    | none =>
      rw [replaceConsts_app_none hg hf ts, replaceConsts_app_none (hf'.symm.trans hg) hf ts]
      exact congrArg _ (funext fun i => ih i fun g₀ hg₀ => h g₀ (Occurs.arg ts i hg₀))

section Kinds

variable [Kinds S]

/-- The data of `≼pub_n`: a finite set of names, each published as a free public constant of
the same sort, injectively, with a left inverse. -/
structure Publication (S : Signature) [Kinds S] where
  /-- The names that are published. -/
  dom : Finset S.Op
  /-- Where each of them goes. -/
  img : S.Op → S.Op
  /-- A partial left inverse of `img`. -/
  inv : S.Op → S.Op
  /-- Only names are published. -/
  nm : ∀ n ∈ dom, Kinds.Nm n
  /-- They become public symbols. -/
  pub : ∀ n ∈ dom, Kinds.Pub (img n)
  /-- which are constants. -/
  arity : ∀ n ∈ dom, S.arity (img n) = 0
  /-- of the same sort. -/
  resSort : ∀ n ∈ dom, S.resSort (img n) = S.resSort n
  /-- `inv` inverts `img` on `dom`. -/
  inv_img : ∀ n ∈ dom, inv (img n) = n

namespace Publication

variable (ρ : Publication S) (α)

/-- A published name is not itself in the domain: it has become public, and names are not. -/
theorem img_notMem_dom {n : S.Op} (hn : n ∈ ρ.dom) : ρ.img n ∉ ρ.dom := fun hc =>
  Kinds.nm_not_pub _ (ρ.nm _ hc) (ρ.pub n hn)

open Classical in
/-- The replacement of free constants that a publication performs. -/
noncomputable def toConsts : ∀ f : S.Op, Option (Term S α (S.resSort f)) := fun f =>
  if h : f ∈ ρ.dom then some (constTerm (ρ.arity f h) (ρ.resSort f h)) else none

theorem toConsts_eq_some {f : S.Op} (hf : f ∈ ρ.dom) :
    ρ.toConsts α f = some (constTerm (ρ.arity f hf) (ρ.resSort f hf)) := by
  simp [toConsts, hf]

theorem toConsts_eq_none {f : S.Op} (hf : f ∉ ρ.dom) : ρ.toConsts α f = none := by
  simp [toConsts, hf]

theorem replaced_toConsts {f : S.Op} : Replaced (ρ.toConsts α) f ↔ f ∈ ρ.dom := by
  by_cases hf : f ∈ ρ.dom
  · simp [Replaced, ρ.toConsts_eq_some α hf, hf]
  · simp [Replaced, ρ.toConsts_eq_none α hf, hf]

/-- The symbols in the image of the publication. -/
def IsImg (f : S.Op) : Prop := ρ.inv f ∈ ρ.dom ∧ ρ.img (ρ.inv f) = f

theorem isImg_img {n : S.Op} (hn : n ∈ ρ.dom) : ρ.IsImg (ρ.img n) := by
  constructor
  · rw [ρ.inv_img n hn]
    exact hn
  · rw [ρ.inv_img n hn]

theorem nm_inv {f : S.Op} (hf : ρ.IsImg f) : Kinds.Nm (ρ.inv f) := ρ.nm _ hf.1

theorem resSort_inv {f : S.Op} (hf : ρ.IsImg f) : S.resSort (ρ.inv f) = S.resSort f := by
  have h1 : S.resSort (ρ.img (ρ.inv f)) = S.resSort (ρ.inv f) := ρ.resSort _ hf.1
  rw [hf.2] at h1
  exact h1.symm

open Classical in
/-- The inverse replacement: each published constant goes back to its name. -/
noncomputable def ofConsts : ∀ f : S.Op, Option (Term S α (S.resSort f)) := fun f =>
  if h : ρ.IsImg f then some (nameTerm (ρ.nm_inv h) (ρ.resSort_inv h)) else none

theorem ofConsts_eq_some {f : S.Op} (hf : ρ.IsImg f) :
    ρ.ofConsts α f = some (nameTerm (ρ.nm_inv hf) (ρ.resSort_inv hf)) := by
  simp [ofConsts, hf]

theorem ofConsts_eq_none {f : S.Op} (hf : ¬ ρ.IsImg f) : ρ.ofConsts α f = none := by
  simp [ofConsts, hf]

theorem replaced_ofConsts {f : S.Op} : Replaced (ρ.ofConsts α) f ↔ ρ.IsImg f := by
  by_cases hf : ρ.IsImg f
  · simp [Replaced, ρ.ofConsts_eq_some α hf, hf]
  · simp [Replaced, ρ.ofConsts_eq_none α hf, hf]

end Publication

/-! ## Publishing a term -/

/-- `t ρ`: the term `t` with the published names replaced by their public constants. -/
noncomputable def publish (ρ : Publication S) {τ : S.Srt} (t : Term S α τ) : Term S α τ :=
  replaceConsts (ρ.toConsts α) t

/-- The inverse replacement. -/
noncomputable def unpublish (ρ : Publication S) {τ : S.Srt} (t : Term S α τ) : Term S α τ :=
  replaceConsts (ρ.ofConsts α) t

variable (ρ : Publication S)

@[simp] theorem publish_var {τ : S.Srt} (x : α τ) :
    publish ρ (.var x : Term S α τ) = .var x := rfl

@[simp] theorem unpublish_var {τ : S.Srt} (x : α τ) :
    unpublish ρ (.var x : Term S α τ) = .var x := rfl

theorem publish_app_mem {n : S.Op} (hn : n ∈ ρ.dom) {τ : S.Srt} (hτ : S.resSort n = τ)
    (ts : (i : Fin (S.arity n)) → Term S α (S.argSort n i)) :
    publish ρ (.app n hτ ts) = hτ ▸ (constTerm (ρ.arity n hn) (ρ.resSort n hn) : Term S α _) :=
  replaceConsts_app_some (ρ.toConsts_eq_some α hn) hτ ts

theorem publish_app_notMem {f : S.Op} (hf : f ∉ ρ.dom) {τ : S.Srt} (hτ : S.resSort f = τ)
    (ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) :
    publish ρ (.app f hτ ts) = .app f hτ fun i => publish ρ (ts i) :=
  replaceConsts_app_none (ρ.toConsts_eq_none α hf) hτ ts

theorem unpublish_app_isImg {f : S.Op} (hf : ρ.IsImg f) {τ : S.Srt} (hτ : S.resSort f = τ)
    (ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) :
    unpublish ρ (.app f hτ ts)
      = hτ ▸ (nameTerm (ρ.nm_inv hf) (ρ.resSort_inv hf) : Term S α _) :=
  replaceConsts_app_some (ρ.ofConsts_eq_some α hf) hτ ts

theorem unpublish_app_not_isImg {f : S.Op} (hf : ¬ ρ.IsImg f) {τ : S.Srt}
    (hτ : S.resSort f = τ) (ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) :
    unpublish ρ (.app f hτ ts) = .app f hτ fun i => unpublish ρ (ts i) :=
  replaceConsts_app_none (ρ.ofConsts_eq_none α hf) hτ ts

/-- A term mentioning none of the published constants. This is the thesis' "constantes libres
publiques n'apparaissant pas dans `𝒦₁`". -/
def NoImg (ρ : Publication S) {τ : S.Srt} (t : Term S α τ) : Prop :=
  ∀ n ∈ ρ.dom, ¬ Occurs (ρ.img n) t

/-- **The two replacements undo each other** on a term that does not already mention the
published constants. -/
theorem unpublish_publish {τ : S.Srt} {t : Term S α τ} (ht : NoImg ρ t) :
    unpublish ρ (publish ρ t) = t := by
  induction t with
  | var x => rfl
  | app f hf ts ih =>
    subst hf
    by_cases hmem : f ∈ ρ.dom
    · obtain rfl : ts = fun i => (Fin.cast (Kinds.nm_arity f (ρ.nm f hmem)) i).elim0 :=
        funext fun i => (Fin.cast (Kinds.nm_arity f (ρ.nm f hmem)) i).elim0
      rw [publish_app_mem ρ hmem]
      have h1 : (constTerm (ρ.arity f hmem) (ρ.resSort f hmem) : Term S α (S.resSort f))
          = .app (ρ.img f) (ρ.resSort f hmem) fun i =>
            (Fin.cast (ρ.arity f hmem) i).elim0 := rfl
      rw [h1, unpublish_app_isImg ρ (ρ.isImg_img hmem)]
      simp only [nameTerm, constTerm]
      rw [cast_app]
      exact app_eq_app_of_eq (ρ.inv_img f hmem) (Kinds.nm_arity f (ρ.nm f hmem)) _ _ _ _
    · rw [publish_app_notMem ρ hmem]
      have hnot : ¬ ρ.IsImg f := fun hc => ht _ hc.1 (by
        rw [hc.2]
        exact Occurs.head rfl ts)
      rw [unpublish_app_not_isImg ρ hnot]
      exact congrArg _ (funext fun i => ih i fun n hn hc => ht n hn (Occurs.arg ts i hc))

/-- Publishing commutes with substitution: the published constants are closed terms. -/
theorem publish_subst {τ : S.Srt} (t : Term S α τ) (σ : Subst S α α) :
    publish ρ (t.subst σ) = (publish ρ t).subst fun υ x => publish ρ (σ υ x) := by
  induction t with
  | var x => rfl
  | app f hf ts ih =>
    subst hf
    by_cases hmem : f ∈ ρ.dom
    · rw [Term.subst_app, publish_app_mem ρ hmem, publish_app_mem ρ hmem]
      simp
    · rw [Term.subst_app, publish_app_notMem ρ hmem, publish_app_notMem ρ hmem,
        Term.subst_app]
      exact congrArg _ (funext fun i => ih i)

section Conv

variable {E : Rules S α} [∀ τ : S.Srt, Infinite (α τ)]

/-- The names and the published constants are all free in `E`. -/
structure FreePub (ρ : Publication S) (E : Rules S α) : Prop where
  /-- The published names are free. -/
  dom : ∀ n ∈ ρ.dom, FreeSem E n
  /-- So are the constants they become. -/
  img : ∀ f, ρ.IsImg f → FreeSem E f

/-- **`=_E` survives publishing**, by chapter 2's replacement of free constants. -/
theorem conv_publish (hfree : FreePub ρ E) {τ : S.Srt} {s t : Term S α τ}
    (h : Conv E s t) : Conv E (publish ρ s) (publish ρ t) :=
  conv_replaceConsts (fun f hf => hfree.dom f ((ρ.replaced_toConsts α).mp hf)) h

theorem conv_unpublish (hfree : FreePub ρ E) {τ : S.Srt} {s t : Term S α τ}
    (h : Conv E s t) : Conv E (unpublish ρ s) (unpublish ρ t) :=
  conv_replaceConsts (fun f hf => hfree.img f ((ρ.replaced_ofConsts α).mp hf)) h

/-- **And publishing reflects `=_E`**, the replacement being invertible on terms that do not
already mention the published constants. This is what the rules (test-2) and (div-*) need. -/
theorem conv_publish_iff (hfree : FreePub ρ E) {τ : S.Srt} {s t : Term S α τ}
    (hs : NoImg ρ s) (ht : NoImg ρ t) :
    Conv E (publish ρ s) (publish ρ t) ↔ Conv E s t := by
  refine ⟨fun h => ?_, conv_publish ρ hfree⟩
  have := conv_unpublish ρ hfree h
  rwa [unpublish_publish ρ hs, unpublish_publish ρ ht] at this

end Conv

/-! ## Comparing two publications -/

theorem toConsts_eq_of_agree {ρ ρ' : Publication S} {f : S.Op}
    (hdom : f ∈ ρ.dom ↔ f ∈ ρ'.dom) (himg : f ∈ ρ.dom → ρ.img f = ρ'.img f) :
    ρ.toConsts α f = ρ'.toConsts α f := by
  by_cases hf : f ∈ ρ.dom
  · rw [ρ.toConsts_eq_some α hf, ρ'.toConsts_eq_some α (hdom.mp hf)]
    exact congrArg some (app_eq_app_of_eq (himg hf) (ρ'.arity f (hdom.mp hf)) _ _ _ _)
  · rw [ρ.toConsts_eq_none α hf, ρ'.toConsts_eq_none α fun hc => hf (hdom.mpr hc)]

/-- Two publications agreeing on the symbols of a term publish it the same way. -/
theorem publish_congr {ρ ρ' : Publication S} {τ : S.Srt} {t : Term S α τ}
    (h : ∀ f, Occurs f t → ρ.toConsts α f = ρ'.toConsts α f) :
    publish ρ t = publish ρ' t := replaceConsts_congr h

/-! ## Publishing one more name -/

section Cons

variable [DecidableEq S.Op]

/-- The publication extended by sending one more name `n` to a fresh public constant `c`. This is
the step of `lem:compl_loc` that deals with a `new` executed by the attacker. -/
def Publication.cons (ρ : Publication S) {n c : S.Op} (hn : Kinds.Nm n) (hc : Kinds.Pub c)
    (harity : S.arity c = 0) (hres : S.resSort c = S.resSort n) (hnd : n ∉ ρ.dom)
    (hcd : ∀ m ∈ ρ.dom, ρ.img m ≠ c) : Publication S where
  dom := insert n ρ.dom
  img := fun f => if f = n then c else ρ.img f
  inv := fun f => if f = c then n else ρ.inv f
  nm m hm := by
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · exact hn
    · exact ρ.nm m hm'
  pub m hm := by
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · simpa using hc
    · rw [ite_eq_right fun (hcc : m = n) => hnd (hcc ▸ hm')]
      exact ρ.pub m hm'
  arity m hm := by
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · simpa using harity
    · rw [ite_eq_right fun (hcc : m = n) => hnd (hcc ▸ hm')]
      exact ρ.arity m hm'
  resSort m hm := by
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · simpa using hres
    · rw [ite_eq_right fun (hcc : m = n) => hnd (hcc ▸ hm')]
      exact ρ.resSort m hm'
  inv_img m hm := by
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · simp
    · rw [ite_eq_right fun (hcc : m = n) => hnd (hcc ▸ hm'), ite_eq_right (hcd m hm'),
        ρ.inv_img m hm']

variable (ρ : Publication S) {n c : S.Op} (hn : Kinds.Nm n) (hc : Kinds.Pub c)
  (harity : S.arity c = 0) (hres : S.resSort c = S.resSort n) (hnd : n ∉ ρ.dom)
  (hcd : ∀ m ∈ ρ.dom, ρ.img m ≠ c)

@[simp] theorem Publication.cons_dom :
    (ρ.cons hn hc harity hres hnd hcd).dom = insert n ρ.dom := rfl

theorem Publication.cons_img_of_ne {f : S.Op} (hf : f ≠ n) :
    (ρ.cons hn hc harity hres hnd hcd).img f = ρ.img f := ite_eq_right hf

@[simp] theorem Publication.cons_img_self :
    (ρ.cons hn hc harity hres hnd hcd).img n = c := ite_eq_left rfl

theorem Publication.cons_inv_of_ne {f : S.Op} (hf : f ≠ c) :
    (ρ.cons hn hc harity hres hnd hcd).inv f = ρ.inv f := ite_eq_right hf

/-- Extending the publication does not change how a term avoiding the new name is
published. -/
theorem publish_cons_of_not_occurs {τ : S.Srt} {t : Term S α τ} (ht : ¬ Occurs n t) :
    publish (ρ.cons hn hc harity hres hnd hcd) t = publish ρ t := by
  refine publish_congr fun f hf => (toConsts_eq_of_agree ?_ ?_).symm
  · have hfn : f ≠ n := fun hcc => ht (hcc ▸ hf)
    simp [Publication.cons_dom, hfn]
  · intro hfd
    have hfn : f ≠ n := fun hcc => ht (hcc ▸ hf)
    exact (Publication.cons_img_of_ne ρ hn hc harity hres hnd hcd hfn).symm

/-- And it publishes the new name as the new constant. -/
theorem publish_cons_nameTerm {τ : S.Srt} (hτ : S.resSort n = τ) :
    publish (ρ.cons hn hc harity hres hnd hcd) (nameTerm hn hτ : Term S α τ)
      = constTerm harity (hres.trans hτ) := by
  subst hτ
  rw [nameTerm, constTerm,
    publish_app_mem (ρ.cons hn hc harity hres hnd hcd) (Finset.mem_insert_self _ _) rfl]
  exact app_eq_app_of_eq (by simp) harity _ _ _ _

end Cons

/-! ## Publishing values, processes and configurations -/

/-- Publishing the names of a value. -/
noncomputable def Val.publish (ρ : Publication S) {τ : S.Srt} (u : Val S α ι τ) :
    Val S α ι τ := fun i => Specification.publish ρ (u i)

/-- Publishing the names of a process. -/
noncomputable def Proc.publish (ρ : Publication S) : Proc S α ι → Proc S α ι
  | .nil => .nil
  | .par P Q => .par (P.publish ρ) (Q.publish ρ)
  | .repl P => .repl (P.publish ρ)
  | .input u x P => .input (u.publish ρ) x (P.publish ρ)
  | .output u v P => .output (u.publish ρ) (v.publish ρ) (P.publish ρ)
  | .ite u v P Q => .ite (u.publish ρ) (v.publish ρ) (P.publish ρ) (Q.publish ρ)
  | .new x P => .new x (P.publish ρ)
  | .wait P => .wait (P.publish ρ)

@[simp] theorem Proc.publish_nil : (Proc.nil : Proc S α ι).publish ρ = .nil := rfl

@[simp] theorem Proc.publish_par (P Q : Proc S α ι) :
    (P.par Q).publish ρ = (P.publish ρ).par (Q.publish ρ) := rfl

@[simp] theorem Proc.publish_repl (P : Proc S α ι) :
    P.repl.publish ρ = (P.publish ρ).repl := rfl

@[simp] theorem Proc.publish_input {τ υ : S.Srt} (u : Val S α ι τ) (x : α υ)
    (P : Proc S α ι) : (Proc.input u x P).publish ρ = .input (u.publish ρ) x (P.publish ρ) :=
  rfl

@[simp] theorem Proc.publish_output {τ υ : S.Srt} (u : Val S α ι τ) (v : Val S α ι υ)
    (P : Proc S α ι) :
    (Proc.output u v P).publish ρ = .output (u.publish ρ) (v.publish ρ) (P.publish ρ) := rfl

@[simp] theorem Proc.publish_ite {τ : S.Srt} (u v : Val S α ι τ) (P Q : Proc S α ι) :
    (Proc.ite u v P Q).publish ρ
      = .ite (u.publish ρ) (v.publish ρ) (P.publish ρ) (Q.publish ρ) := rfl

@[simp] theorem Proc.publish_new {τ : S.Srt} (x : α τ) (P : Proc S α ι) :
    (Proc.new x P).publish ρ = .new x (P.publish ρ) := rfl

@[simp] theorem Proc.publish_wait (P : Proc S α ι) :
    P.wait.publish ρ = (P.publish ρ).wait := rfl

section Subst

variable [DecidableEq (Sigma α)]

/-- Publishing commutes with substitution of a value for a variable. -/
theorem Proc.publish_substVar {υ₀ : S.Srt} (x : α υ₀) (t : Val S α ι υ₀)
    (P : Proc S α ι) :
    (P.substVar x t).publish ρ = (P.publish ρ).substVar x (t.publish ρ) := by
  have hval : ∀ (τ : S.Srt) (u : Val S α ι τ),
      (u.substVar x t).publish ρ = (u.publish ρ).substVar x (t.publish ρ) := by
    intro τ u
    funext i
    simp only [Val.substVar, Val.publish, Specification.publish_subst]
    refine congrArg (fun σ => Term.subst σ (Specification.publish ρ (u i)))
      (funext fun υ => funext fun w => ?_)
    by_cases hw : (⟨υ, w⟩ : Sigma α) = ⟨υ₀, x⟩
    · obtain ⟨rfl, hw'⟩ := Sigma.mk.injEq .. ▸ hw
      obtain rfl := eq_of_heq hw'
      simp [Term.substVar_self]
    · rw [Term.substVar_of_ne _ _ _ hw, Term.substVar_of_ne _ _ _ hw,
        Specification.publish_var]
  induction P with
  | input u y P ih =>
    by_cases hy : (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α)
    · simp only [substVar, publish, ite_eq_left hy, hval]
    · simp only [substVar, publish, ite_eq_right hy, hval, ih]
  | new y P ih =>
    by_cases hy : (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α)
    · simp only [substVar, publish, ite_eq_left hy]
    · simp only [substVar, publish, ite_eq_right hy, ih]
  | _ => simp_all [substVar, publish]

end Subst

section Config

variable [DecidableEq S.Op]

/-- Publishing a configuration: its terms lose the published names, and so does its set of
restricted names. This is the thesis' `≼pub_n`. -/
noncomputable def PreConfig.publish (ρ : Publication S) (K : PreConfig S α ι) :
    PreConfig S α ι where
  names := fun i => K.names i \ ρ.dom
  running := K.running.map (Proc.publish ρ)
  waiting := K.waiting.map (Proc.publish ρ)

@[simp] theorem PreConfig.publish_names (K : PreConfig S α ι) (i : ι) :
    (K.publish ρ).names i = K.names i \ ρ.dom := rfl

@[simp] theorem PreConfig.publish_running (K : PreConfig S α ι) :
    (K.publish ρ).running = K.running.map (Proc.publish ρ) := rfl

@[simp] theorem PreConfig.publish_waiting (K : PreConfig S α ι) :
    (K.publish ρ).waiting = K.waiting.map (Proc.publish ρ) := rfl

end Config

/-- **Publishing introduces no name.** The symbols it puts in are public constants, so a name
occurring in a published term already occurred in it. This is what makes the created name of the
rule (new) absent from the published attacker. -/
theorem occurs_of_occurs_publish {m : S.Op} (hm : Kinds.Nm m) {τ : S.Srt} {t : Term S α τ}
    (h : Occurs m (publish ρ t)) : Occurs m t := by
  induction t with
  | var x => cases h
  | app f hf ts ih =>
    subst hf
    by_cases hmem : f ∈ ρ.dom
    · rw [publish_app_mem ρ hmem] at h
      exact absurd (eq_of_occurs_constTerm (ρ.arity f hmem) (ρ.resSort f hmem) h ▸
        ρ.pub f hmem) (Kinds.nm_not_pub m hm)
    · rw [publish_app_notMem ρ hmem] at h
      cases h with
      | head _ _ => exact Occurs.head rfl ts
      | arg _ i hi => exact Occurs.arg ts i (ih i hi)

/-! ## Publishing keeps the processes closed -/

section Closed

variable [DecidableEq (Sigma α)]

theorem varFinset_publish_subset {τ : S.Srt} (t : Term S α τ) :
    (publish ρ t).varFinset ⊆ t.varFinset := by
  induction t with
  | var x => exact subset_rfl
  | app f hf ts ih =>
    subst hf
    by_cases hmem : f ∈ ρ.dom
    · rw [publish_app_mem ρ hmem]
      simp
    · rw [publish_app_notMem ρ hmem, Term.varFinset_app, Term.varFinset_app]
      exact Finset.biUnion_subset_biUnion_of_subset_left _ (fun i _ => Finset.mem_univ i)
        |>.trans (Finset.biUnion_mono fun i _ => ih i)

theorem Proc.ClosedIn.publish {V : Set (Sigma α)} {P : Proc S α ι} (h : P.ClosedIn V) :
    (P.publish ρ).ClosedIn V := by
  induction P generalizing V with
  | nil => trivial
  | par P Q ihP ihQ => exact ⟨ihP h.1, ihQ h.2⟩
  | repl P ih => exact ih h
  | input u y P ih =>
    exact ⟨fun i => subset_trans (Finset.coe_subset.mpr (varFinset_publish_subset ρ (u i))) (h.1 i),
      ih h.2⟩
  | output u v P ih =>
    exact ⟨fun i => subset_trans (Finset.coe_subset.mpr (varFinset_publish_subset ρ (u i))) (h.1 i),
      fun i => subset_trans (Finset.coe_subset.mpr (varFinset_publish_subset ρ (v i))) (h.2.1 i),
      ih h.2.2⟩
  | ite u v P Q ihP ihQ =>
    exact ⟨fun i => subset_trans (Finset.coe_subset.mpr (varFinset_publish_subset ρ (u i))) (h.1 i),
      fun i => subset_trans (Finset.coe_subset.mpr (varFinset_publish_subset ρ (v i))) (h.2.1 i),
      ihP h.2.2.1, ihQ h.2.2.2⟩
  | new y P ih => exact ih h
  | wait P ih => exact ih h

theorem Proc.Closed.publish {P : Proc S α ι} (h : P.Closed) : (P.publish ρ).Closed :=
  Proc.ClosedIn.publish ρ h

theorem PreConfig.AllClosed.publish [DecidableEq S.Op] {K : PreConfig S α ι}
    (h : K.AllClosed) : (K.publish ρ).AllClosed := by
  refine ⟨fun P hP => ?_, fun P hP => ?_⟩
  · obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hP
    exact Proc.Closed.publish ρ (h.1 Q hQ)
  · obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hP
    exact Proc.Closed.publish ρ (h.2 Q hQ)

end Closed

/-! ## Publishing a single name, and composing publications -/

section Single

/-- The publication of a single name. -/
def Publication.single {n c : S.Op} (hn : Kinds.Nm n) (hc : Kinds.Pub c)
    (harity : S.arity c = 0) (hres : S.resSort c = S.resSort n) : Publication S where
  dom := {n}
  img := fun _ => c
  inv := fun _ => n
  nm m hm := by rw [Finset.mem_singleton.mp hm]; exact hn
  pub _ _ := hc
  arity _ _ := harity
  resSort m hm := by rw [Finset.mem_singleton.mp hm]; exact hres
  inv_img m hm := (Finset.mem_singleton.mp hm).symm

/-- The single publication sends the name to its constant. -/
theorem publish_single_nameTerm {n c : S.Op} (hn : Kinds.Nm n) (hc : Kinds.Pub c)
    (harity : S.arity c = 0) (hres : S.resSort c = S.resSort n) {τ : S.Srt}
    (hτ : S.resSort n = τ) :
    publish (Publication.single hn hc harity hres) (nameTerm hn hτ : Term S α τ)
      = constTerm harity (hres.trans hτ) := by
  subst hτ
  rw [nameTerm, constTerm,
    publish_app_mem (Publication.single hn hc harity hres) (Finset.mem_singleton_self _) rfl]
  exact app_eq_app_of_eq rfl harity _ _ _ _

variable [DecidableEq S.Op] (ρ : Publication S) {n c : S.Op} (hn : Kinds.Nm n)
  (hc : Kinds.Pub c) (harity : S.arity c = 0) (hres : S.resSort c = S.resSort n)
  (hnd : n ∉ ρ.dom) (hcd : ∀ m ∈ ρ.dom, ρ.img m ≠ c)

/-- **Publishing one more name is publishing, then publishing that one.** -/
theorem publish_cons_eq {τ : S.Srt} (t : Term S α τ) :
    publish (ρ.cons hn hc harity hres hnd hcd) t
      = publish (Publication.single hn hc harity hres) (publish ρ t) := by
  induction t with
  | var x => rfl
  | app f hf ts ih =>
    subst hf
    by_cases hfn : f = n
    · subst hfn
      rw [publish_app_mem _ (Finset.mem_insert_self _ _),
        publish_app_notMem ρ hnd rfl,
        publish_app_mem (Publication.single hn hc harity hres)
          (Finset.mem_singleton_self _)]
      exact app_eq_app_of_eq (by simp) harity _ _ _ _
    · by_cases hfd : f ∈ ρ.dom
      · rw [publish_app_mem _ (Finset.mem_insert_of_mem hfd), publish_app_mem ρ hfd]
        have hnotd : ρ.img f ∉ (Publication.single hn hc harity hres).dom := by
          simp only [Publication.single, Finset.mem_singleton]
          exact fun hcc => Kinds.nm_not_pub n hn (hcc ▸ ρ.pub f hfd)
        rw [show (constTerm (ρ.arity f hfd) (ρ.resSort f hfd) : Term S α (S.resSort f))
            = Term.app (ρ.img f) (ρ.resSort f hfd)
              (fun i => (Fin.cast (ρ.arity f hfd) i).elim0) from rfl,
          publish_app_notMem _ hnotd]
        refine app_eq_app_of_eq ?_ (ρ.arity f hfd) _ _ _ _
        exact Publication.cons_img_of_ne ρ hn hc harity hres hnd hcd hfn
      · have hnotd : f ∉ (ρ.cons hn hc harity hres hnd hcd).dom := by
          simp only [Publication.cons_dom, Finset.mem_insert]
          exact fun hcc => hcc.elim hfn (fun h => hfd h)
        have hnotd' : f ∉ (Publication.single hn hc harity hres).dom := by
          simp only [Publication.single, Finset.mem_singleton]
          exact hfn
        rw [publish_app_notMem _ hnotd, publish_app_notMem ρ hfd,
          publish_app_notMem _ hnotd']
        exact congrArg _ (funext fun i => ih i)

theorem Val.publish_cons_eq {τ : S.Srt} (u : Val S α ι τ) :
    u.publish (ρ.cons hn hc harity hres hnd hcd)
      = (u.publish ρ).publish (Publication.single hn hc harity hres) :=
  funext fun i => Specification.publish_cons_eq ρ hn hc harity hres hnd hcd (u i)

theorem Proc.publish_cons_eq (P : Proc S α ι) :
    P.publish (ρ.cons hn hc harity hres hnd hcd)
      = (P.publish ρ).publish (Publication.single hn hc harity hres) := by
  induction P with
  | nil => rfl
  | par P Q ihP ihQ => rw [Proc.publish, Proc.publish, Proc.publish, ihP, ihQ]
  | repl P ih => rw [Proc.publish, Proc.publish, Proc.publish, ih]
  | input u y P ih =>
    rw [Proc.publish, Proc.publish, Proc.publish,
      Val.publish_cons_eq ρ hn hc harity hres hnd hcd u, ih]
  | output u v P ih =>
    rw [Proc.publish, Proc.publish, Proc.publish,
      Val.publish_cons_eq ρ hn hc harity hres hnd hcd u,
      Val.publish_cons_eq ρ hn hc harity hres hnd hcd v, ih]
  | ite u v P Q ihP ihQ =>
    rw [Proc.publish, Proc.publish, Proc.publish,
      Val.publish_cons_eq ρ hn hc harity hres hnd hcd u,
      Val.publish_cons_eq ρ hn hc harity hres hnd hcd v, ihP, ihQ]
  | new y P ih => rw [Proc.publish, Proc.publish, Proc.publish, ih]
  | wait P ih => rw [Proc.publish, Proc.publish, Proc.publish, ih]

theorem PreConfig.publish_cons_eq (K : PreConfig S α ι) :
    K.publish (ρ.cons hn hc harity hres hnd hcd)
      = (K.publish ρ).publish (Publication.single hn hc harity hres) := by
  have hnames : ∀ i, K.names i \ insert n ρ.dom
      = (K.names i \ ρ.dom) \ (Publication.single hn hc harity hres).dom := by
    intro i
    ext m
    simp only [Publication.single, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      not_or]
    tauto
  simp only [PreConfig.publish, Publication.cons_dom, hnames, Multiset.map_map,
    Function.comp_def, Proc.publish_cons_eq ρ hn hc harity hres hnd hcd]

end Single

/-! ## Publishing leaves untouched terms alone -/

/-- A term mentioning none of the published names is unchanged. -/
theorem publish_eq_self {τ : S.Srt} {t : Term S α τ} (ht : ∀ f ∈ ρ.dom, ¬ Occurs f t) :
    publish ρ t = t :=
  replaceConsts_eq_self fun f hf => ρ.toConsts_eq_none α fun hc => ht f hc hf

/-- A published name no longer occurs. -/
theorem notOccurs_publish_of_mem_dom {m : S.Op} (hm : m ∈ ρ.dom) {τ : S.Srt}
    (t : Term S α τ) : ¬ Occurs m (publish ρ t) := by
  induction t with
  | var x => intro h; cases h
  | app f hf ts ih =>
    subst hf
    by_cases hmem : f ∈ ρ.dom
    · rw [publish_app_mem ρ hmem]
      intro h
      exact Kinds.nm_not_pub m (ρ.nm m hm)
        (eq_of_occurs_constTerm (ρ.arity f hmem) (ρ.resSort f hmem) h ▸ ρ.pub f hmem)
    · rw [publish_app_notMem ρ hmem]
      intro h
      cases h with
      | head _ _ => exact hmem hm
      | arg _ i hi => exact ih i hi

/-! ## Publishing at the level of processes and configurations -/

/-- A process mentioning none of the published names is unchanged. -/
theorem Proc.publish_eq_self {N : ι → Finset S.Op} (hd : ∀ i, ∀ m ∈ ρ.dom, m ∉ N i) :
    ∀ {P : Proc S α ι}, P.NamesIn N → P.publish ρ = P := by
  have hval : ∀ {τ : S.Srt} {u : Val S α ι τ}, u.NamesIn N → u.publish ρ = u := by
    intro τ u hu
    funext i
    exact Specification.publish_eq_self ρ fun f hf hocc => hd i f hf (hu i f (ρ.nm f hf) hocc)
  intro P
  induction P with
  | nil => exact fun _ => rfl
  | par P Q ihP ihQ => exact fun h => by rw [Proc.publish, ihP h.1, ihQ h.2]
  | repl P ih => exact fun h => by rw [Proc.publish, ih h]
  | input u y P ih => exact fun h => by rw [Proc.publish, hval h.1, ih h.2]
  | output u v P ih =>
    exact fun h => by rw [Proc.publish, hval h.1, hval h.2.1, ih h.2.2]
  | ite u v P Q ihP ihQ =>
    exact fun h => by rw [Proc.publish, hval h.1, hval h.2.1, ihP h.2.2.1, ihQ h.2.2.2]
  | new y P ih => exact fun h => by rw [Proc.publish, ih h]
  | wait P ih => exact fun h => by rw [Proc.publish, ih h]

section Lift

variable [DecidableEq S.Op]

/-- The names of a published term: the published ones are gone, the rest are unchanged. -/
theorem namesIn_publish {N : Finset S.Op} {τ : S.Srt} {t : Term S α τ}
    (ht : Specification.NamesIn N t) : Specification.NamesIn (N \ ρ.dom) (publish ρ t) := by
  intro m hm hocc
  refine Finset.mem_sdiff.mpr ⟨ht m hm (occurs_of_occurs_publish ρ hm hocc), fun hc => ?_⟩
  exact notOccurs_publish_of_mem_dom ρ hc t hocc

theorem Val.namesIn_publish {N : ι → Finset S.Op} {τ : S.Srt} {u : Val S α ι τ}
    (hu : u.NamesIn N) : (u.publish ρ).NamesIn fun i => N i \ ρ.dom :=
  fun i => Specification.namesIn_publish ρ (hu i)

theorem Proc.namesIn_publish {N : ι → Finset S.Op} :
    ∀ {P : Proc S α ι}, P.NamesIn N → (P.publish ρ).NamesIn fun i => N i \ ρ.dom := by
  intro P
  induction P with
  | nil => exact fun _ => trivial
  | par P Q ihP ihQ => exact fun h => ⟨ihP h.1, ihQ h.2⟩
  | repl P ih => exact fun h => ih h
  | input u y P ih => exact fun h => ⟨Val.namesIn_publish ρ h.1, ih h.2⟩
  | output u v P ih =>
    exact fun h => ⟨Val.namesIn_publish ρ h.1, Val.namesIn_publish ρ h.2.1, ih h.2.2⟩
  | ite u v P Q ihP ihQ =>
    exact fun h => ⟨Val.namesIn_publish ρ h.1, Val.namesIn_publish ρ h.2.1,
      ihP h.2.2.1, ihQ h.2.2.2⟩
  | new y P ih => exact fun h => ih h
  | wait P ih => exact fun h => ih h

theorem PreConfig.allNamesIn_publish {K : PreConfig S α ι} (h : K.AllNamesIn) :
    (K.publish ρ).AllNamesIn := by
  refine ⟨fun P hP => ?_, fun P hP => ?_⟩
  · obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hP
    exact Proc.namesIn_publish ρ (h.1 Q hQ)
  · obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hP
    exact Proc.namesIn_publish ρ (h.2 Q hQ)

/-- Publishing distributes over composition. -/
theorem PreConfig.publish_comp (K L : PreConfig S α ι) :
    (K.comp L).publish ρ = (K.publish ρ).comp (L.publish ρ) := by
  simp [PreConfig.publish, PreConfig.comp, Finset.union_sdiff_distrib]

end Lift

/-! ## Terms that do not mention the published constants -/

/-- A value none of whose components mentions a published constant. -/
def Val.NoImg (ρ : Publication S) {τ : S.Srt} (u : Val S α ι τ) : Prop :=
  ∀ i, Specification.NoImg ρ (u i)

/-- A process none of whose values mentions a published constant. -/
def Proc.NoImg (ρ : Publication S) : Proc S α ι → Prop
  | .nil => True
  | .par P Q => P.NoImg ρ ∧ Q.NoImg ρ
  | .repl P => P.NoImg ρ
  | .input u _ P => u.NoImg ρ ∧ P.NoImg ρ
  | .output u v P => u.NoImg ρ ∧ v.NoImg ρ ∧ P.NoImg ρ
  | .ite u v P Q => u.NoImg ρ ∧ v.NoImg ρ ∧ P.NoImg ρ ∧ Q.NoImg ρ
  | .new _ P => P.NoImg ρ
  | .wait P => P.NoImg ρ

/-- A configuration none of whose processes mentions a published constant. -/
def PreConfig.NoImg (ρ : Publication S) (K : PreConfig S α ι) : Prop :=
  (∀ P ∈ K.running, P.NoImg ρ) ∧ ∀ P ∈ K.waiting, P.NoImg ρ

/-- A name of the publication's domain does not mention its own image. -/
theorem noImg_nameTerm {n : S.Op} (hn : Kinds.Nm n) {τ : S.Srt} (hτ : S.resSort n = τ) :
    NoImg ρ (nameTerm hn hτ : Term S α τ) := fun m hm hc =>
  Kinds.nm_not_pub n hn (occurs_nameTerm hn hτ hc ▸ ρ.pub m hm)

/-- Publishing a name outside the domain does nothing. -/
theorem publish_nameTerm_of_notMem {n : S.Op} (hn : Kinds.Nm n) {τ : S.Srt}
    (hτ : S.resSort n = τ) (hdom : n ∉ ρ.dom) :
    publish ρ (nameTerm hn hτ : Term S α τ) = nameTerm hn hτ := by
  subst hτ
  rw [nameTerm, constTerm, publish_app_notMem ρ hdom rfl]
  exact congrArg _ (funext fun i => (Fin.cast (Kinds.nm_arity n hn) i).elim0)

/-- Substituting terms that mention no published constant keeps it that way. -/
theorem NoImg.subst {τ : S.Srt} {t : Term S α τ} (ht : NoImg ρ t) {σ : Subst S α α}
    (hσ : ∀ (υ : S.Srt) (x : α υ), NoImg ρ (σ υ x)) : NoImg ρ (t.subst σ) := by
  intro m hm hc
  rcases occurs_subst hc with h | ⟨υ, x, h⟩
  · exact ht m hm h
  · exact hσ υ x m hm h

section NoImgSubst

variable [DecidableEq (Sigma α)]

theorem Val.NoImg.substVar {τ υ₀ : S.Srt} {u : Val S α ι τ} (hu : u.NoImg ρ) {x : α υ₀}
    {t : Val S α ι υ₀} (ht : t.NoImg ρ) : (u.substVar x t).NoImg ρ := by
  intro i
  refine Specification.NoImg.subst ρ (hu i) fun υ w => ?_
  by_cases hw : (⟨υ, w⟩ : Sigma α) = ⟨υ₀, x⟩
  · obtain ⟨rfl, hw'⟩ := Sigma.mk.injEq .. ▸ hw
    obtain rfl := eq_of_heq hw'
    rw [Term.substVar_self]
    exact ht i
  · rw [Term.substVar_of_ne _ _ _ hw]
    intro m _ hc
    cases hc

theorem Proc.NoImg.substVar {υ₀ : S.Srt} {x : α υ₀} {t : Val S α ι υ₀} (ht : t.NoImg ρ)
    {P : Proc S α ι} (hP : P.NoImg ρ) : (P.substVar x t).NoImg ρ := by
  induction P with
  | nil => trivial
  | par P Q ihP ihQ => exact ⟨ihP hP.1, ihQ hP.2⟩
  | repl P ih => exact ih hP
  | output u v P ih =>
    exact ⟨Val.NoImg.substVar ρ hP.1 ht, Val.NoImg.substVar ρ hP.2.1 ht, ih hP.2.2⟩
  | ite u v P Q ihP ihQ =>
    exact ⟨Val.NoImg.substVar ρ hP.1 ht, Val.NoImg.substVar ρ hP.2.1 ht, ihP hP.2.2.1, ihQ hP.2.2.2⟩
  | wait P ih => exact ih hP
  | input u y P ih =>
    rw [Proc.substVar]
    refine ⟨Val.NoImg.substVar ρ hP.1 ht, ?_⟩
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

end NoImgSubst

section NoImgStep

variable {E : Rules S α} [DecidableEq S.Op] [DecidableEq (Sigma α)]

/-- **No rule introduces a published constant**: the only symbol the semantics creates is a
name, so the invariant of §3.3.2 survives the run. -/
theorem Transition.noImg {K K' : PreConfig S α ι} (h : Transition E K K')
    (hK : K.NoImg ρ) : K'.NoImg ρ := by
  obtain ⟨hrun, hwait⟩ := hK
  induction h with
  | @nil N Pe Pa => exact ⟨fun P hP => hrun P (Multiset.mem_cons_of_mem hP), hwait⟩
  | @par N Pe Pa P Q =>
    refine ⟨fun R hR => ?_, hwait⟩
    have h0 := hrun _ (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact h0.1
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact h0.2
      · exact hrun R (Multiset.mem_cons_of_mem hR)
  | @repl N Pe Pa P =>
    refine ⟨fun R hR => ?_, hwait⟩
    have h0 := hrun _ (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact h0
    · exact hrun R hR
  | @comm N Pe Pa τ υ u v x t P Q hconv =>
    refine ⟨fun R hR => ?_, hwait⟩
    have hin := hrun _ (Multiset.mem_cons_self _ _)
    have hout := hrun _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact Proc.NoImg.substVar ρ hout.2.1 hin.2
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact hout.2.2
      · exact hrun R (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hR))
  | @test_true N Pe Pa τ u v P Q hconv =>
    refine ⟨fun R hR => ?_, hwait⟩
    have h0 := hrun _ (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact h0.2.2.1
    · exact hrun R (Multiset.mem_cons_of_mem hR)
  | @test_false N Pe Pa τ u v P Q hconv =>
    refine ⟨fun R hR => ?_, hwait⟩
    have h0 := hrun _ (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact h0.2.2.2
    · exact hrun R (Multiset.mem_cons_of_mem hR)
  | @new N Pe Pa τ x P n hn hτ hfresh =>
    refine ⟨fun R hR => ?_, hwait⟩
    have h0 := hrun _ (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact Proc.NoImg.substVar ρ (fun _ => noImg_nameTerm ρ hn hτ) h0
    · exact hrun R (Multiset.mem_cons_of_mem hR)
  | @wait N Pe Pa P =>
    refine ⟨fun R hR => hrun R (Multiset.mem_cons_of_mem hR), fun R hR => ?_⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact hrun (Proc.wait R) (Multiset.mem_cons_self _ _)
    · exact hwait R hR
  | @next N Pe Pa hPa => exact ⟨hwait, by simp⟩

end NoImgStep

/-! ## Publishing transfers the semantics -/

section Transfer

variable {E : Rules S α} [∀ τ : S.Srt, Infinite (α τ)]

theorem Val.Eqv.publish (hfree : FreePub ρ E) {τ : S.Srt} {u v : Val S α ι τ}
    (h : Val.Eqv E u v) : Val.Eqv E (u.publish ρ) (v.publish ρ) :=
  fun i => conv_publish ρ hfree (h i)

theorem Val.Neqv.publish (hfree : FreePub ρ E) {τ : S.Srt} {u v : Val S α ι τ}
    (hu : u.NoImg ρ) (hv : v.NoImg ρ) (h : Val.Neqv E u v) :
    Val.Neqv E (u.publish ρ) (v.publish ρ) :=
  fun i hc => h i ((conv_publish_iff ρ hfree (hu i) (hv i)).mp hc)

theorem Val.Div.publish (hfree : FreePub ρ E) {τ : S.Srt} {u v : Val S α ι τ}
    (hu : u.NoImg ρ) (hv : v.NoImg ρ) (h : Val.Div E u v) :
    Val.Div E (u.publish ρ) (v.publish ρ) :=
  ⟨fun hc => h.1 fun i => (conv_publish_iff ρ hfree (hu i) (hv i)).mp (hc i),
    fun hc => h.2 fun i hi => hc i (conv_publish ρ hfree hi)⟩

variable [DecidableEq S.Op]

/-- **Divergence survives publishing.** -/
theorem Diverges.publish (hfree : FreePub ρ E) {K : PreConfig S α ι} (hK : K.NoImg ρ)
    (h : Diverges E K) : Diverges E (K.publish ρ) := by
  cases h with
  | @comm N Pe Pa τ υ u v x t P Q hdiv =>
    have hu := (hK.1 _ (Multiset.mem_cons_self _ _)).1
    have hv := (hK.1 _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))).1
    simpa [PreConfig.publish] using Diverges.comm (hdiv.publish ρ hfree hu hv)
  | @test N Pe Pa τ u v P Q hdiv =>
    have h0 := hK.1 _ (Multiset.mem_cons_self _ _)
    simpa [PreConfig.publish] using Diverges.test (hdiv.publish ρ hfree h0.1 h0.2.1)

variable [DecidableEq (Sigma α)] [Nonempty ι]

/-- **A transition survives publishing.** The created name of the rule (new) is fresh for the
restricted names, hence outside the domain of the publication, so it is published as itself. -/
theorem Transition.publish (hfree : FreePub ρ E) {K K' : PreConfig S α ι} (hK : K.NoImg ρ)
    (hdom : ∀ i, ρ.dom ⊆ K.names i) (h : Transition E K K') :
    Transition E (K.publish ρ) (K'.publish ρ) := by
  induction h with
  | nil => simpa [PreConfig.publish] using Transition.nil
  | par => simpa [PreConfig.publish] using Transition.par
  | repl => simpa [PreConfig.publish] using Transition.repl
  | @comm N Pe Pa τ υ u v x t P Q hconv =>
    simpa [PreConfig.publish, Proc.publish_substVar] using
      Transition.comm (hconv.publish ρ hfree)
  | @test_true N Pe Pa τ u v P Q hconv =>
    simpa [PreConfig.publish] using Transition.test_true (hconv.publish ρ hfree)
  | @test_false N Pe Pa τ u v P Q hconv =>
    have h0 := hK.1 _ (Multiset.mem_cons_self _ _)
    simpa [PreConfig.publish] using
      Transition.test_false (hconv.publish ρ hfree h0.1 h0.2.1)
  | @new N Pe Pa τ x P n hn hτ hfresh =>
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hnd : n ∉ ρ.dom := fun hc => hfresh i₀ (hdom i₀ hc)
    have hstep := Transition.new (E := E) (N := fun i => N i \ ρ.dom)
      (Pe := Pe.map (Proc.publish ρ)) (Pa := Pa.map (Proc.publish ρ)) (x := x)
      (P := P.publish ρ) hn hτ (fun i hc => hfresh i (Finset.mem_sdiff.mp hc).1)
    have himg : Val.publish ρ (fun _ : ι => nameTerm hn hτ : Val S α ι τ)
        = fun _ => nameTerm hn hτ :=
      funext fun _ => publish_nameTerm_of_notMem (α := α) ρ hn hτ hnd
    have hins : ∀ i : ι, insert n (N i) \ ρ.dom = insert n (N i \ ρ.dom) := fun i => by
      ext m
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hm, hnm⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hm, hnm⟩
      · rintro (rfl | ⟨hm, hnm⟩)
        · exact ⟨Or.inl rfl, hnd⟩
        · exact ⟨Or.inr hm, hnm⟩
    simpa [PreConfig.publish, Proc.publish_substVar, himg, hins] using hstep
  | wait => simpa [PreConfig.publish] using Transition.wait
  | next h => exact Transition.next (by simpa [PreConfig.publish] using h)

end Transfer

/-! ## The empty publication -/

/-- The publication that publishes nothing. -/
def Publication.nil : Publication S where
  dom := ∅
  img := id
  inv := id
  nm m hm := absurd hm (by simp)
  pub m hm := absurd hm (by simp)
  arity m hm := absurd hm (by simp)
  resSort m hm := absurd hm (by simp)
  inv_img m hm := absurd hm (by simp)

@[simp] theorem publish_nil_eq {τ : S.Srt} (t : Term S α τ) :
    publish (Publication.nil : Publication S) t = t :=
  publish_eq_self _ fun f hf => absurd hf (by simp [Publication.nil])

@[simp] theorem Proc.publish_nil_eq (P : Proc S α ι) :
    P.publish (Publication.nil : Publication S) = P := by
  induction P with
  | nil => rfl
  | par P Q ihP ihQ => rw [Proc.publish, ihP, ihQ]
  | repl P ih => rw [Proc.publish, ih]
  | input u y P ih =>
    rw [Proc.publish, ih, show Val.publish (Publication.nil : Publication S) u = u from
      funext fun i => Specification.publish_nil_eq (u i)]
  | output u v P ih =>
    rw [Proc.publish, ih, show Val.publish (Publication.nil : Publication S) u = u from
      funext fun i => Specification.publish_nil_eq (u i),
      show Val.publish (Publication.nil : Publication S) v = v from
      funext fun i => Specification.publish_nil_eq (v i)]
  | ite u v P Q ihP ihQ =>
    rw [Proc.publish, ihP, ihQ, show Val.publish (Publication.nil : Publication S) u = u from
      funext fun i => Specification.publish_nil_eq (u i),
      show Val.publish (Publication.nil : Publication S) v = v from
      funext fun i => Specification.publish_nil_eq (v i)]
  | new y P ih => rw [Proc.publish, ih]
  | wait P ih => rw [Proc.publish, ih]

@[simp] theorem PreConfig.publish_nil_eq [DecidableEq S.Op] (K : PreConfig S α ι) :
    K.publish (Publication.nil : Publication S) = K := by
  cases K with
  | mk N R W =>
    simp only [PreConfig.publish, PreConfig.mk.injEq]
    refine ⟨funext fun i => by simp [Publication.nil], ?_, ?_⟩
    · exact (Multiset.map_congr rfl fun P _ => Proc.publish_nil_eq P).trans (Multiset.map_id' R)
    · exact (Multiset.map_congr rfl fun P _ => Proc.publish_nil_eq P).trans (Multiset.map_id' W)

theorem Proc.noImg_nil : ∀ P : Proc S α ι, Proc.NoImg (Publication.nil : Publication S) P := by
  have hval : ∀ (τ : S.Srt) (u : Val S α ι τ),
      Val.NoImg (Publication.nil : Publication S) u := fun τ u i m hm =>
    absurd hm (by simp [Publication.nil])
  intro P
  induction P with
  | nil => trivial
  | par P Q ihP ihQ => exact ⟨ihP, ihQ⟩
  | repl P ih => exact ih
  | input u y P ih => exact ⟨hval _ u, ih⟩
  | output u v P ih => exact ⟨hval _ u, hval _ v, ih⟩
  | ite u v P Q ihP ihQ => exact ⟨hval _ u, hval _ v, ihP, ihQ⟩
  | new y P ih => exact ih
  | wait P ih => exact ih

theorem noImg_nil {K : PreConfig S α ι} :
    K.NoImg (Publication.nil : Publication S) :=
  ⟨fun P _ => Proc.noImg_nil P, fun P _ => Proc.noImg_nil P⟩

theorem freePub_nil {E : Rules S α} : FreePub (Publication.nil : Publication S) E where
  dom m hm := absurd hm (by simp [Publication.nil])
  img f hf := absurd hf.1 (by simp [Publication.nil])

end Kinds

end Specification
