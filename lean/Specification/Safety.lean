import Preliminaires.Degenerate
import Specification.Equivalences

/-!
# Safety properties as diff-equivalence (§3.2, `lem:codage_surete`)

The safety properties of §3.2 — simple secrecy, authentication, and the rest — all say that no
public context makes the protocol emit a signal on a private constant `bad`. `lem:codage_surete`
turns that into a statement about *divergence*: replacing `bad` by `diff[c₀,c₁]`, for two public
constants that `E` keeps apart, yields a double configuration which a public context can make
diverge exactly when some public context makes the original emit on `bad`.

The data of the lemma is bundled as `Split`: the private free constant `bad`, the two public
constants, and the hypothesis `¬ c₀ =_E c₁`. That hypothesis also does the work of the
non-degeneracy assumption of §3.2: a degenerate sort would identify `c₀` and `c₁`
(`Split.not_degenerate`), so chapter 2's `cor:symb_libre2` applies and no `bad`-free channel can
match the signal (`Split.not_conv_badTerm`). That is what keeps the signal from being consumed
inside the configuration, and what makes the divergence detectable.

Condition (*) of the lemma — `bad` occurs only as the *channel* of the signal, whose payload is
`bad`-free — is `SignalOnly`.
Only two consequences of it are used: tests and input channels are `bad`-free, so the side
conditions of the semantics survive the replacement in both directions; and an output channel
containing `bad` *is* the constant `bad`, so its replacement is the pair `diff[c₀,c₁]`.
-/

namespace Specification

open Preliminaires

variable {S : Signature} {α : S.Srt → Type}

section Safety

variable [Kinds S] {E : Rules S α}

/-- The data of `lem:codage_surete`: the private free signal constant `bad`, and two public
constants of the same sort that `E` does not identify. -/
structure Split (E : Rules S α) where
  /-- The signal constant. -/
  bad : S.Op
  /-- The first public constant. -/
  c₀ : S.Op
  /-- The second public constant. -/
  c₁ : S.Op
  /-- `bad` is a constant. -/
  bad_arity : S.arity bad = 0
  /-- `c₀` is a constant. -/
  c₀_arity : S.arity c₀ = 0
  /-- `c₁` is a constant. -/
  c₁_arity : S.arity c₁ = 0
  /-- `c₀` has the sort of `bad`. -/
  c₀_sort : S.resSort c₀ = S.resSort bad
  /-- `c₁` has the sort of `bad`. -/
  c₁_sort : S.resSort c₁ = S.resSort bad
  /-- `bad` is free in `E`. -/
  bad_free : FreeSem E bad
  /-- `bad` is private: no public term contains it. -/
  bad_not_pub : ¬ Kinds.Pub bad
  /-- `bad` is not a name: no restricted name is `bad`. -/
  bad_not_nm : ¬ Kinds.Nm bad
  /-- `c₀` is public. -/
  c₀_pub : Kinds.Pub c₀
  /-- `c₁` is public. -/
  c₁_pub : Kinds.Pub c₁
  /-- `E` keeps the two public constants apart. -/
  distinct : ¬ Conv E (constTerm c₀_arity c₀_sort : Term S α (S.resSort bad))
    (constTerm c₁_arity c₁_sort)

namespace Split

variable (D : Split E)

/-- The signal constant as a term. -/
def badTerm : Term S α (S.resSort D.bad) := constTerm D.bad_arity rfl

/-- The two public constants, as terms of the sort of `bad`. -/
def cTerm (b : Bool) : Term S α (S.resSort D.bad) :=
  if b then constTerm D.c₀_arity D.c₀_sort else constTerm D.c₁_arity D.c₁_sort

/-- The two constants are not `E`-equal, whichever way round. -/
theorem not_conv_cTerm : ¬ Conv E (D.cTerm true : Term S α (S.resSort D.bad)) (D.cTerm false) :=
  by simpa [cTerm] using D.distinct

/-- The sort of `bad` is not degenerate: a degenerate sort would identify `c₀` and `c₁`. -/
theorem not_degenerate : ¬ Degenerate E (S.resSort D.bad) := fun hdeg =>
  D.not_conv_cTerm (α := α) (hdeg _ _)

/-- The two public constants are public terms. -/
theorem pubTerm_cTerm (b : Bool) : PubTerm (D.cTerm b : Term S α (S.resSort D.bad)) := by
  intro f hf
  cases b
  · rw [show D.cTerm false = constTerm D.c₁_arity D.c₁_sort from by simp [cTerm]] at hf
    rw [eq_of_occurs_constTerm D.c₁_arity D.c₁_sort hf]
    exact D.c₁_pub
  · rw [show D.cTerm true = constTerm D.c₀_arity D.c₀_sort from by simp [cTerm]] at hf
    rw [eq_of_occurs_constTerm D.c₀_arity D.c₀_sort hf]
    exact D.c₀_pub

/-- A term in which `bad` does not occur. -/
def BadFree {τ : S.Srt} (t : Term S α τ) : Prop := ¬ Occurs D.bad t

section Infinite

variable [∀ τ : S.Srt, Infinite (α τ)]

/-- **No `bad`-free term is `E`-equal to the signal**, by `cor:symb_libre2`: `bad` is free and its
sort is not degenerate. This is why the signal cannot be consumed inside the configuration. -/
theorem not_conv_badTerm {t : Term S α (S.resSort D.bad)} (ht : D.BadFree t) :
    ¬ Conv E t D.badTerm := fun hc =>
  not_conv_app_of_not_occurs D.bad_free D.not_degenerate ht (Relation.EqvGen.symm _ _ hc)

end Infinite

/-! ## Condition (*): `bad` occurs only in the signal -/

/-- The term is the constant `bad`. -/
def IsBadConst {τ : S.Srt} (t : Term S α τ) : Prop :=
  ∃ hτ : S.resSort D.bad = τ, t = constTerm D.bad_arity hτ

/-- Condition (*) of `lem:codage_surete`: `bad` occurs in the process only as the channel of the
signal `bad⟨bad⟩`. Tests and input channels avoid it, and an output either avoids it altogether or
is an emission on `bad` — whose message is then unconstrained, the signal never being consumed
(`not_conv_badTerm`). -/
def SignalOnly : Proc S α Unit → Prop
  | .nil => True
  | .par P Q => SignalOnly P ∧ SignalOnly Q
  | .repl P => SignalOnly P
  | .input u _ P => D.BadFree (u ()) ∧ SignalOnly P
  | .output u v P =>
      (D.BadFree (u ()) ∨ D.IsBadConst (u ())) ∧ D.BadFree (v ()) ∧ SignalOnly P
  | .ite u v P Q =>
      D.BadFree (u ()) ∧ D.BadFree (v ()) ∧ SignalOnly P ∧ SignalOnly Q
  | .new _ P => SignalOnly P
  | .wait P => SignalOnly P

/-- (*) for a configuration: for all of its processes. -/
structure SignalOnlyConfig (K : PreConfig S α Unit) : Prop where
  /-- The running processes satisfy (*). -/
  running : ∀ P ∈ K.running, D.SignalOnly P
  /-- The waiting processes satisfy (*). -/
  waiting : ∀ P ∈ K.waiting, D.SignalOnly P

/-- Substituting a `bad`-free value keeps a term `bad`-free. -/
theorem badFree_subst {τ : S.Srt} {t : Term S α τ} (ht : D.BadFree t) {σ : Subst S α α}
    (hσ : ∀ (υ : S.Srt) (x : α υ), D.BadFree (σ υ x)) : D.BadFree (t.subst σ) := by
  intro hc
  rcases occurs_subst hc with h | ⟨υ, x, h⟩
  · exact ht h
  · exact hσ υ x h

/-- A public process avoids `bad`, which is private. -/
theorem signalOnly_of_public {P : Proc S α Unit} (hP : P.Public) : D.SignalOnly P := by
  have hval : ∀ {τ : S.Srt} (u : Val S α Unit τ), u.Pub → D.BadFree (u ()) :=
    fun u hu hc => D.bad_not_pub (hu () D.bad hc)
  induction P with
  | nil => trivial
  | par P Q ihP ihQ => exact ⟨ihP hP.1, ihQ hP.2⟩
  | repl P ih => exact ih hP
  | input u x P ih => exact ⟨hval u hP.1, ih hP.2⟩
  | output u v P ih => exact ⟨Or.inl (hval u hP.1), hval v hP.2.1, ih hP.2.2⟩
  | ite u v P Q ihP ihQ =>
    exact ⟨hval u hP.1, hval v hP.2.1, ihP hP.2.2.1, ihQ hP.2.2.2⟩
  | new x P ih => exact ih hP
  | wait P ih => exact ih hP

/-- (*) is inherited by a composition with a public configuration. -/
theorem signalOnlyConfig_comp [DecidableEq S.Op] {L K : PreConfig S α Unit}
    (hL : L.Public)
    (hK : D.SignalOnlyConfig K) : D.SignalOnlyConfig (L.comp K) where
  running P hP := by
    rcases Multiset.mem_add.mp hP with h | h
    · exact D.signalOnly_of_public (hL.running P h)
    · exact hK.running P h
  waiting P hP := by
    rcases Multiset.mem_add.mp hP with h | h
    · exact D.signalOnly_of_public (hL.waiting P h)
    · exact hK.waiting P h

theorem signalOnly_cons {P : Proc S α Unit} {Ps : Multiset (Proc S α Unit)}
    (h : ∀ R ∈ P ::ₘ Ps, D.SignalOnly R) :
    D.SignalOnly P ∧ ∀ R ∈ Ps, D.SignalOnly R :=
  ⟨h P (Multiset.mem_cons_self P Ps), fun R hR => h R (Multiset.mem_cons_of_mem hR)⟩

/-- Under (*), an output whose channel some input matches is `bad`-free: the signal is never
consumed, by `not_conv_badTerm`. -/
theorem out_badFree_of_conv [∀ τ : S.Srt, Infinite (α τ)] {τ υ : S.Srt}
    {u v : Val S α Unit τ} {t : Val S α Unit υ}
    (hu : D.BadFree (u ()))
    (hout : (D.BadFree (v ()) ∨ D.IsBadConst (v ())) ∧ D.BadFree (t ()))
    (hconv : Conv E (u ()) (v ())) : D.BadFree (v ()) ∧ D.BadFree (t ()) := by
  rcases hout.1 with h | ⟨hτ, hveq⟩
  · exact ⟨h, hout.2⟩
  · subst hτ
    rw [hveq] at hconv
    exact absurd hconv (D.not_conv_badTerm hu)

/-- A name is `bad`-free: `bad` is not a name. -/
theorem badFree_nameTerm {n : S.Op} (hn : Kinds.Nm n) {τ : S.Srt} (hτ : S.resSort n = τ) :
    D.BadFree (nameTerm hn hτ : Term S α τ) := fun hc =>
  D.bad_not_nm (by rw [eq_of_occurs_constTerm (Kinds.nm_arity n hn) hτ hc]; exact hn)

section StarSubst

variable [DecidableEq (Sigma α)]

/-- (*) survives the substitution of a `bad`-free value. -/
theorem signalOnly_substVar {P : Proc S α Unit} (hP : D.SignalOnly P) {υ₀ : S.Srt}
    (x : α υ₀) {t : Val S α Unit υ₀} (ht : D.BadFree (t ())) :
    D.SignalOnly (P.substVar x t) := by
  have hσ : ∀ (υ : S.Srt) (w : α υ), D.BadFree (Term.substVar x (t ()) υ w) := by
    intro υ w
    by_cases hw : (⟨υ, w⟩ : Sigma α) = ⟨υ₀, x⟩
    · obtain ⟨rfl, hw'⟩ := Sigma.mk.injEq .. ▸ hw
      obtain rfl := eq_of_heq hw'
      rw [Term.substVar_self]
      exact ht
    · rw [Term.substVar_of_ne _ _ _ hw]
      intro hc
      cases hc
  have hval : ∀ {τ : S.Srt} (u : Val S α Unit τ), D.BadFree (u ()) →
      D.BadFree ((u.substVar x t) ()) := fun u hu => D.badFree_subst hu hσ
  induction P with
  | nil => exact hP
  | par P Q ihP ihQ => exact ⟨ihP hP.1, ihQ hP.2⟩
  | repl P ih => exact ih hP
  | input u y P ih =>
    refine ⟨hval u hP.1, ?_⟩
    by_cases hy : (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α)
    · simp only [ite_eq_left hy]
      exact hP.2
    · simp only [ite_eq_right hy]
      exact ih hP.2
  | output u v P ih =>
    refine ⟨?_, hval v hP.2.1, ih hP.2.2⟩
    rcases hP.1 with hu | ⟨hτ, heq⟩
    · exact Or.inl (hval u hu)
    · exact Or.inr ⟨hτ, by simp [Val.substVar, heq]⟩
  | ite u v P Q ihP ihQ =>
    exact ⟨hval u hP.1, hval v hP.2.1, ihP hP.2.2.1, ihQ hP.2.2.2⟩
  | new y P ih =>
    by_cases hy : (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α)
    · simp only [Proc.substVar, ite_eq_left hy]
      exact hP
    · simp only [Proc.substVar, ite_eq_right hy]
      exact ih hP
  | wait P ih => exact ih hP

end StarSubst

/-! ## Replacing the signal by a pair of public constants -/

section Ops

variable [DecidableEq S.Op]

/-- The replacement of `bad` by `c₀` on the component `true`, by `c₁` on the component
`false`; every other symbol is left alone. -/
noncomputable def consts (b : Bool) : ∀ f : S.Op, Option (Term S α (S.resSort f)) := fun f =>
  if h : D.bad = f then some (congrArg (fun g => Term S α (S.resSort g)) h ▸ D.cTerm b)
  else none

@[simp] theorem consts_bad (b : Bool) : D.consts (α := α) b D.bad = some (D.cTerm b) := by
  simp [consts]

theorem consts_eq_none (b : Bool) {f : S.Op} (hf : D.bad ≠ f) :
    D.consts (α := α) b f = none := by
  simp [consts, hf]

/-- The replaced constants are closed, so the replacement commutes with substitution. -/
theorem consts_closed (b : Bool) : ∀ (f : S.Op) (u : Term S α (S.resSort f)),
    D.consts b f = some u → ∀ σ : Subst S α α, u.subst σ = u := by
  intro f u hu σ
  by_cases hf : D.bad = f
  · subst hf
    rw [D.consts_bad] at hu
    obtain rfl := Option.some.inj hu
    cases b <;> simp [cTerm]
  · rw [D.consts_eq_none b hf] at hu
    exact absurd hu (by simp)

/-- `t{bad ↦ diff[c₀,c₁]}` on a term of the simple calculus. -/
noncomputable def term {τ : S.Srt} (t : Term S α τ) : Val S α Bool τ :=
  fun b => replaceConsts (D.consts b) t

/-- `u{bad ↦ diff[c₀,c₁]}` on a value. -/
noncomputable def val {τ : S.Srt} (u : Val S α Unit τ) : Val S α Bool τ := D.term (u ())

/-- `P{bad ↦ diff[c₀,c₁]}` on a process. -/
noncomputable def proc (P : Proc S α Unit) : Proc S α Bool := P.vmap fun _ => D.val

theorem proc_eq_vmap (P : Proc S α Unit) : D.proc P = P.vmap fun _ => D.val := rfl

@[simp] theorem proc_nil : D.proc (.nil : Proc S α Unit) = .nil := rfl

@[simp] theorem proc_par (P Q : Proc S α Unit) :
    D.proc (.par P Q) = .par (D.proc P) (D.proc Q) := rfl

@[simp] theorem proc_repl (P : Proc S α Unit) : D.proc (.repl P) = .repl (D.proc P) := rfl

@[simp] theorem proc_input {τ υ : S.Srt} (u : Val S α Unit τ) (x : α υ)
    (P : Proc S α Unit) : D.proc (.input u x P) = .input (D.val u) x (D.proc P) := rfl

@[simp] theorem proc_output {τ υ : S.Srt} (u : Val S α Unit τ) (v : Val S α Unit υ)
    (P : Proc S α Unit) :
    D.proc (.output u v P) = .output (D.val u) (D.val v) (D.proc P) := rfl

@[simp] theorem proc_ite {τ : S.Srt} (u v : Val S α Unit τ) (P Q : Proc S α Unit) :
    D.proc (.ite u v P Q) = .ite (D.val u) (D.val v) (D.proc P) (D.proc Q) := rfl

@[simp] theorem proc_new {τ : S.Srt} (x : α τ) (P : Proc S α Unit) :
    D.proc (.new x P) = .new x (D.proc P) := rfl

@[simp] theorem proc_wait (P : Proc S α Unit) : D.proc (.wait P) = .wait (D.proc P) := rfl

/-- `𝒦{bad ↦ diff[c₀,c₁]}` on a configuration (§3.2). -/
noncomputable def config (K : PreConfig S α Unit) : PreConfig S α Bool where
  names := fun _ => K.names ()
  running := K.running.map D.proc
  waiting := K.waiting.map D.proc

@[simp] theorem config_names (K : PreConfig S α Unit) (b : Bool) :
    (D.config K).names b = K.names () := rfl

@[simp] theorem config_running (K : PreConfig S α Unit) :
    (D.config K).running = K.running.map D.proc := rfl

@[simp] theorem config_waiting (K : PreConfig S α Unit) :
    (D.config K).waiting = K.waiting.map D.proc := rfl

/-- Away from `bad` the replacement does nothing. -/
theorem term_of_badFree {τ : S.Srt} {t : Term S α τ} (ht : D.BadFree t) (b : Bool) :
    replaceConsts (D.consts b) t = t :=
  replaceConsts_eq_self fun f hf => D.consts_eq_none b fun hc => ht (by rw [hc]; exact hf)

/-- Hence on a `bad`-free value it is the diagonal. -/
theorem val_of_badFree {τ : S.Srt} {u : Val S α Unit τ} (hu : D.BadFree (u ())) :
    D.val u = u.map fun _ => () := funext fun b => D.term_of_badFree hu b

/-- On the signal constant it produces the pair of public constants. -/
theorem term_badConst {τ : S.Srt} (hτ : S.resSort D.bad = τ) (b : Bool) :
    replaceConsts (D.consts b) (constTerm D.bad_arity hτ : Term S α τ)
      = hτ ▸ D.cTerm b := by
  subst hτ
  exact replaceConsts_app_some (D.consts_bad b) rfl _

section Subst

variable [DecidableEq (Sigma α)]

/-- The replacement commutes with substitution on values. -/
theorem val_substVar {τ υ₀ : S.Srt} (u : Val S α Unit τ) (x : α υ₀) (t : Val S α Unit υ₀) :
    D.val (u.substVar x t) = (D.val u).substVar x (D.val t) := by
  funext b
  change replaceConsts (D.consts b) ((u ()).subst (Term.substVar x (t ())))
      = (replaceConsts (D.consts b) (u ())).subst
        (Term.substVar x (replaceConsts (D.consts b) (t ())))
  rw [replaceConsts_subst_of_closed (D.consts_closed b)]
  refine congrArg (fun σ => Term.subst σ (replaceConsts (D.consts b) (u ())))
    (funext fun υ => funext fun w => ?_)
  by_cases hw : (⟨υ, w⟩ : Sigma α) = ⟨υ₀, x⟩
  · obtain ⟨rfl, hw'⟩ := Sigma.mk.injEq .. ▸ hw
    obtain rfl := eq_of_heq hw'
    simp [Term.substVar_self]
  · rw [Term.substVar_of_ne _ _ _ hw, Term.substVar_of_ne _ _ _ hw]
    exact replaceConsts_var _ w

/-- The replacement commutes with substitution on processes. -/
theorem proc_substVar (P : Proc S α Unit) {υ₀ : S.Srt} (x : α υ₀) (t : Val S α Unit υ₀) :
    D.proc (P.substVar x t) = (D.proc P).substVar x (D.val t) := by
  induction P with
  | input u y P ih =>
    by_cases hy : (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α)
    · simp only [proc, Proc.substVar, Proc.vmap, ite_eq_left hy, D.val_substVar]
    · simp only [proc, Proc.substVar, Proc.vmap, ite_eq_right hy, D.val_substVar]
      simp only [proc] at ih
      rw [ih]
  | new y P ih =>
    by_cases hy : (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α)
    · simp only [proc, Proc.substVar, Proc.vmap, ite_eq_left hy]
    · simp only [proc, Proc.substVar, Proc.vmap, ite_eq_right hy]
      simp only [proc] at ih
      rw [ih]
  | _ => simp_all [proc, Proc.substVar, Proc.vmap, D.val_substVar]

end Subst

/-! ## Public processes and the replacement -/

/-- On a public process the replacement is the diagonal. -/
theorem proc_of_public {P : Proc S α Unit} (hP : P.Public) :
    D.proc P = P.map fun _ => () := by
  have hval : ∀ {τ : S.Srt} (u : Val S α Unit τ), u.Pub → D.val u = u.map fun _ => () :=
    fun u hu => D.val_of_badFree fun hc => D.bad_not_pub (hu () D.bad hc)
  induction P with
  | nil => rfl
  | par P Q ihP ihQ =>
    change Proc.par (D.proc P) (D.proc Q) = Proc.par (P.map _) (Q.map _)
    rw [ihP hP.1, ihQ hP.2]
  | repl P ih =>
    change Proc.repl (D.proc P) = Proc.repl (P.map _)
    rw [ih hP]
  | input u x P ih =>
    change Proc.input (D.val u) x (D.proc P) = Proc.input (u.map _) x (P.map _)
    rw [hval u hP.1, ih hP.2]
  | output u v P ih =>
    change Proc.output (D.val u) (D.val v) (D.proc P)
      = Proc.output (u.map _) (v.map _) (P.map _)
    rw [hval u hP.1, hval v hP.2.1, ih hP.2.2]
  | ite u v P Q ihP ihQ =>
    change Proc.ite (D.val u) (D.val v) (D.proc P) (D.proc Q)
      = Proc.ite (u.map _) (v.map _) (P.map _) (Q.map _)
    rw [hval u hP.1, hval v hP.2.1, ihP hP.2.2.1, ihQ hP.2.2.2]
  | new x P ih =>
    change Proc.new x (D.proc P) = Proc.new x (P.map _)
    rw [ih hP]
  | wait P ih =>
    change Proc.wait (D.proc P) = Proc.wait (P.map _)
    rw [ih hP]

/-- Composing with a public configuration commutes with the replacement. -/
theorem config_comp_public {L K : PreConfig S α Unit} (hL : L.Public) :
    D.config (L.comp K) = (diag L).comp (D.config K) := by
  have hrun : ∀ Ps : Multiset (Proc S α Unit), (∀ P ∈ Ps, P.Public) →
      Ps.map D.proc = Ps.map (Proc.map fun _ => ()) :=
    fun Ps hPs => Multiset.map_congr rfl fun P hP => D.proc_of_public (hPs P hP)
  simp only [config, PreConfig.comp, diag, PreConfig.map, PreConfig.mk.injEq,
    Multiset.map_add]
  exact ⟨rfl, by rw [hrun _ hL.running], by rw [hrun _ hL.waiting]⟩

/-! ### Comparing values across the replacement -/

/-- On `bad`-free values, `=ᴱ` of the replacements is plain `E`-equality. -/
theorem eqv_val_iff {τ : S.Srt} {u v : Val S α Unit τ} (hu : D.BadFree (u ()))
    (hv : D.BadFree (v ())) : Val.Eqv E (D.val u) (D.val v) ↔ Conv E (u ()) (v ()) := by
  rw [D.val_of_badFree hu, D.val_of_badFree hv]
  exact ⟨fun h => h true, fun h _ => h⟩

/-- On `bad`-free values, `≠ᴱ` of the replacements is plain `E`-difference. -/
theorem neqv_val_iff {τ : S.Srt} {u v : Val S α Unit τ} (hu : D.BadFree (u ()))
    (hv : D.BadFree (v ())) : Val.Neqv E (D.val u) (D.val v) ↔ ¬ Conv E (u ()) (v ()) := by
  rw [D.val_of_badFree hu, D.val_of_badFree hv]
  exact ⟨fun h => h true, fun h _ => h⟩

/-- Hence `bad`-free values never make the split diverge. -/
theorem not_div_val {τ : S.Srt} {u v : Val S α Unit τ} (hu : D.BadFree (u ()))
    (hv : D.BadFree (v ())) : ¬ Val.Div E (D.val u) (D.val v) := by
  rintro ⟨hne, hnn⟩
  rcases Classical.em (Conv E (u ()) (v ())) with hc | hc
  · exact hne ((D.eqv_val_iff hu hv).mpr hc)
  · exact hnn ((D.neqv_val_iff hu hv).mpr hc)

/-- The replacement of the signal constant is the pair of public constants. -/
theorem val_of_isBadConst {τ : S.Srt} {v : Val S α Unit τ} (hτ : S.resSort D.bad = τ)
    (hveq : v () = constTerm D.bad_arity hτ) :
    D.val v = fun b => hτ ▸ D.cTerm b := by
  subst hτ
  funext b
  change replaceConsts (D.consts b) (v ()) = _
  rw [hveq]
  exact D.term_badConst rfl b

/-- Under (*), an output whose channel the *split* makes `=ᴱ` to a `bad`-free channel is
`bad`-free: otherwise `E` would identify the two public constants. -/
theorem badFree_of_eqv_val {τ υ : S.Srt} {u v : Val S α Unit τ} {t : Val S α Unit υ}
    (hu : D.BadFree (u ()))
    (hout : (D.BadFree (v ()) ∨ D.IsBadConst (v ())) ∧ D.BadFree (t ()))
    (heqv : Val.Eqv E (D.val u) (D.val v)) : D.BadFree (v ()) ∧ D.BadFree (t ()) := by
  rcases hout.1 with h | ⟨hτ, hveq⟩
  · exact ⟨h, hout.2⟩
  · subst hτ
    exfalso
    rw [D.val_of_badFree hu, D.val_of_isBadConst rfl hveq] at heqv
    exact D.not_conv_cTerm
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (heqv true)) (heqv false))

/-! ### Divergence and the signal -/

/-- **If the split diverges, the configuration signals on `bad`.** A test never diverges,
its values being `bad`-free; a communication diverges only against the signal. -/
theorem emits_of_diverges {K₀ : PreConfig S α Bool} (h : Diverges E K₀)
    {K : PreConfig S α Unit} (hK₀ : K₀ = D.config K) (hK : D.SignalOnlyConfig K) :
    Emits E K ⟨S.resSort D.bad, D.badTerm⟩ := by
  obtain ⟨N, Pe, Pa⟩ := K
  cases h with
  | @comm N' Pe' Pa' τ υ u' v' x t' P' Q' hdiv =>
    simp only [config, PreConfig.mk.injEq] at hK₀
    obtain ⟨hN, hPe, hPa⟩ := hK₀
    obtain ⟨Pin, rest, rfl, hPin, hrest⟩ := exists_cons_of_map_eq_cons hPe.symm
    obtain ⟨Pout, rest', rfl, hPout, hrest'⟩ := exists_cons_of_map_eq_cons hrest
    obtain ⟨u, P, rfl, hu, hP⟩ := Proc.exists_input_of_vmap hPin
    obtain ⟨v, t, Q, rfl, hv, ht, hQ⟩ := Proc.exists_output_of_vmap hPout
    obtain ⟨hin, hrestsig⟩ := D.signalOnly_cons hK.running
    obtain ⟨hout, _⟩ := D.signalOnly_cons hrestsig
    subst hu; subst hv
    rcases hout.1 with hvf | ⟨hτ, hveq⟩
    · exact absurd hdiv (D.not_div_val hin.1 hvf)
    · subst hτ
      refine ⟨Proc.output v t Q, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _),
        υ, v, t, Q, rfl, fun _ => ?_⟩
      rw [hveq]
      exact Relation.EqvGen.refl _
  | @test N' Pe' Pa' τ u' v' P' Q' hdiv =>
    simp only [config, PreConfig.mk.injEq] at hK₀
    obtain ⟨hN, hPe, hPa⟩ := hK₀
    obtain ⟨R, rest, rfl, hR, hrest⟩ := exists_cons_of_map_eq_cons hPe.symm
    obtain ⟨u, v, P, Q, rfl, hu, hv, hP, hQ⟩ := Proc.exists_ite_of_vmap hR
    obtain ⟨hite, _⟩ := D.signalOnly_cons hK.running
    subst hu; subst hv
    exact absurd hdiv (D.not_div_val hite.1 hite.2.1)

section Backward

variable [DecidableEq (Sigma α)]

theorem exists_of_not_noDiv {X : PreConfig S α Bool} (h : ¬ NoDiv E X) :
    ∃ L : PreConfig S α Unit, L.Public ∧ L.AllClosed ∧
      DivergesStar E ((diag L).comp X) := by
  by_contra hc
  exact h fun L hL hLcl hdiv => hc ⟨L, hL, hLcl, hdiv⟩

/-! ### From the split back to the configuration -/

/-- **A transition of the split comes from a transition of the configuration.** -/
theorem transition_of_config {K₀ M : PreConfig S α Bool} (h : Transition E K₀ M)
    {K : PreConfig S α Unit} (hK₀ : K₀ = D.config K) (hK : D.SignalOnlyConfig K) :
    ∃ K' : PreConfig S α Unit, Transition E K K' ∧ M = D.config K' := by
  obtain ⟨N, Pe, Pa⟩ := K
  induction h with
  | @nil N' Pe' Pa' =>
    simp only [config, PreConfig.mk.injEq] at hK₀
    obtain ⟨hN, hPe, hPa⟩ := hK₀
    subst hN; subst hPa
    obtain ⟨P, rest, rfl, hP, hrest⟩ := exists_cons_of_map_eq_cons hPe.symm
    obtain rfl := Proc.eq_nil_of_vmap (F := fun _ => D.val) hP
    subst hrest
    exact ⟨⟨N, rest, Pa⟩, .nil, by simp [config]⟩
  | @par N' Pe' Pa' P' Q' =>
    simp only [config, PreConfig.mk.injEq] at hK₀
    obtain ⟨hN, hPe, hPa⟩ := hK₀
    subst hN; subst hPa
    obtain ⟨P, rest, rfl, hP, hrest⟩ := exists_cons_of_map_eq_cons hPe.symm
    obtain ⟨P₀, Q₀, rfl, hP₀, hQ₀⟩ := Proc.exists_par_of_vmap hP
    subst hrest; subst hP₀; subst hQ₀
    exact ⟨⟨N, P₀ ::ₘ Q₀ ::ₘ rest, Pa⟩, .par, by simp [config, D.proc_eq_vmap]⟩
  | @repl N' Pe' Pa' P' =>
    simp only [config, PreConfig.mk.injEq] at hK₀
    obtain ⟨hN, hPe, hPa⟩ := hK₀
    subst hN; subst hPa
    obtain ⟨P, rest, rfl, hP, hrest⟩ := exists_cons_of_map_eq_cons hPe.symm
    obtain ⟨P₀, rfl, hP₀⟩ := Proc.exists_repl_of_vmap hP
    subst hrest; subst hP₀
    exact ⟨⟨N, P₀ ::ₘ .repl P₀ ::ₘ rest, Pa⟩, .repl, by simp [config, D.proc_eq_vmap]⟩
  | @comm N' Pe' Pa' τ υ u' v' x t' P' Q' hconv =>
    simp only [config, PreConfig.mk.injEq] at hK₀
    obtain ⟨hN, hPe, hPa⟩ := hK₀
    subst hN; subst hPa
    obtain ⟨Pin, rest, rfl, hPin, hrest⟩ := exists_cons_of_map_eq_cons hPe.symm
    obtain ⟨Pout, rest', rfl, hPout, hrest'⟩ := exists_cons_of_map_eq_cons hrest
    obtain ⟨u, P, rfl, hu, hP⟩ := Proc.exists_input_of_vmap hPin
    obtain ⟨v, t, Q, rfl, hv, ht, hQ⟩ := Proc.exists_output_of_vmap hPout
    obtain ⟨hin, hrestsig⟩ := D.signalOnly_cons hK.running
    obtain ⟨hout, _⟩ := D.signalOnly_cons hrestsig
    subst hu; subst hv; subst ht; subst hP; subst hQ; subst hrest'
    obtain ⟨hvfree, htfree⟩ := D.badFree_of_eqv_val hin.1 ⟨hout.1, hout.2.1⟩ hconv
    exact ⟨⟨N, P.substVar x t ::ₘ Q ::ₘ rest', Pa⟩,
      .comm (fun _ => (D.eqv_val_iff hin.1 hvfree).mp hconv),
      by simp [config, D.proc_substVar, D.proc_eq_vmap]⟩
  | @test_true N' Pe' Pa' τ u' v' P' Q' hconv =>
    simp only [config, PreConfig.mk.injEq] at hK₀
    obtain ⟨hN, hPe, hPa⟩ := hK₀
    subst hN; subst hPa
    obtain ⟨R, rest, rfl, hR, hrest⟩ := exists_cons_of_map_eq_cons hPe.symm
    obtain ⟨u, v, P, Q, rfl, hu, hv, hP, hQ⟩ := Proc.exists_ite_of_vmap hR
    obtain ⟨hite, _⟩ := D.signalOnly_cons hK.running
    subst hu; subst hv; subst hP; subst hQ; subst hrest
    exact ⟨⟨N, P ::ₘ rest, Pa⟩,
      .test_true (fun _ => (D.eqv_val_iff hite.1 hite.2.1).mp hconv),
      by simp [config, D.proc_eq_vmap]⟩
  | @test_false N' Pe' Pa' τ u' v' P' Q' hne =>
    simp only [config, PreConfig.mk.injEq] at hK₀
    obtain ⟨hN, hPe, hPa⟩ := hK₀
    subst hN; subst hPa
    obtain ⟨R, rest, rfl, hR, hrest⟩ := exists_cons_of_map_eq_cons hPe.symm
    obtain ⟨u, v, P, Q, rfl, hu, hv, hP, hQ⟩ := Proc.exists_ite_of_vmap hR
    obtain ⟨hite, _⟩ := D.signalOnly_cons hK.running
    subst hu; subst hv; subst hP; subst hQ; subst hrest
    exact ⟨⟨N, Q ::ₘ rest, Pa⟩,
      .test_false (fun _ => (D.neqv_val_iff hite.1 hite.2.1).mp hne),
      by simp [config, D.proc_eq_vmap]⟩
  | @new N' Pe' Pa' τ x P' n hn hτ hfresh =>
    simp only [config, PreConfig.mk.injEq] at hK₀
    obtain ⟨hN, hPe, hPa⟩ := hK₀
    subst hN; subst hPa
    obtain ⟨R, rest, rfl, hR, hrest⟩ := exists_cons_of_map_eq_cons hPe.symm
    obtain ⟨P, rfl, hP⟩ := Proc.exists_new_of_vmap hR
    subst hP; subst hrest
    have hval : D.val (fun _ => nameTerm hn hτ) = fun _ : Bool => nameTerm hn hτ :=
      D.val_of_badFree (D.badFree_nameTerm hn hτ)
    exact ⟨⟨fun _ => insert n (N ()), P.substVar x (fun _ => nameTerm hn hτ) ::ₘ rest, Pa⟩,
      .new hn hτ (fun _ => hfresh true),
      by simp [config, D.proc_substVar, D.proc_eq_vmap, hval]⟩
  | @wait N' Pe' Pa' P' =>
    simp only [config, PreConfig.mk.injEq] at hK₀
    obtain ⟨hN, hPe, hPa⟩ := hK₀
    subst hN; subst hPa
    obtain ⟨R, rest, rfl, hR, hrest⟩ := exists_cons_of_map_eq_cons hPe.symm
    obtain ⟨P, rfl, hP⟩ := Proc.exists_wait_of_vmap hR
    subst hP; subst hrest
    exact ⟨⟨N, rest, P ::ₘ Pa⟩, .wait, by simp [config, D.proc_eq_vmap]⟩
  | @next N' Pe' Pa' hPa0 =>
    simp only [config, PreConfig.mk.injEq] at hK₀
    obtain ⟨hN, hPe, hPa⟩ := hK₀
    subst hN; subst hPa; subst hPe
    refine ⟨⟨N, Pa, 0⟩, .next ?_, by simp [config]⟩
    intro hc
    exact hPa0 (by rw [hc]; simp)

end Backward

/-! ## `lem:codage_surete` -/

section Main

variable [DecidableEq (Sigma α)] [∀ τ : S.Srt, Infinite (α τ)]

/-- **(*) survives a transition.** -/
theorem signalOnlyConfig_transition {K K' : PreConfig S α Unit}
    (hK : D.SignalOnlyConfig K) (h : Transition E K K') : D.SignalOnlyConfig K' := by
  induction h with
  | @nil N Pe Pa =>
    exact ⟨(D.signalOnly_cons hK.running).2, hK.waiting⟩
  | @par N Pe Pa P Q =>
    obtain ⟨hPQ, hrest⟩ := D.signalOnly_cons hK.running
    refine ⟨fun R hR => ?_, hK.waiting⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact hPQ.1
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact hPQ.2
      · exact hrest R hR
  | @repl N Pe Pa P =>
    obtain ⟨hP, hrest⟩ := D.signalOnly_cons hK.running
    refine ⟨fun R hR => ?_, hK.waiting⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact hP
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact hP
      · exact hrest R hR
  | @comm N Pe Pa τ υ u v x t P Q hconv =>
    obtain ⟨hin, hrest⟩ := D.signalOnly_cons hK.running
    obtain ⟨hout, hrest⟩ := D.signalOnly_cons hrest
    obtain ⟨_, ht⟩ := D.out_badFree_of_conv hin.1 ⟨hout.1, hout.2.1⟩ (hconv ())
    refine ⟨fun R hR => ?_, hK.waiting⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact D.signalOnly_substVar hin.2 x ht
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact hout.2.2
      · exact hrest R hR
  | @test_true N Pe Pa τ u v P Q hconv =>
    obtain ⟨hite, hrest⟩ := D.signalOnly_cons hK.running
    refine ⟨fun R hR => ?_, hK.waiting⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact hite.2.2.1
    · exact hrest R hR
  | @test_false N Pe Pa τ u v P Q hne =>
    obtain ⟨hite, hrest⟩ := D.signalOnly_cons hK.running
    refine ⟨fun R hR => ?_, hK.waiting⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact hite.2.2.2
    · exact hrest R hR
  | @new N Pe Pa τ x P n hn hτ hfresh =>
    obtain ⟨hP, hrest⟩ := D.signalOnly_cons hK.running
    refine ⟨fun R hR => ?_, hK.waiting⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact D.signalOnly_substVar (show D.SignalOnly P from hP) x
        (t := fun _ => nameTerm hn hτ) (D.badFree_nameTerm hn hτ)
    · exact hrest R hR
  | @wait N Pe Pa P =>
    obtain ⟨hP, hrest⟩ := D.signalOnly_cons hK.running
    refine ⟨hrest, fun R hR => ?_⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact hP
    · exact hK.waiting R hR
  | @next N Pe Pa hPa => exact ⟨hK.waiting, by simp⟩

/-- **A transition of the configuration is one of its split.** -/
theorem transition_config {K K' : PreConfig S α Unit} (hK : D.SignalOnlyConfig K)
    (h : Transition E K K') : Transition E (D.config K) (D.config K') := by
  induction h with
  | @nil N Pe Pa => simpa [config] using Transition.nil
  | @par N Pe Pa P Q => simpa [config] using Transition.par
  | @repl N Pe Pa P => simpa [config] using Transition.repl
  | @comm N Pe Pa τ υ u v x t P Q hconv =>
    obtain ⟨hin, hrest⟩ := D.signalOnly_cons hK.running
    obtain ⟨hout, _⟩ := D.signalOnly_cons hrest
    obtain ⟨hv, ht⟩ := D.out_badFree_of_conv hin.1 ⟨hout.1, hout.2.1⟩ (hconv ())
    have heqv : Val.Eqv E (D.val u) (D.val v) := by
      rw [D.val_of_badFree hin.1, D.val_of_badFree hv]
      exact fun _ => hconv ()
    simpa [config, D.proc_substVar] using Transition.comm heqv
  | @test_true N Pe Pa τ u v P Q hconv =>
    obtain ⟨hite, _⟩ := D.signalOnly_cons hK.running
    have heqv : Val.Eqv E (D.val u) (D.val v) := by
      rw [D.val_of_badFree hite.1, D.val_of_badFree hite.2.1]
      exact fun _ => hconv ()
    simpa [config] using Transition.test_true heqv
  | @test_false N Pe Pa τ u v P Q hne =>
    obtain ⟨hite, _⟩ := D.signalOnly_cons hK.running
    have hneqv : Val.Neqv E (D.val u) (D.val v) := by
      rw [D.val_of_badFree hite.1, D.val_of_badFree hite.2.1]
      exact fun _ => hne ()
    simpa [config] using Transition.test_false hneqv
  | @new N Pe Pa τ x P n hn hτ hfresh =>
    have hval : D.val (fun _ => nameTerm hn hτ) = fun _ : Bool => nameTerm hn hτ :=
      D.val_of_badFree (D.badFree_nameTerm hn hτ)
    simpa [config, D.proc_substVar, hval] using
      Transition.new (E := E) (N := fun _ : Bool => N ()) (x := x) (P := D.proc P) hn hτ
        fun _ => hfresh ()
  | @wait N Pe Pa P => simpa [config] using Transition.wait
  | @next N Pe Pa hPa =>
    exact Transition.next (by simpa [config] using fun hc => hPa (by simpa using hc))

/-! ### Divergence and the signal -/

/-- **A configuration that signals makes its split diverge**, against a public listener on
`c₀`: the listener matches the first component of `diff[c₀,c₁]` and not the second. -/
theorem not_noDiv_of_emits {K : PreConfig S α Unit} (hK : D.SignalOnlyConfig K)
    (h : Emits E K ⟨S.resSort D.bad, D.badTerm⟩) : ¬ NoDiv E (D.config K) := by
  obtain ⟨P, hP, υ, v, t, Q, rfl, hv⟩ := h
  obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem hP
  have hsig := hK.running _ hP
  have hval : D.val v = fun b => D.cTerm b := by
    rcases hsig.1 with hvf | ⟨hτ, hveq⟩
    · exact absurd (hv ()) (D.not_conv_badTerm hvf)
    · exact D.val_of_isBadConst hτ hveq
  intro hnd
  refine hnd ⟨fun _ => ∅, {Proc.input (fun _ => D.cTerm true) (Classical.arbitrary (α υ))
    Proc.nil}, 0⟩ ⟨fun _ => rfl, fun R hR => ?_, by simp⟩
    ⟨fun R hR => ?_, by simp⟩ ⟨_, .refl, ?_⟩
  · simp only [Multiset.mem_singleton] at hR
    subst hR
    exact ⟨fun _ => D.pubTerm_cTerm true, trivial⟩
  · simp only [Multiset.mem_singleton] at hR
    subst hR
    exact ⟨fun _ => by simp [Split.cTerm], trivial⟩
  · have hcfg : (diag (⟨fun _ => ∅, {Proc.input (fun _ => D.cTerm true)
        (Classical.arbitrary (α υ)) Proc.nil}, 0⟩ : PreConfig S α Unit)).comp (D.config K)
        = ⟨fun _ => ∅ ∪ K.names (),
          Proc.input (fun _ => D.cTerm true) (Classical.arbitrary (α υ)) Proc.nil ::ₘ
            (Proc.output (D.val v) (D.val t) (D.proc Q) ::ₘ rest.map D.proc),
          K.waiting.map D.proc⟩ := by
      have hswap : Proc.output (D.val v) (D.val t) (D.proc Q) ::ₘ
            Proc.input (fun _ => D.cTerm true) (Classical.arbitrary (α υ)) Proc.nil ::ₘ
              rest.map D.proc
          = Proc.input (fun _ => D.cTerm true) (Classical.arbitrary (α υ)) Proc.nil ::ₘ
            Proc.output (D.val v) (D.val t) (D.proc Q) ::ₘ rest.map D.proc :=
        Multiset.cons_swap _ _ _
      simp [PreConfig.comp, diag, PreConfig.map, config, hrest, hswap]
    rw [hcfg, hval]
    refine Diverges.comm ⟨fun hc => ?_, fun hc => ?_⟩
    · exact D.not_conv_cTerm (hc false)
    · exact hc true (Relation.EqvGen.refl _)

/-! ### `lem:codage_surete` -/

/-- Reaching the signal makes the split divergent under a public context. -/
theorem not_noDiv_of_transitions {K M : PreConfig S α Unit} (hstep : Transitions E K M)
    (hem : Emits E M ⟨S.resSort D.bad, D.badTerm⟩) :
    D.SignalOnlyConfig K → ¬ NoDiv E (D.config K) := by
  induction hstep using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun hK => D.not_noDiv_of_emits hK hem
  | head hstep' _ ih =>
    intro hK hnd
    exact absurd (hnd.transition (D.transition_config hK hstep'))
      (ih (D.signalOnlyConfig_transition hK hstep'))

/-- Conversely, a divergence of the split means the signal is reachable. -/
theorem barb_of_transitions {K₀ M : PreConfig S α Bool} (hstep : Transitions E K₀ M)
    (hdiv : Diverges E M) : ∀ K : PreConfig S α Unit, K₀ = D.config K →
      D.SignalOnlyConfig K → Barb E K ⟨S.resSort D.bad, D.badTerm⟩ := by
  induction hstep using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun K hK₀ hK => (D.emits_of_diverges hdiv hK₀ hK).barb
  | head hstep' _ ih =>
    intro K hK₀ hK
    obtain ⟨K', hstep'', rfl⟩ := D.transition_of_config hstep' hK₀ hK
    exact Barb.of_transitions (.single hstep'')
      (ih K' rfl (D.signalOnlyConfig_transition hK hstep''))

/-- **`lem:codage_surete`.** Some public context makes `𝒦` signal on `bad` exactly when some public
context makes `𝒦{bad ↦ diff[c₀,c₁]}` diverge. -/
theorem codage_surete {K : PreConfig S α Unit} (hK : D.SignalOnlyConfig K) :
    (∃ L : PreConfig S α Unit, L.Public ∧ L.AllClosed ∧
        Barb E (L.comp K) ⟨S.resSort D.bad, D.badTerm⟩) ↔
      ∃ L : PreConfig S α Unit, L.Public ∧ L.AllClosed ∧
        DivergesStar E ((diag L).comp (D.config K)) := by
  constructor
  · rintro ⟨L, hL, hLcl, M, hstep, hem⟩
    have hnd := D.not_noDiv_of_transitions hstep hem (D.signalOnlyConfig_comp hL hK)
    rw [D.config_comp_public hL] at hnd
    obtain ⟨L', hL', hL'cl, hdiv⟩ := exists_of_not_noDiv hnd
    refine ⟨L'.comp L, hL'.comp hL, ⟨fun P hP => ?_, fun P hP => ?_⟩, ?_⟩
    · rcases Multiset.mem_add.mp hP with hmem | hmem
      · exact hL'cl.1 P hmem
      · exact hLcl.1 P hmem
    · rcases Multiset.mem_add.mp hP with hmem | hmem
      · exact hL'cl.2 P hmem
      · exact hLcl.2 P hmem
    · rwa [diag_comp, PreConfig.comp_assoc]
  · rintro ⟨L, hL, hLcl, M, hstep, hdiv⟩
    rw [← D.config_comp_public hL] at hstep
    exact ⟨L, hL, hLcl,
      D.barb_of_transitions hstep hdiv _ rfl (D.signalOnlyConfig_comp hL hK)⟩

end Main

end Ops

end Split

end Safety

end Specification
