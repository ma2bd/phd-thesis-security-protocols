import Specification.Examples
import Specification.SecurityProperties
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# The dictionary attack of `ex:handshake_guessing`

`ex:handshake_guessing` claims that the Handshake protocol admits an off-line dictionary attack on
the shared keys, in the sense of `def:att_dict`: `P₁* ≉diff P₂*`. After one honest session the
attacker holds `m₁ = {N}ₖ` and `m₂ = {f(N)}ₖ`, and it can tell the true key `k` from any other value
`y` by testing

  `f(dec(m₁,y)) = dec(m₂,y)`,

which holds for `y = k` and fails for a fresh name. This file carries that attack out.

**A concrete model.** Everything before this point in the formalisation of chapter 3 is
parametric in the signature and the theory `E`; the attack is the first statement that needs a
*specific* one. The signature here is the fragment of `ex:handshake0` that the attack uses —
symmetric encryption `enc`, its decryption `dec`, the function `f`, the public channel `c` and a
countable supply of names — and `E` is the theory `E₀` of `ex:handshake0` in full, both equations of
a deterministic surjective cipher:

  `dec(enc(x,y),y) ≐ x` and `enc(dec(x,y),y) ≐ x`.

The shared key `k_AB` is a restricted name here rather than `k(a,b)` for a private binary
symbol `k`; what the attack uses of it is that the attacker cannot construct it.

**The negative equational fact.** The attack needs `f(dec(m₁,x)) ≠ᴱ dec(m₂,x)` for a fresh
name `x`. Chapter 2 has no critical-pair machinery, so rather than proving `E₀` convergent this
file exhibits an *algebra* in which both its equations hold: `eval_eq_of_conv` then turns any
separation in the algebra into a non-convertibility. The algebra is a non-abelian group, with
`enc(u,v) = u · v` and `dec(u,v) = u · v⁻¹`, which makes the two equations group axioms — that
is exactly what "deterministic surjective cipher" says — and the test's two sides `κ · φ` and
`φ · κ`.

**What is formalised.** `not_hiddenOffline` is the statement of `def:att_dict`, negated:
taking `C` to be one finished session of the protocol, `Q` to be `0` and the secret to be the
shared key, the property `HiddenOffline (≈diff)` fails. The witness is refutable because a
diff-equivalence between two configurations that run a single process has only one candidate
witness (`PreConfig.eq_of_proj_singleton`), so it is enough to make *that* one diverge.

The processes `P₁*` and `P₂*` of `ex:handshake_guessing` itself are bigger: the roles `P_A`, `P_B`,
the key function `k(·,·)`, the intruder's own sessions and the replications are all there so that
*some* run hands `m₁` and `m₂` to the attacker. They contribute nothing to the refutation, and
what takes their place here is a context that publishes those two messages directly. The
attack — the equational facts, the phase change, the forced witness and the divergence — is
the same.
-/

namespace Specification

namespace Handshake

open Preliminaires

/-! ## The signature -/

/-- The symbols of the example: symmetric encryption, decryption, the function `f`, the public
channel `c`, and a countable supply of names. -/
inductive Op where
  | /-- Symmetric encryption. -/
    enc
  | /-- Decryption. -/
    dec
  | /-- The function `f` applied to the nonce. -/
    ffun
  | /-- The public channel `c`. -/
    chan
  | /-- The names. -/
    nm (i : ℕ)
  deriving DecidableEq

/-- One sort of messages; channels are messages too, as in §3.1.1. Reducible, so that the
sort `()` and the arities are seen through by the type-correctness checks that `simp`
performs at reducible transparency. -/
@[reducible] def sig : Signature where
  Srt := Unit
  Op := Op
  arity
    | .enc => 2
    | .dec => 2
    | .ffun => 1
    | .chan => 0
    | .nm _ => 0
  argSort _ _ := ()
  resSort _ := ()
  cst _ := Op.chan
  cst_arity _ := rfl
  cst_sort _ := rfl

/-- The variables: countably many, of the single sort. -/
abbrev var : sig.Srt → Type := fun _ => ℕ

instance : Subsingleton sig.Srt := inferInstanceAs (Subsingleton Unit)

instance : DecidableEq sig.Srt := inferInstanceAs (DecidableEq Unit)

instance : DecidableEq sig.Op := inferInstanceAs (DecidableEq Op)

instance (τ : sig.Srt) : DecidableEq (var τ) := inferInstanceAs (DecidableEq ℕ)

instance : DecidableEq (Sigma var) := inferInstance

theorem arity_enc : sig.arity .enc = 2 := rfl

theorem arity_dec : sig.arity .dec = 2 := rfl

theorem arity_ffun : sig.arity .ffun = 1 := rfl

/-- The names of the example: the constants `nm i`. -/
def IsNm : Op → Prop
  | .nm _ => True
  | _ => False

/-- The public symbols of the example: everything but the names. -/
def IsPub : Op → Prop
  | .nm _ => False
  | _ => True

/-- Names are names, and everything else is public. -/
instance : Kinds sig where
  Pub := IsPub
  Nm := IsNm
  nm_arity f hf := by cases f <;> first | rfl | simp_all [IsNm]
  nm_not_pub f hf := by cases f <;> simp_all [IsNm, IsPub]
  nm_infinite τ :=
    Infinite.of_injective
      (fun i : ℕ => (⟨.nm i, trivial, Subsingleton.elim _ _⟩ :
        {n : Op // IsNm n ∧ sig.resSort n = τ}))
      fun i j hij => by simpa using congrArg Subtype.val hij

/-- **And being public is decidable**, which an executable procedure needs: `Imitate` applies at a
public symbol and `Fail` at a private one, so the enumerators test this. -/
instance decidablePubIsPub : DecidablePred (Kinds.Pub (S := sig)) := fun f =>
  match f with
  | .nm _ => isFalse (by simp [Kinds.Pub, IsPub])
  | .enc => isTrue trivial
  | .dec => isTrue trivial
  | .ffun => isTrue trivial
  | .chan => isTrue trivial

theorem nm_isNm (i : ℕ) : Kinds.Nm (S := sig) (Op.nm i) := trivial

theorem chan_isPub : Kinds.Pub (S := sig) Op.chan := trivial

/-! ## Terms -/

/-- A vector of two arguments, for `enc` and `dec`. -/
def args₂ {f : Op} (a b : Term sig var ()) :
    (i : Fin (sig.arity f)) → Term sig var (sig.argSort f i) :=
  fun i => if (i : ℕ) = 0 then a else b

/-- A vector of one argument, for `f`. -/
def args₁ {f : Op} (a : Term sig var ()) :
    (i : Fin (sig.arity f)) → Term sig var (sig.argSort f i) :=
  fun _ => a

/-- Substituting in a vector of two arguments. -/
theorem args₂_subst {f : Op} (σ : Subst sig var var) (a b : Term sig var ())
    (i : Fin (sig.arity f)) :
    (args₂ (f := f) a b i).subst σ = args₂ (f := f) (a.subst σ) (b.subst σ) i :=
  apply_ite (fun t : Term sig var () => t.subst σ) ((i : ℕ) = 0) a b

/-- `enc(a,b)`, the encryption of `a` under `b`. -/
def encT (a b : Term sig var ()) : Term sig var () := .app .enc rfl (args₂ a b)

/-- `dec(a,b)`, the decryption of `a` with `b`. -/
def decT (a b : Term sig var ()) : Term sig var () := .app .dec rfl (args₂ a b)

/-- `f(a)`. -/
def fT (a : Term sig var ()) : Term sig var () := .app .ffun rfl (args₁ a)

/-- The name `nm i`, as a term. -/
def nmT (i : ℕ) : Term sig var () := constTerm (f := Op.nm i) rfl rfl

/-- The public channel `c`, as a term. -/
def chanT : Term sig var () := constTerm (f := Op.chan) rfl rfl

@[simp] theorem subst_encT (σ : Subst sig var var) (a b : Term sig var ()) :
    (encT a b).subst σ = encT (a.subst σ) (b.subst σ) := by
  simp only [encT, Term.subst_app]
  exact congrArg _ (funext fun i => args₂_subst (f := Op.enc) σ a b i)

@[simp] theorem subst_decT (σ : Subst sig var var) (a b : Term sig var ()) :
    (decT a b).subst σ = decT (a.subst σ) (b.subst σ) := by
  simp only [decT, Term.subst_app]
  exact congrArg _ (funext fun i => args₂_subst (f := Op.dec) σ a b i)

@[simp] theorem subst_fT (σ : Subst sig var var) (a : Term sig var ()) :
    (fT a).subst σ = fT (a.subst σ) := by
  simp only [fT, Term.subst_app]
  exact congrArg _ (funext fun _ => rfl)

@[simp] theorem subst_nmT (σ : Subst sig var var) (i : ℕ) : (nmT i).subst σ = nmT i :=
  constTerm_subst rfl rfl σ

@[simp] theorem subst_chanT (σ : Subst sig var var) : chanT.subst σ = chanT :=
  constTerm_subst rfl rfl σ

/-- Conversion under `f`. -/
theorem conv_fT {E : Rules sig var} {a b : Term sig var ()} (h : Conv E a b) :
    Conv E (fT a) (fT b) := by
  change Conv E (Term.app Op.ffun rfl (args₁ (f := Op.ffun) a))
    (Term.app Op.ffun rfl (args₁ (f := Op.ffun) b))
  exact conv_congr fun _ => h

/-! ## The theory `E₀` of `ex:handshake0` -/

/-- `dec(enc(x,y),y) ≐ x`. -/
def eqn₁ : Rule sig var := ⟨(), decT (encT (.var 0) (.var 1)) (.var 1), .var 0⟩

/-- `enc(dec(x,y),y) ≐ x`: the cipher is surjective. -/
def eqn₂ : Rule sig var := ⟨(), encT (decT (.var 0) (.var 1)) (.var 1), .var 0⟩

/-- The theory `E₀` of `ex:handshake0`: a deterministic surjective symmetric cipher. -/
def E : Rules sig var := {eqn₁, eqn₂}

/-- The substitution sending the two variables of the equations to `a` and `b`. -/
def sub₂ (a b : Term sig var ()) : Subst sig var var := fun _ i => if i = 0 then a else b

@[simp] theorem sub₂_zero (a b : Term sig var ()) : sub₂ a b () 0 = a := rfl

@[simp] theorem sub₂_one (a b : Term sig var ()) : sub₂ a b () 1 = b := rfl

/-- Decryption undoes encryption, in one rewrite step. -/
theorem step_dec (a b : Term sig var ()) : Step E (decT (encT a b) b) a := by
  have hmem : (⟨(), decT (encT (.var 0) (.var 1)) (.var 1), .var 0⟩ : Rule sig var) ∈ E :=
    Set.mem_insert _ _
  have hstep := Step.rule (R := E) (l := decT (encT (.var 0) (.var 1)) (.var 1))
    (r := (.var 0 : Term sig var ())) (sub₂ a b) hmem
  simpa using hstep

/-! ## A model of `E₀`

The attack needs `f(dec(m₁,x)) ≠ᴱ dec(m₂,x)` for a name `x` other than the key. Chapter 2 has
no critical pairs, so `E₀` cannot be shown convergent there; instead we exhibit an algebra in
which both its equations hold and the two terms take different values.

The algebra is a **group**: reading `enc(u,v)` as `u · v` and `dec(u,v)` as `u · v⁻¹` makes both
equations instances of the group axioms, whatever the other symbols are sent to — which is the
whole content of "a deterministic surjective cipher", `enc(·,v)` being a bijection with inverse
`dec(·,v)`. Sending every name but the key to the unit and reading `f(u)` as `u · φ`, the two
terms of the test become `κ · φ` and `φ · κ`, and a non-abelian group tells those apart.
-/

/-- The values of the model: the smallest non-abelian group. -/
abbrev Sem := DihedralGroup 3

/-- The value of the shared key. -/
def semKey : Sem := .r 1

/-- The value that `f` multiplies by. -/
def semF : Sem := .sr 0

/-- The value of a name. The key is the only name the model tells apart from the unit; that is
all the separation needs. -/
def semNm (i : ℕ) : Sem := if i = 1 then semKey else 1

/-- The value of a term in the model, under a valuation of the variables. -/
def eval (ρ : ℕ → Sem) : ∀ {τ : sig.Srt}, Term sig var τ → Sem
  | _, .var x => ρ x
  | _, .app .enc _ ts => eval ρ (ts (0 : Fin 2)) * eval ρ (ts (1 : Fin 2))
  | _, .app .dec _ ts => eval ρ (ts (0 : Fin 2)) * (eval ρ (ts (1 : Fin 2)))⁻¹
  | _, .app .ffun _ ts => eval ρ (ts (0 : Fin 1)) * semF
  | _, .app .chan _ _ => 1
  | _, .app (.nm i) _ _ => semNm i

@[simp] theorem eval_var (ρ : ℕ → Sem) (x : ℕ) :
    eval ρ (Term.var x : Term sig var ()) = ρ x := rfl

@[simp] theorem eval_encT (ρ : ℕ → Sem) (a b : Term sig var ()) :
    eval ρ (encT a b) = eval ρ a * eval ρ b := rfl

@[simp] theorem eval_decT (ρ : ℕ → Sem) (a b : Term sig var ()) :
    eval ρ (decT a b) = eval ρ a * (eval ρ b)⁻¹ := rfl

@[simp] theorem eval_fT (ρ : ℕ → Sem) (a : Term sig var ()) :
    eval ρ (fT a) = eval ρ a * semF := rfl

@[simp] theorem eval_nmT (ρ : ℕ → Sem) (i : ℕ) : eval ρ (nmT i) = semNm i := rfl

@[simp] theorem eval_chanT (ρ : ℕ → Sem) : eval ρ chanT = 1 := rfl

/-- The value of a substituted term: substitution acts on the valuation. -/
theorem eval_subst (ρ : ℕ → Sem) (σ : Subst sig var var) {τ : sig.Srt}
    (t : Term sig var τ) : eval ρ (t.subst σ) = eval (fun x => eval ρ (σ () x)) t := by
  induction t with
  | var x => rfl
  | app f hf ts ih => cases f <;> simp only [Term.subst_app, eval, ih]

/-- **The model does not see a rewrite step**, as soon as it validates every rule. -/
theorem eval_eq_of_step {R : Rules sig var}
    (hR : ∀ p ∈ R, ∀ ρ : ℕ → Sem, eval ρ p.lhs = eval ρ p.rhs) {τ : sig.Srt}
    {s t : Term sig var τ} (h : Step R s t) (ρ : ℕ → Sem) : eval ρ s = eval ρ t := by
  induction h generalizing ρ with
  | @rule τ' l r σ hmem =>
    rw [eval_subst, eval_subst]
    exact hR ⟨τ', l, r⟩ hmem _
  | @congr τ' f hf ts us i hstep hj ih =>
    have key : ∀ j, eval ρ (ts j) = eval ρ (us j) := by
      intro j
      by_cases hji : j = i
      · subst hji; exact ih ρ
      · rw [hj j hji]
    cases f with
    | enc => simp only [eval, key (0 : Fin 2), key (1 : Fin 2)]
    | dec => simp only [eval, key (0 : Fin 2), key (1 : Fin 2)]
    | ffun => simp only [eval, key (0 : Fin 1)]
    | chan => rfl
    | nm i => rfl

/-- **The model does not see conversion.** -/
theorem eval_eq_of_conv {R : Rules sig var}
    (hR : ∀ p ∈ R, ∀ ρ : ℕ → Sem, eval ρ p.lhs = eval ρ p.rhs) {τ : sig.Srt}
    {s t : Term sig var τ} (h : Conv R s t) (ρ : ℕ → Sem) : eval ρ s = eval ρ t := by
  induction h with
  | rel _ _ hst => exact eval_eq_of_step hR hst ρ
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The model validates both equations of `E₀`: they are the group axioms. -/
theorem eval_E : ∀ p ∈ E, ∀ ρ : ℕ → Sem, eval ρ p.lhs = eval ρ p.rhs := by
  rintro p (rfl | rfl) ρ
  · change eval ρ (decT (encT (.var 0) (.var 1)) (.var 1))
      = eval ρ (Term.var 0 : Term sig var ())
    simp
  · change eval ρ (encT (decT (.var 0) (.var 1)) (.var 1))
      = eval ρ (Term.var 0 : Term sig var ())
    simp

/-- Two terms the model separates are not `E₀`-convertible. -/
theorem not_conv_of_eval_ne {τ : sig.Srt} {s t : Term sig var τ} {ρ : ℕ → Sem}
    (h : eval ρ s ≠ eval ρ t) : ¬ Conv E s t := fun hc => h (eval_eq_of_conv eval_E hc ρ)

/-! ## The two equational facts the attack rests on -/

/-- The nonce `N` of the session. -/
def nonce : Term sig var () := nmT 0

/-- The shared key `k_AB`. -/
def key : Term sig var () := nmT 1

/-- `m₁ = {N}ₖ`, the first message of the session. -/
def msg₁ : Term sig var () := encT nonce key

/-- `m₂ = {f(N)}ₖ`, the second message of the session. -/
def msg₂ : Term sig var () := encT (fT nonce) key

@[simp] theorem subst_key (σ : Subst sig var var) : key.subst σ = key := by simp [key]

@[simp] theorem subst_msg₁ (σ : Subst sig var var) : msg₁.subst σ = msg₁ := by
  simp [msg₁, nonce, key]

@[simp] theorem subst_msg₂ (σ : Subst sig var var) : msg₂.subst σ = msg₂ := by
  simp [msg₂, nonce, key]

/-- **The attacker's test succeeds on the true key**: both sides convert to `f(N)`. -/
theorem conv_test_key : Conv E (fT (decT msg₁ key)) (decT msg₂ key) :=
  .trans _ _ _ (conv_fT (.rel _ _ (step_dec nonce key)))
    (.symm _ _ (.rel _ _ (step_dec (fT nonce) key)))

/-- **The attacker's test fails on any other name**: the model sends the left-hand side to
`κ · φ` and the right-hand side to `φ · κ`. -/
theorem not_conv_test_name {i : ℕ} (hi : i ≠ 1) :
    ¬ Conv E (fT (decT msg₁ (nmT i))) (decT msg₂ (nmT i)) := by
  refine not_conv_of_eval_ne (ρ := fun _ => (1 : Sem)) ?_
  simp only [msg₁, msg₂, nonce, key, eval_fT, eval_decT, eval_encT, eval_nmT]
  rw [show semNm i = 1 from ite_eq_right hi]
  decide

/-! ## Public terms -/

/-- A symbol applied to public arguments is public as soon as it is. -/
theorem pubTerm_app {f : Op} (hpub : Kinds.Pub (S := sig) f) {τ : sig.Srt}
    (hτ : sig.resSort f = τ)
    {ts : (i : Fin (sig.arity f)) → Term sig var (sig.argSort f i)}
    (hts : ∀ i, PubTerm (ts i)) : PubTerm (Term.app f hτ ts : Term sig var τ) := by
  intro g hg
  cases hg with
  | head _ _ => exact hpub
  | arg _ i h => exact hts i g h

theorem pubTerm_var {τ : sig.Srt} (x : var τ) : PubTerm (Term.var x : Term sig var τ) := by
  intro f hf
  cases hf

theorem pubTerm_chanT : PubTerm (chanT : Term sig var ()) :=
  pubTerm_app (f := Op.chan) trivial rfl fun i => (Fin.cast rfl i).elim0

theorem pubTerm_fT {a : Term sig var ()} (ha : PubTerm a) : PubTerm (fT a) :=
  pubTerm_app (f := Op.ffun) trivial rfl fun _ => ha

theorem pubTerm_decT {a b : Term sig var ()} (ha : PubTerm a) (hb : PubTerm b) :
    PubTerm (decT a b) :=
  pubTerm_app (f := Op.dec) trivial rfl fun i => by
    change PubTerm (if (i : ℕ) = 0 then a else b)
    split <;> assumption

/-! ## The names of a term, computed

The security properties of §3.2 present a protocol as a configuration through `configOf`, whose
restricted names are *all* the names of the process. Reading those off needs `termNames` and
`procNames` evaluated on the terms of this example.
-/

theorem biUnion_fin_zero {β : Type} [DecidableEq β] (f : Fin 0 → Finset β) :
    Finset.univ.biUnion f = ∅ := by simp

theorem biUnion_fin_one {β : Type} [DecidableEq β] (f : Fin 1 → Finset β) :
    Finset.univ.biUnion f = f 0 := by ext a; simp

theorem biUnion_fin_two {β : Type} [DecidableEq β] (f : Fin 2 → Finset β) :
    Finset.univ.biUnion f = f 0 ∪ f 1 := by ext a; simp [Fin.exists_fin_two]

@[simp] theorem kinds_nm_iff (f : Op) : Kinds.Nm (S := sig) f ↔ IsNm f := Iff.rfl

@[simp] theorem termNames_var {τ : sig.Srt} (x : var τ) :
    termNames (Term.var x : Term sig var τ) = ∅ := rfl

@[simp] theorem termNames_nmT (i : ℕ) : termNames (α := var) (nmT i) = {Op.nm i} := by
  simp [nmT, constTerm, termNames, IsNm]

@[simp] theorem termNames_chanT : termNames (α := var) chanT = ∅ := by
  simp [chanT, constTerm, termNames, IsNm]

@[simp] theorem termNames_encT (a b : Term sig var ()) :
    termNames (encT a b) = termNames a ∪ termNames b := by
  simp [encT, termNames, IsNm, biUnion_fin_two, args₂]

@[simp] theorem termNames_decT (a b : Term sig var ()) :
    termNames (decT a b) = termNames a ∪ termNames b := by
  simp [decT, termNames, IsNm, biUnion_fin_two, args₂]

@[simp] theorem termNames_fT (a : Term sig var ()) : termNames (fT a) = termNames a := by
  simp [fT, termNames, IsNm, args₁]

@[simp] theorem termNames_key : termNames (α := var) key = {Op.nm 1} := by simp [key]

@[simp] theorem termNames_msg₁ : termNames (α := var) msg₁ = {Op.nm 0, Op.nm 1} := by
  simp [msg₁, nonce]

@[simp] theorem termNames_msg₂ : termNames (α := var) msg₂ = {Op.nm 0, Op.nm 1} := by
  simp [msg₂, nonce]

/-! ## The two processes -/

section Processes

variable {ι ι' : Type}

/-- The variable the protocol binds for the name it creates. -/
def vx : var () := 0

/-- The attacker's variable for the first message. -/
def vy₁ : var () := 1

/-- The attacker's variable for the second message. -/
def vy₂ : var () := 2

/-- The attacker's variable for the value it tests. -/
def vy₃ : var () := 3

/-- A term, as a value with the same term in every component. -/
def constVal (t : Term sig var ()) : Val sig var ι () := fun _ => t

/-- The public channel `c`, as a value. -/
abbrev chanVal : Val sig var ι () := constVal chanT

/-- `diff[k, x]`: the shared key on the first component, the created name on the second. -/
def diffVal : Val sig var Bool () := fun b => cond b key (.var vx)

/-- The context of `def:att_dict` for this example: the protocol publishes the two messages of one
session of the Handshake protocol and leaves a hole behind them. -/
def dictCtx : Ctx sig var Unit :=
  .output chanVal (constVal msg₁) (.output chanVal (constVal msg₂) .hole)

/-- `C[0 | wait. new x. c̄⟨t⟩]`, the process `def:att_dict` forms out of `dictCtx`: after one
session of the protocol, `t` is revealed under a freshly created name. -/
def protoProc (t : Val sig var ι ()) : Proc sig var ι :=
  .output chanVal (constVal msg₁)
    (.output chanVal (constVal msg₂) (.par .nil (.wait (.new vx (.output chanVal t .nil)))))

/-- The attacker's test `f(dec(a,w)) = dec(b,w)` on the recorded messages `a` and `b` and the
value `w` it has been given. -/
def testProc (a b w : Val sig var ι ()) : Proc sig var ι :=
  .ite (fun i => fT (decT (a i) (w i))) (fun i => decT (b i) (w i)) .nil .nil

/-- The attacker after the phase change: it receives the value to test. -/
def listenProc (a b : Val sig var ι ()) : Proc sig var ι :=
  .input chanVal vy₃ (testProc a b (constVal (.var vy₃)))

/-- The attacker once it holds the two messages: it waits for the phase change. -/
def waitProc (a b : Val sig var ι ()) : Proc sig var ι := .wait (listenProc a b)

/-- The attacker: it records the two messages of the session, waits for the phase change, and then
tests the value the protocol reveals. This is the shape the proof of `prop:equiv_att_dict` produces:
sends and receives, a `wait`, then a receive and a test. -/
def attackProc : Proc sig var ι :=
  .input chanVal vy₁
    (.input chanVal vy₂ (waitProc (constVal (.var vy₁)) (constVal (.var vy₂))))

@[simp] theorem constVal_map (t : Term sig var ()) (f : ι' → ι) :
    (constVal t : Val sig var ι ()).map f = constVal t := rfl

theorem protoProc_map (t : Val sig var ι ()) (f : ι' → ι) :
    (protoProc t).map f = protoProc (t.map f) := rfl

theorem attackProc_map (f : ι' → ι) : (attackProc : Proc sig var ι).map f = attackProc := rfl

@[simp] theorem diffVal_true : diffVal true = key := rfl

@[simp] theorem diffVal_false : diffVal false = Term.var vx := rfl

/-- The channels of the protocol and of the attacker agree, so they can communicate. -/
theorem eqv_chan : Val.Eqv E (chanVal : Val sig var ι ()) chanVal :=
  fun _ => Relation.EqvGen.refl _

/-- The attacker is public: it only ever mentions `c`, `f`, `dec` and its own variables. -/
theorem attackProc_public : (attackProc : Proc sig var ι).Public :=
  ⟨fun _ => pubTerm_chanT, fun _ => pubTerm_chanT, fun _ => pubTerm_chanT,
    fun _ => pubTerm_fT (pubTerm_decT (pubTerm_var _) (pubTerm_var _)),
    fun _ => pubTerm_decT (pubTerm_var _) (pubTerm_var _), trivial, trivial⟩

/-! ## The run of the attack -/

/-- The protocol after it has published the first message. -/
def proto₁ : Proc sig var Bool :=
  .output chanVal (constVal msg₂) (.par .nil (.wait (.new vx (.output chanVal diffVal .nil))))

/-- The protocol after it has published both messages. -/
def proto₂ : Proc sig var Bool := .par .nil (.wait (.new vx (.output chanVal diffVal .nil)))

/-- The protocol once the hole of `dictCtx` has been reached. -/
def protoWait : Proc sig var Bool := .wait (.new vx (.output chanVal diffVal .nil))

/-- The protocol at the start of its second phase. -/
def proto₃ : Proc sig var Bool := .new vx (.output chanVal diffVal .nil)

/-- The value the protocol reveals: the shared key, or the name it has just created. -/
def freshVal : Val sig var Bool () := fun b => cond b key (nmT 2)

/-- The protocol revealing that value. -/
def proto₄ : Proc sig var Bool := .output chanVal freshVal .nil

/-- The attacker after it has recorded the first message. -/
def attack₁ : Proc sig var Bool :=
  .input chanVal vy₂ (waitProc (constVal msg₁) (constVal (.var vy₂)))

/-- The attacker after it has recorded both messages. -/
def attack₂ : Proc sig var Bool := waitProc (constVal msg₁) (constVal msg₂)

/-- The attacker in its second phase. -/
def attack₃ : Proc sig var Bool := listenProc (constVal msg₁) (constVal msg₂)

/-- The attacker's test, on the value the protocol has revealed. -/
def attack₄ : Proc sig var Bool := testProc (constVal msg₁) (constVal msg₂) freshVal

/-- Substituting a variable other than `x` leaves it alone. -/
@[simp] theorem substVar_apply_of_ne {x y : var ()} (h : y ≠ x) (t : Term sig var ()) :
    Term.substVar x t () y = .var y :=
  Term.substVar_of_ne x t y (by simpa using h)

@[simp] theorem substVar_chanVal (x : var ()) (w : Val sig var ι ()) :
    (chanVal : Val sig var ι ()).substVar x w = chanVal := funext fun _ => subst_chanT _

@[simp] theorem substVar_msg₁ (x : var ()) (w : Val sig var ι ()) :
    (constVal msg₁ : Val sig var ι ()).substVar x w = constVal msg₁ :=
  funext fun _ => subst_msg₁ _

@[simp] theorem substVar_msg₂ (x : var ()) (w : Val sig var ι ()) :
    (constVal msg₂ : Val sig var ι ()).substVar x w = constVal msg₂ :=
  funext fun _ => subst_msg₂ _

@[simp] theorem substVar_varVal_self (x : var ()) (w : Val sig var ι ()) :
    (constVal (Term.var x) : Val sig var ι ()).substVar x w = w :=
  funext fun _ => by simp [constVal, Val.substVar]

@[simp] theorem substVar_varVal_ne {x y : var ()} (h : y ≠ x) (w : Val sig var ι ()) :
    (constVal (Term.var y) : Val sig var ι ()).substVar x w = constVal (Term.var y) :=
  funext fun _ => by simp [constVal, Val.substVar, h]

@[simp] theorem testProc_substVar (a b w : Val sig var ι ()) (x : var ())
    (t : Val sig var ι ()) :
    (testProc a b w).substVar x t
      = testProc (a.substVar x t) (b.substVar x t) (w.substVar x t) := by
  have hu : Val.substVar (fun i => fT (decT (a i) (w i))) x t
      = fun i => fT (decT ((a.substVar x t) i) ((w.substVar x t) i)) := by
    funext i; simp [Val.substVar]
  have hv : Val.substVar (fun i => decT (b i) (w i)) x t
      = fun i => decT ((b.substVar x t) i) ((w.substVar x t) i) := by
    funext i; simp [Val.substVar]
  simp only [testProc, Proc.substVar, hu, hv]

/-- The first communication: the attacker records `m₁`. -/
theorem subst_attack₁ :
    (Proc.input chanVal vy₂
        (waitProc (constVal (Term.var vy₁)) (constVal (Term.var vy₂)))).substVar vy₁
      (constVal msg₁) = attack₁ := by
  have h₂ : (vy₂ : var ()) ≠ vy₁ := by decide
  have h₃ : (vy₃ : var ()) ≠ vy₁ := by decide
  have hs₂ : (⟨(), vy₂⟩ : Sigma var) ≠ ⟨(), vy₁⟩ := by decide
  have hs₃ : (⟨(), vy₃⟩ : Sigma var) ≠ ⟨(), vy₁⟩ := by decide
  simp [attack₁, waitProc, listenProc, Proc.substVar, h₂, h₃, hs₂, hs₃]

/-- The second communication: the attacker records `m₂`. -/
theorem subst_attack₂ :
    (waitProc (constVal msg₁) (constVal (Term.var vy₂))).substVar vy₂ (constVal msg₂)
      = attack₂ := by
  have h₃ : (vy₃ : var ()) ≠ vy₂ := by decide
  have hs₃ : (⟨(), vy₃⟩ : Sigma var) ≠ ⟨(), vy₂⟩ := by decide
  simp [attack₂, waitProc, listenProc, Proc.substVar, h₃, hs₃]

/-- Creating the name: the revealed value becomes the key or that name. -/
theorem diffVal_substVar : diffVal.substVar vx (constVal (nmT 2)) = freshVal := by
  funext b
  cases b <;> simp [diffVal, freshVal, Val.substVar, constVal]

/-- Creating the name, at the level of the process. -/
theorem subst_proto₄ :
    (Proc.output chanVal diffVal .nil).substVar vx (constVal (nmT 2)) = proto₄ := by
  simp [proto₄, Proc.substVar, diffVal_substVar]

/-- The last communication: the attacker tests the revealed value. -/
theorem subst_attack₄ :
    (testProc (constVal msg₁) (constVal msg₂) (constVal (Term.var vy₃))).substVar vy₃
      freshVal = attack₄ := by
  simp [attack₄]

/-! ## The two configurations -/

/-- The restricted names of the protocol: the nonce and the shared key. -/
def protoNames : Finset sig.Op := {Op.nm 0, Op.nm 1}

/-- The name the protocol creates after the phase change. -/
def freshNm : sig.Op := Op.nm 2

@[simp] theorem procNames_protoProc (t : Val sig var Unit ()) :
    procNames (protoProc t) = protoNames ∪ termNames (t ()) := by
  simp [protoProc, procNames, constVal, protoNames]

/-- `𝒦₁`: the protocol that reveals the shared key. -/
noncomputable def config₁ : PreConfig sig var Unit := configOf (protoProc (constVal key))

/-- `𝒦₂`: the protocol that reveals a fresh name instead. -/
noncomputable def config₂ : PreConfig sig var Unit :=
  configOf (protoProc (constVal (.var vx)))

/-- The only double configuration that could witness `𝒦₁ ≈diff 𝒦₂`. -/
def bigConfig : PreConfig sig var Bool := ⟨fun _ => protoNames, {protoProc diffVal}, 0⟩

/-- The attacker, as a public configuration. -/
def attackConfig : PreConfig sig var Unit := ⟨fun _ => ∅, {attackProc}, 0⟩

theorem config₁_eq :
    config₁ = ⟨fun _ => protoNames, {protoProc (constVal key)}, 0⟩ := by
  simp [config₁, configOf, protoNames, constVal]

theorem config₂_eq :
    config₂ = ⟨fun _ => protoNames, {protoProc (constVal (Term.var vx))}, 0⟩ := by
  simp [config₂, configOf, constVal]

theorem bigConfig_fst : bigConfig.fst = config₁ := by rw [config₁_eq]; rfl

theorem bigConfig_snd : bigConfig.snd = config₂ := by rw [config₂_eq]; rfl

@[simp] theorem varFinset_encT (a b : Term sig var ()) :
    (encT a b).varFinset = a.varFinset ∪ b.varFinset := by
  simp [encT, Term.varFinset_app, biUnion_fin_two, args₂]

@[simp] theorem varFinset_decT (a b : Term sig var ()) :
    (decT a b).varFinset = a.varFinset ∪ b.varFinset := by
  simp [decT, Term.varFinset_app, biUnion_fin_two, args₂]

@[simp] theorem varFinset_fT (a : Term sig var ()) : (fT a).varFinset = a.varFinset := by
  simp [fT, Term.varFinset_app, args₁]

@[simp] theorem varFinset_chanT : (chanT : Term sig var ()).varFinset = ∅ := by
  simp [chanT]

/-- The attacker is closed: it binds each of the three values it receives. -/
theorem attackProc_closed : (attackProc : Proc sig var ι).Closed := by
  refine ⟨fun _ => by simp [chanVal, constVal], fun _ => by simp [chanVal, constVal],
    fun _ => by simp [chanVal, constVal], fun i => ?_, fun i => ?_, trivial, trivial⟩
  · intro z hz
    simp only [constVal, Finset.mem_coe, varFinset_fT, varFinset_decT, Term.varFinset_var,
      Finset.mem_union, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp
  · intro z hz
    simp only [constVal, Finset.mem_coe, varFinset_decT, Term.varFinset_var,
      Finset.mem_union, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp

theorem attackConfig_allClosed : (attackConfig : PreConfig sig var Unit).AllClosed := by
  refine ⟨fun P hP => ?_, by simp [attackConfig]⟩
  obtain rfl := Multiset.mem_singleton.mp hP
  exact attackProc_closed

theorem attackConfig_public : attackConfig.Public where
  names _ := rfl
  running P hP := by
    obtain rfl := Multiset.mem_singleton.mp hP
    exact attackProc_public
  waiting P hP := absurd hP (by simp [attackConfig])

/-- The composition of the attacker with the double configuration, written out. -/
theorem comp_eq : (diag attackConfig).comp bigConfig
    = ⟨fun _ => protoNames, attackProc ::ₘ protoProc diffVal ::ₘ 0, 0⟩ := by
  simp [attackConfig, bigConfig, PreConfig.comp, PreConfig.map, attackProc_map]

/-! ## The attack -/

/-- The attacker's test diverges: it succeeds on the first component, where the revealed value
is the shared key, and fails on the second, where it is a name the attacker has never seen. -/
theorem div_test :
    Val.Div E (fun b => fT (decT ((constVal msg₁ : Val sig var Bool ()) b) (freshVal b)))
      (fun b => decT ((constVal msg₂ : Val sig var Bool ()) b) (freshVal b)) :=
  ⟨fun heq => not_conv_test_name (i := 2) (by decide) (heq false),
    fun hne => hne true conv_test_key⟩

/-- **The attack of `ex:handshake_guessing`.** The attacker records the two messages of the session;
after the phase change it receives the revealed value and tests `f(dec(m₁,y)) = dec(m₂,y)`. The test
succeeds on the component that reveals the key and fails on the one that reveals a fresh name, so
the double configuration diverges. -/
theorem divergesStar_attack : DivergesStar E ((diag attackConfig).comp bigConfig) := by
  rw [comp_eq]
  set N : Bool → Finset sig.Op := fun _ => protoNames with hN
  have h₁ : Transition E ⟨N, attackProc ::ₘ protoProc diffVal ::ₘ 0, 0⟩
      ⟨N, attack₁ ::ₘ proto₁ ::ₘ 0, 0⟩ := by
    rw [← subst_attack₁]; exact Transition.comm eqv_chan
  have h₂ : Transition E ⟨N, attack₁ ::ₘ proto₁ ::ₘ 0, 0⟩
      ⟨N, attack₂ ::ₘ proto₂ ::ₘ 0, 0⟩ := by
    rw [← subst_attack₂]; exact Transition.comm eqv_chan
  have h₃ : Transition E ⟨N, attack₂ ::ₘ proto₂ ::ₘ 0, 0⟩ ⟨N, proto₂ ::ₘ 0, attack₃ ::ₘ 0⟩ :=
    Transition.wait
  have h₄ : Transition E ⟨N, proto₂ ::ₘ 0, attack₃ ::ₘ 0⟩
      ⟨N, Proc.nil ::ₘ protoWait ::ₘ 0, attack₃ ::ₘ 0⟩ := Transition.par
  have h₅ : Transition E ⟨N, Proc.nil ::ₘ protoWait ::ₘ 0, attack₃ ::ₘ 0⟩
      ⟨N, protoWait ::ₘ 0, attack₃ ::ₘ 0⟩ := Transition.nil
  have h₆ : Transition E ⟨N, protoWait ::ₘ 0, attack₃ ::ₘ 0⟩
      ⟨N, 0, proto₃ ::ₘ attack₃ ::ₘ 0⟩ := Transition.wait
  have h₇ : Transition E ⟨N, 0, proto₃ ::ₘ attack₃ ::ₘ 0⟩ ⟨N, proto₃ ::ₘ attack₃ ::ₘ 0, 0⟩ :=
    Transition.next (by simp)
  have hfresh : ∀ i, freshNm ∉ N i := by intro i; simp [hN, protoNames, freshNm]
  have h₈ : Transition E ⟨N, proto₃ ::ₘ attack₃ ::ₘ 0, 0⟩
      ⟨fun i => insert freshNm (N i), attack₃ ::ₘ proto₄ ::ₘ 0, 0⟩ := by
    rw [show (attack₃ ::ₘ proto₄ ::ₘ 0 : Multiset (Proc sig var Bool))
        = proto₄ ::ₘ attack₃ ::ₘ 0 from Multiset.cons_swap _ _ _, ← subst_proto₄]
    exact Transition.new (nm_isNm 2) rfl hfresh
  have h₉ : Transition E ⟨fun i => insert freshNm (N i), attack₃ ::ₘ proto₄ ::ₘ 0, 0⟩
      ⟨fun i => insert freshNm (N i), attack₄ ::ₘ Proc.nil ::ₘ 0, 0⟩ := by
    rw [← subst_attack₄]; exact Transition.comm eqv_chan
  exact ⟨_, .head h₁ (.head h₂ (.head h₃ (.head h₄ (.head h₅ (.head h₆
    (.head h₇ (.head h₈ (.head h₉ .refl)))))))), Diverges.test div_test⟩

/-- **`ex:handshake_guessing`.** The two configurations of the dictionary attack are not
diff-equivalent.

A diff-equivalence between two configurations running a single process has only one possible
witness (`PreConfig.eq_of_proj_singleton`), namely the bi-process pairing the two, and that one
diverges under the attacker of `divergesStar_attack`. -/
theorem not_diffEquiv_config : ¬ DiffEquiv E config₁ config₂ := by
  rintro ⟨K, -, hnd, hfst, hsnd⟩
  have hrun : K.running.map Proc.fst = {protoProc (constVal key)} :=
    congrArg PreConfig.running hfst
  have hwait : K.waiting.map Proc.fst = 0 := congrArg PreConfig.waiting hfst
  have hwait0 : K.waiting = 0 := Multiset.map_eq_zero.mp hwait
  rw [← Multiset.cons_zero] at hrun
  obtain ⟨X, rest, hKrun, -, hrest⟩ := exists_cons_of_map_eq_cons hrun
  obtain rfl : rest = 0 := Multiset.map_eq_zero.mp hrest
  have hK : K = bigConfig :=
    PreConfig.eq_of_proj_singleton (X := X) (X' := protoProc diffVal) hKrun rfl hwait0
      (hfst.trans bigConfig_fst.symm) (hsnd.trans bigConfig_snd.symm)
  subst hK
  exact hnd attackConfig attackConfig_public attackConfig_allClosed divergesStar_attack

/-- **`ex:handshake_guessing`**, as the failure of the property of `def:att_dict`: the shared key of
the Handshake protocol is *not* hidden off-line from the point where one session has finished. The
context is the session that publishes `m₁` and `m₂`, the observation point is `0`, and the secret is
the key. -/
theorem not_hiddenOffline :
    ¬ HiddenOffline (DiffEquiv E) (c := Op.chan) rfl dictCtx .nil (constVal key) vx :=
  not_diffEquiv_config

end Processes

end Handshake

end Specification
