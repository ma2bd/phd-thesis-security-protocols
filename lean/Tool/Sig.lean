import Compute.Search
import Preliminaires.FreeSymbols

/-!
# The tool's signature

§3.1.1 makes one standing assumption about the signature that the rest of the specification does
not use and that §4.1 *spends*: there are **infinitely many free public constants of each sort**.
Proposition 4.5(1) builds a resolved system's solution out of them — a fresh one per unresolved
variable — so "resolved" means "satisfiable" only at a signature that has them.

§3.6's handshake signature does not: its public symbols are `enc`, `dec`, `f` and the channel `c`,
of which only `c` is a constant, and its names are private. It is the right signature for the
specification's own examples and for every pin that only asks whether something *computes*; it is
the wrong one for a tool whose verdict is about satisfiability. So the tool has its own, which is
the handshake's together with a countable supply of public constants — and the assumption is a
**theorem** here (`freeConstsInfinite_tsig`), given only that the input's rewrite rules do not
mention those constants, which is a condition on the input that the parser can see.
-/

namespace Tool

open Preliminaires Specification

/-- The tool's symbols: the handshake's, the names, and a countable supply of public constants. -/
inductive Op where
  | /-- Symmetric encryption. -/
    enc
  | /-- Decryption. -/
    dec
  | /-- A unary function. -/
    fn
  | /-- The names, which are private. -/
    nm (i : ℕ)
  | /-- The free public constants §3.1.1 asks for. -/
    pc (i : ℕ)
  deriving DecidableEq

/-- One sort, as in §3.1.1: channels are messages too. -/
@[reducible] def sig : Signature where
  Srt := Unit
  Op := Op
  arity
    | .enc => 2
    | .dec => 2
    | .fn => 1
    | .nm _ => 0
    | .pc _ => 0
  argSort _ _ := ()
  resSort _ := ()
  cst _ := Op.pc 0
  cst_arity _ := rfl
  cst_sort _ := rfl

/-- The variables: countably many of the single sort. -/
abbrev var : sig.Srt → Type := fun _ => ℕ

instance : DecidableEq sig.Srt := inferInstanceAs (DecidableEq Unit)
instance : DecidableEq sig.Op := inferInstanceAs (DecidableEq Op)
instance (τ : sig.Srt) : DecidableEq (var τ) := inferInstanceAs (DecidableEq ℕ)
instance : DecidableEq (Sigma var) := inferInstance
instance : Subsingleton sig.Srt := inferInstanceAs (Subsingleton Unit)

/-- A name. -/
def IsNm : Op → Prop
  | .nm _ => True
  | _ => False

/-- Everything but the names is public — the public constants included, which is the point. -/
def IsPub : Op → Prop
  | .nm _ => False
  | _ => True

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

instance decidablePub : DecidablePred (Kinds.Pub (S := sig)) := fun f =>
  match f with
  | .nm _ => isFalse (by simp [Kinds.Pub, IsPub])
  | .enc => isTrue trivial
  | .dec => isTrue trivial
  | .fn => isTrue trivial
  | .pc _ => isTrue trivial


/-! ## Terms, as the input writes them -/

/-- A vector of two arguments. -/
def args₂ {f : Op} (a b : Term sig var ()) :
    (i : Fin (sig.arity f)) → Term sig var (sig.argSort f i) :=
  fun i => if (i : ℕ) = 0 then a else b

/-- And of one. -/
def args₁ {f : Op} (a : Term sig var ()) :
    (i : Fin (sig.arity f)) → Term sig var (sig.argSort f i) := fun _ => a

/-- `enc(a,b)`. -/
def encT (a b : Term sig var ()) : Term sig var () := .app .enc rfl (args₂ a b)

/-- `dec(a,b)`. -/
def decT (a b : Term sig var ()) : Term sig var () := .app .dec rfl (args₂ a b)

/-- `f(a)`. -/
def fT (a : Term sig var ()) : Term sig var () := .app .fn rfl (args₁ a)

/-- The name `nᵢ`. -/
def nmT (i : ℕ) : Term sig var () := constTerm (f := Op.nm i) rfl rfl

/-- The public constant `pᵢ`. -/
def pcT (i : ℕ) : Term sig var () := constTerm (f := Op.pc i) rfl rfl

/-! ## §3.1.1's standing assumption, proved

A public constant the rules do not mention is free for them (`freeSyn_of_not_occurs`), and there
are infinitely many of them, so the assumption holds at this signature for any theory over the
other symbols.
-/

/-- **The tool's signature has infinitely many free public constants of each sort** — given that
the theory does not mention them, which is where the input comes in. -/
theorem freeConstsInfinite_sig {E : Rules sig var}
    (hE : ∀ p ∈ E, ∀ i : ℕ, ¬ Occurs (Op.pc i) p.lhs ∧ ¬ Occurs (Op.pc i) p.rhs) :
    FreeConstsInfinite E := by
  intro τ
  refine Infinite.of_injective
    (fun i : ℕ => (⟨.pc i, trivial, rfl, Subsingleton.elim _ _, ?_⟩ :
      {f : sig.Op // Kinds.Pub f ∧ sig.arity f = 0 ∧ sig.resSort f = τ ∧ FreeSem E f})) ?_
  · exact freeSem_of_freeSyn (freeSyn_of_not_occurs fun p hp => hE p hp i)
  · intro i j hij
    simpa using congrArg Subtype.val hij

end Tool
