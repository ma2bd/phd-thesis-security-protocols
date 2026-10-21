import Compute.Search
import Preliminaires.FreeSymbols

/-!
# The tool's signature

§3.1.1 makes one standing assumption about the signature that the rest of the specification does not
use and that §4.1 *spends*: there are **infinitely many free public constants of each sort**.
`prop:syst_resolus`(1) builds a resolved system's solution out of them — a fresh one per unresolved
variable — so "resolved" means "satisfiable" only at a signature that has them.

§3.6's handshake signature does not: its public symbols are `enc`, `dec`, `f` and the channel `c`,
of which only `c` is a constant, and its names are private. It is the right signature for the
specification's own examples and for every pin that only asks whether something *computes*; it is
the wrong one for a tool whose verdict is about satisfiability. So the tool has its own, which is
the handshake's together with a countable supply of public constants — and the assumption is a
**theorem** here (`freeConstsInfinite_sig`), given only that the input's rewrite rules do not
mention those constants, which is a condition on the input that the parser can see.

**And the input declares its own symbols**, without the signature depending on it. `Tool/Parse.lean`
used to say that a signature parser would make the `Signature` value a function of the input and
every instance the procedure needs with it; that is true, and it is also unnecessary. What the
procedure asks of the symbols is a `Kinds` instance, `DecidableEq` and `DecidablePred Kinds.Pub` —
it *tests* whether a symbol it is given is public (`headNotPub`, `Compute/Steps.lean`) and never
**enumerates** the public symbols — so the signature need not be small, only big enough to hold
whatever the input declares. `Op` already was: `nm` and `pc` make it infinite. So the three function
symbols `enc`, `dec`, `fn` become one constructor `user name ar pub` carrying a symbol's name, its
arity and whether it is public, the signature stays this one fixed value, and a declaration in the
input is read by the *parser* into the symbols it builds terms with. The one wart is that the arity
sits inside the symbol, so `user "f" 1 true` and `user "f" 2 true` are two symbols with one name;
the parser's declaration table is what makes that unobservable, by fixing one arity per name
(`Tool.Decl`, `Tool.scanDecls`).

**And nothing is predeclared.** The two infinite supplies are, because they cannot be written down
one declaration at a time and the specification demands them: the names `nm`, which
`Kinds.nm_infinite` asks for, and the free public constants `pc`, which are §3.1.1's standing
assumption and the subject of `freeConstsInfinite_sig` below. Every *function* symbol an input uses
it declares, §3.6's `enc`, `dec` and `f` included — the tool is not about one signature, and a
symbol that appears without a declaration is more likely a typo than an intention.
-/

namespace Tool

open Preliminaires Specification

/-- The tool's symbols: whatever the input declares, the names, and a countable supply of public
constants. -/
inductive Op where
  | /-- **A declared function symbol**: its name as the input writes it, its arity, and whether it
    is public — ProVerif's `[private]` makes it not. Nothing is predeclared, so every symbol an
    input uses but the two infinite supplies below comes from a `fun` line (`Tool.Decl`). -/
    user (name : String) (ar : ℕ) (pub : Bool)
  | /-- The names, which are private, and of which there are infinitely many because
    `Kinds.nm_infinite` asks for them: not declared, but given. -/
    nm (i : ℕ)
  | /-- The free public constants §3.1.1 asks for, likewise given rather than declared — they are
    the one thing on this signature that an input cannot write down for itself. -/
    pc (i : ℕ)
  deriving DecidableEq

/-- One sort, as in §3.1.1: channels are messages too. -/
@[reducible] def sig : Signature where
  Srt := Unit
  Op := Op
  arity
    | .user _ ar _ => ar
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

/-- The names are private and the public constants public; a declared symbol is whichever its
declaration said, so that ProVerif's `[private]` means what it means there. -/
def IsPub : Op → Prop
  | .user _ _ p => p = true
  | .nm _ => False
  | .pc _ => True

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
  | .user _ _ p => if h : p = true then isTrue h else isFalse h
  | .nm _ => isFalse (by simp [Kinds.Pub, IsPub])
  | .pc _ => isTrue trivial


/-! ## Terms, as the input writes them -/

/-- **A declared symbol applied to its arguments.** The arity is read off the argument list, so
`sig.arity` is right by construction and the parser's only job is to check that list against the
declaration (`Tool.parseArgs`). -/
def userT (name : String) (pub : Bool) (ts : List (Term sig var ())) : Term sig var () :=
  .app (Op.user name ts.length pub) rfl fun i => ts[(i : ℕ)]


/-- The name `nᵢ`. -/
def nmT (i : ℕ) : Term sig var () := constTerm (f := Op.nm i) rfl rfl

/-- The public constant `pᵢ`. -/
def pcT (i : ℕ) : Term sig var () := constTerm (f := Op.pc i) rfl rfl

/-- **Whether the rules mention none of §3.1.1's public constants**, which is exactly what
`freeConstsInfinite_sig` below asks of them: §4.1.1's construction invents those constants for the
variables a derivation leaves unconstrained, and they have to be free for the theory, which they
are as soon as no rule names them. The chapter asks it of every index at once, which is not a
decidable statement as written; the test goes the other way round, one pass over the finitely many
symbols each rule actually mentions, with `Op.isPc` the decidable image of "is some `pc i`". Every
theorem of the tool that needs §3.1.1's assumption takes *this* as its hypothesis and spends it
through `noPc_of_test`. -/
def Op.isPc : Op → Bool
  | .pc _ => true
  | _ => false

/-- And `Op.isPc` says what it is meant to: a symbol it rejects is no `pc i`. -/
theorem ne_pc_of_isPc_eq_false {f : Op} (h : f.isPc = false) : ∀ i : ℕ, f ≠ Op.pc i := by
  intro i hc
  rw [hc] at h
  exact absurd h (by simp [Op.isPc])

/-- **The test**: no rule mentions one of §3.1.1's free public constants. One pass over the
finitely many symbols each rule actually carries — the chapter's own predicate quantifies over
every index at once and is not decidable as written. -/
def noPcTest (R₀ : List (Rule sig var)) : Bool :=
  R₀.all fun p =>
    decide (∀ f ∈ Procedure.opFinset p.2.1 ∪ Procedure.opFinset p.2.2, Op.isPc f = false)

/-- **And a positive answer is the chapter's condition**, in the quantified form §4.1.1's
construction asks for: this is what `freeConstsInfinite_sig` is spent through, so that the free
constants the construction invents are free for the theory. -/
theorem noPc_of_test {R₀ : List (Rule sig var)} (h : noPcTest R₀ = true) :
    ∀ p ∈ R₀, ∀ i : ℕ, ¬ Occurs (Op.pc i) p.lhs ∧ ¬ Occurs (Op.pc i) p.rhs := by
  intro p hp i
  have h := List.all_eq_true.mp h p hp
  rw [decide_eq_true_eq] at h
  refine ⟨fun hocc => ?_, fun hocc => ?_⟩
  · refine ne_pc_of_isPc_eq_false (h _ (Finset.mem_union_left _ ?_)) i rfl
    exact (Procedure.mem_opFinset (S := sig) (α := var)).mpr hocc
  · refine ne_pc_of_isPc_eq_false (h _ (Finset.mem_union_right _ ?_)) i rfl
    exact (Procedure.mem_opFinset (S := sig) (α := var)).mpr hocc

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
