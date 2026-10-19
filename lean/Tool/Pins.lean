import Tool.Main

/-!
# The tool's pins

Seven of the fifteen examples of `examples/`, run at compile time. `Compute/Smoke.lean` pins that
the *instances* compute; these pin that the **procedure answers**, and they are the regression test
for every layer at once: the parser and its declarations, the ten enumerators, the unifier, the
equality oracle, the search's phase structure and §4.1.1's construction all have to work for a
verdict to come out right.

Eight are **not** pinned, and for the same reason: `examples/decrypt.txt` and
`examples/declared-key.txt` are the two that need `Context-1` for a *positive* verdict, and the
three `examples/equiv*.txt`, the two `examples/handshake*.txt` and `examples/guessing.txt` (the
thesis' own dictionary attack) ask the **S-equivalence** question,
which runs the search and then the canonical solution and the oracle at every leaf it reaches.
Five of the seven answer in under a second *compiled* — the leaf test runs **inside** the search's
recursion, so the search stops at the first leaf that fails it (`inclFind?`) and a distinguishable
pair costs only the leaves up to that one. What the other two cost is the search's **branching**,
measured: a phase multiplies the systems reached by between 6 and 150 — on
`examples/equiv-decrypt.txt` the levels are 1, 55, 8560 — so one more phase is one more factor;
`examples/handshake.txt` takes 50 s and `examples/guessing.txt` 126 s, both reaching their
distinguisher after two `Context-1` phases. `#eval` interprets on top of that, so pinning them is
out of the question. They are run from the command line.
-/

namespace Tool

-- **An initial system, as the thesis writes one**: `Constrain` solves the equality and
-- `Project` meets the constraint with the frame's own parameter.
/-- info: "satisfiable — the system is well formed and has a solution (Tool.sol_of_decideTool, assuming only that ℛ is confluent and that its rules mention no symbol free for the theory), and a standard derivation from its encoding reaches this resolved system:\n  pub   w0\n  know  w0 ▷ n1\n  σ     X5 ↦ w0\n  norm  n1 ∈ 𝒩\n  σ     x1 ↦ n1\nwith this solution (prop:syst_resolus(1), Tool.canonSol_spec_decideTool):\n  X5 ↦ w0\n  x1 ↦ n1" -/
#guard_msgs in
#eval match parseProblem "pub w0 n1\nded x1\neq x1 n1" with
  | .error e => e
  | .ok p => verdict p

-- **Two constraints and an equality whose values unify**: one `Constrain` step, and the two
-- constraints it leaves are met out of the frame.
/-- info: "satisfiable — the system is well formed and has a solution (Tool.sol_of_decideTool, assuming only that ℛ is confluent and that its rules mention no symbol free for the theory), and a standard derivation from its encoding reaches this resolved system:\n  pub   w0\n  know  w0 ▷ n1\n  pub   w1\n  know  w1 ▷ n2\n  σ     X6 ↦ w1\n  σ     X7 ↦ w0\n  norm  enc(n2,n1) ∈ 𝒩\n  σ     x1 ↦ n1\n  σ     x0 ↦ n2\nwith this solution (prop:syst_resolus(1), Tool.canonSol_spec_decideTool):\n  X6 ↦ w1\n  X7 ↦ w0\n  x1 ↦ n1\n  x0 ↦ n2" -/
#guard_msgs in
#eval match parseProblem
    ("fun enc/2\npub w0 n1\npub w1 n2\n" ++
      "ded x0\nded x1\neq enc(x0,n1) enc(n2,x1)") with
  | .error e => e
  | .ok p => verdict p

-- **The encryption of two published names**: `Imitate` applies the public symbol and `Project`
-- meets the two constraints it leaves. The names `Imitate` mints come from the supply above the
-- reserved block (`Tool.reserved`), which is why they read `x9`, `X9` rather than `w7`, `x8`.
/-- info: "satisfiable — the system is well formed and has a solution (Tool.sol_of_decideTool, assuming only that ℛ is confluent and that its rules mention no symbol free for the theory), and a standard derivation from its encoding reaches this resolved system:\n  pub   w0\n  know  w0 ▷ n1\n  pub   w1\n  know  w1 ▷ n2\n  σ     x9 ↦ w0\n  σ     X9 ↦ w1\n  σ     X7 ↦ enc(w0,w1)\n  norm  enc(n1,n2) ∈ 𝒩\n  σ     x1 ↦ enc(n1,n2)\nwith this solution (prop:syst_resolus(1), Tool.canonSol_spec_decideTool):\n  x9 ↦ w0\n  X9 ↦ w1\n  X7 ↦ enc(w0,w1)\n  x1 ↦ enc(n1,n2)" -/
#guard_msgs in
#eval match parseProblem
    "fun enc/2\npub w0 n1\npub w1 n2\nded x1\neq x1 enc(n1,n2)" with
  | .error e => e
  | .ok p => verdict p

-- **A free public constant**, which the attacker can always build: `Imitate` alone, with no rule
-- of the frame — and this is what §4.1.1's construction spends.
/-- info: "satisfiable — the system is well formed and has a solution (Tool.sol_of_decideTool, assuming only that ℛ is confluent and that its rules mention no symbol free for the theory), and a standard derivation from its encoding reaches this resolved system:\n  σ     X5 ↦ p7\n  norm  p7 ∈ 𝒩\n  σ     x1 ↦ p7\nwith this solution (prop:syst_resolus(1), Tool.canonSol_spec_decideTool):\n  X5 ↦ p7\n  x1 ↦ p7" -/
#guard_msgs in
#eval match parseProblem "ded x1\neq x1 p7" with
  | .error e => e
  | .ok p => verdict p

-- **A name the frame never publishes**: the decision follows every standard derivation to its end
-- and answers that there is none — the one verdict the bounded search could never give.
/-- info: "unsatisfiable — the system is well formed and has no solution (Tool.not_sol_of_decideTool_unsat): every standard derivation from its encoding was followed to its end or pruned by the stopping condition, whose completeness is lem:comp_std at the search (Compute.decideSys_unsat), and none reaches a resolved system" -/
#guard_msgs in
#eval match parseProblem "pub w0 n1\nded x1\neq x1 n2" with
  | .error e => e
  | .ok p => verdict p

-- **A third name, with a ciphertext and its key published**: `Context-1` learns to decrypt, a
-- second `Context-1` would add the decryption rule again, and clause (3) of the thesis' standard
-- derivations discards the copy first — the phase is pruned at the cut (`policyPrune`). Every
-- derivation ends or is pruned: unsatisfiable.
/-- info: "unsatisfiable — the system is well formed and has no solution (Tool.not_sol_of_decideTool_unsat): every standard derivation from its encoding was followed to its end or pruned by the stopping condition, whose completeness is lem:comp_std at the search (Compute.decideSys_unsat), and none reaches a resolved system" -/
#guard_msgs in
#eval match parseProblem
    ("fun enc/2\nfun dec/2\nrule dec(enc(x0,x1),x1) x0\n" ++
      "pub w0 enc(n1,n2)\npub w1 n2\nded x2\neq x2 n3") with
  | .error e => e
  | .ok p => verdict p

-- **And a signature §3.6 does not have**, which is `examples/declared.txt`: asymmetric encryption.
-- `adec` needs the secret key and the frame publishes only the public one, so no derivation meets
-- the constraint — and what is pinned here is that an arity the tool has no constructor for reaches
-- the verdict: the parser builds `Op.user` symbols of whatever arities the `fun` lines gave, the
-- enumerators decompose them, and the search terminates over them. Every pin above declares its
-- symbols the same way, nothing being predeclared.
/-- info: "unsatisfiable — the system is well formed and has no solution (Tool.not_sol_of_decideTool_unsat): every standard derivation from its encoding was followed to its end or pruned by the stopping condition, whose completeness is lem:comp_std at the search (Compute.decideSys_unsat), and none reaches a resolved system" -/
#guard_msgs in
#eval match parseProblem
    ("fun pk/1\nfun aenc/2\nfun adec/2\nrule adec(aenc(x0,pk(x1)),x1) x0\n" ++
      "pub w0 pk(n1)\npub w1 aenc(n2,pk(n1))\nded x3\neq x3 n2") with
  | .error e => e
  | .ok p => verdict p

/-! ## And the two directions, pinned

The verdict's two claims are what the tool is for, and what must not quietly grow a hypothesis:
`sol_of_searchFirst` says a positive answer means the system the user wrote has a solution, and
`exists_searchFirst_of_sol` says a system with a solution gets a positive answer. The second is the
one worth guarding here — it asks for **nothing beyond the chapter's own conditions on `ℛ`** (the
subterm property and confluence, termination following from the former; the two conditions on the
rules' shape — no rule whose left side is a variable, no rule inventing a variable — are no longer
assumed, both being consequences of the subterm property), the input's well-formedness, and the
solution. Any assumption added back to it breaks this pin.
-/

/--
info: @exists_searchFirst_of_sol : ∀ {Γ₀ : Specification.CSystem sig var Unit} {R₀ : List
(Preliminaires.Rule sig var)} (hsub : Preliminaires.SubtermProperty (Compute.RuleList.toRules
R₀)), Preliminaires.Confluent (Compute.RuleList.toRules R₀) → Specification.SysWF Γ₀ → (∃ θ,
Specification.Sol (Compute.RuleList.toRules R₀) Γ₀ θ) → ∃ depth phases Λ, Compute.searchFirst?
depth phases R₀ R₀ hsub (Procedure.ofCSystemW (Wof Γ₀) Γ₀) = some Λ
-/
#guard_msgs (whitespace := lax) in
#check @exists_searchFirst_of_sol

/-! ## And the decision's negative verdict, pinned

`not_sol_of_decideTool_unsat` is the claim the bounded search could never make: `unsat` means the
system the user wrote has **no** solution. It asks the same of `ℛ` as `exists_searchFirst_of_sol`
does — **confluence, and nothing else**, the subterm property and well-formedness being the two
tests the verdict comes after and the rules' shape following from the first of them. Any assumption
added back to it breaks this pin. -/

/--
info: @not_sol_of_decideTool_unsat : ∀ {R₀ : List (Preliminaires.Rule sig var)} {Γ₀ :
Specification.CSystem sig var Unit} {hwf : sysWFTest Γ₀ = true} {hsub :
Compute.subtermPropertyTest R₀ = true}, Preliminaires.Confluent (Compute.RuleList.toRules R₀) →
decideTool R₀ Γ₀ hwf hsub = Compute.Verdict.unsat → ¬∃ θ, Specification.Sol
(Compute.RuleList.toRules R₀) Γ₀ θ
-/
#guard_msgs (whitespace := lax) in
#check @not_sol_of_decideTool_unsat

/-! ## And the S-equivalence mode's forward half, pinned

The point of `exists_xSol_not_sol_of_equivFind` is a *count*: `prop:syst_resolus`(2)'s forward half
has sixteen hypotheses and fifteen of them are discharged from the construction of the question, so
what the tool owes for a negative-inclusion verdict is **one** condition on the recipe the witness
puts on the `λ` side — a representative of the equation's `⋈`-class that the frame derives to a
normal value — whose *positional* half, legality where the test's constraint stands, is decided here
rather than assumed. This pin makes that count a fact about the code rather than a claim in prose:
any hypothesis added back to the statement breaks it.
-/

/--
info: @exists_xSol_not_sol_of_equivFind : ∀ {depth phases : ℕ} {E : List (Preliminaires.Rule sig
var)} {hsub : Preliminaires.SubtermProperty (Compute.RuleList.toRules E)} {Γ₀ Γ₂ :
Specification.CSystem sig var Unit} {Λ : Procedure.XSystem sig var Unit} {V : Set (Sigma var)}
{Zs : List (Sigma var)} {M N : Preliminaires.Term sig var ()} {n : ℕ}, n = max (maxVar Γ₀)
(maxVar Γ₂) → Preliminaires.Confluent (Compute.RuleList.toRules E) → (∀ p ∈ E, ∀ (f : sig.Op),
Preliminaires.Occurs f p.lhs ∨ Preliminaires.Occurs f p.rhs → ¬Preliminaires.FreeSem
(Compute.RuleList.toRules E) f) → Specification.SysWF Γ₀ → equivFind? depth phases E hsub Γ₀ Γ₂
= some (Λ, Zs, M, N) → ∀ (hk : kindsTest Λ = true) {A : Preliminaires.Term sig var ()} {v :
Specification.Val sig var Unit ()}, Procedure.XDed (Procedure.xFacts (canonSol Λ E hk).1
(canonSol Λ E hk).2 Λ) A v → (∀ (i : Unit), Preliminaires.Normal (Preliminaires.renClosureInj
(Compute.RuleList.toRules E)) (v i)) → Procedure.XRecipe Λ A → Procedure.XEqv
(Procedure.xSubstSo (Procedure.retestRc (canonSol Λ E hk).1 (testW n Γ₀ () (testFo n).1) (testW
n Γ₀ () (testFo n).2) A) Λ) (Preliminaires.Term.subst (closeOf Zs) (Preliminaires.Term.subst
(canonSol Λ E hk).1 M)) A → ∃ θ, Procedure.XSol (Compute.RuleList.toRules E)
(Preliminaires.renClosureInj (Compute.RuleList.toRules E)) false V θ Λ ∧ ¬Specification.Sol
(Compute.RuleList.toRules E) (Γ₂ ++ Specification.sTest (testFo n).1 (testFo n).2)
(Procedure.csRead (testW n Γ₀) Γ₂ θ)
-/
#guard_msgs (whitespace := lax) in
#check @exists_xSol_not_sol_of_equivFind

/-! ## And with the witness' recipe decided, nothing about the witness is assumed

What that condition left is two statements about a term the tool has in hand — the frame derives the
recipe to a value in normal form (`dedNormTest?`), and the recipe is legal (`recipeTest`) — both
decidable at the system the tool printed. The positional half of the legality used to be a third; it
is now a theorem about what the search reaches (`xStdArity_of_stdStar_encodedTest`).

This pin is the consequence: on a run where the two tests answer yes, a positive answer of
`equivFind?` gives the refutation with **no** hypothesis beyond the chapter's own about `ℛ` —
confluence, the environment's rules mentioning nothing free for the theory — and the input's
well-formedness. Any hypothesis added back breaks this pin.
-/

/--
info: @exists_xSol_not_sol_of_equivFind_of_tests : ∀ {depth phases : ℕ} {E : List (Preliminaires.Rule
sig var)} {hsub : Preliminaires.SubtermProperty (Compute.RuleList.toRules E)} {Γ₀ Γ₂ :
Specification.CSystem sig var Unit} {Λ : Procedure.XSystem sig var Unit} {V : Set (Sigma var)}
{Zs : List (Sigma var)} {M N : Preliminaires.Term sig var ()} {n : ℕ}, n = max (maxVar Γ₀)
(maxVar Γ₂) → Preliminaires.Confluent (Compute.RuleList.toRules E) → (∀ p ∈ E, ∀ (f : sig.Op),
Preliminaires.Occurs f p.lhs ∨ Preliminaires.Occurs f p.rhs → ¬Preliminaires.FreeSem
(Compute.RuleList.toRules E) f) → Specification.SysWF Γ₀ → equivFind? depth phases E hsub Γ₀ Γ₂
= some (Λ, Zs, M, N) → ∀ (hk : kindsTest Λ = true), (dedNormTest? E Λ (canonSol Λ E hk).1
(canonSol Λ E hk).2 (Preliminaires.Term.subst (closeOf Zs) (Preliminaires.Term.subst (canonSol
Λ E hk).1 M))).isSome = true → recipeTest Λ (Preliminaires.Term.subst (closeOf Zs)
(Preliminaires.Term.subst (canonSol Λ E hk).1 M)) = true → ∃ θ, Procedure.XSol
(Compute.RuleList.toRules E) (Preliminaires.renClosureInj (Compute.RuleList.toRules E)) false V
θ Λ ∧ ¬Specification.Sol (Compute.RuleList.toRules E) (Γ₂ ++ Specification.sTest (testFo n).1
(testFo n).2) (Procedure.csRead (testW n Γ₀) Γ₂ θ)
-/
#guard_msgs (whitespace := lax) in
#check @exists_xSol_not_sol_of_equivFind_of_tests

/-! ## §4.6's first clause, pinned

The clause is proved twice over, and what the pins protect is that neither reading assumes anything
beyond what it names. The first is the **chapter's**, at any signature: a satisfiable initial system
has a solution whose assignment uses only the alphabet the clause allows and whose dag is bounded by
the explicit polynomial — the hypotheses are the chapter's own on `ℛ` (the subterm property,
confluence, left sides that are no variables, right sides' variables among the left sides', no free
symbol of the theory in the rules, a public constant per sort), the input's well-formedness and the
freshness of the second-order names, and the four arithmetic namings of `B`, `σ`, `P` and `Q`, each
dischargeable by `le_refl`. Nothing is assumed of the derivation: Proposition 4.30 at the
enumerators' data produces one, the size bound applies to the system it reaches, and §4.1.1's
construction there is the witness.

The second is the **tool's**, at its own signature, where the two tests the input must pass stand in
for the well-formedness and the subterm property. Any hypothesis added back to either breaks this
file.
-/

/--
info: @Compute.exists_small_sol_of_sol_enum : ∀ {S : Preliminaires.Signature} {α : S.Srt → Type}
{ι : Type} [inst : Specification.Kinds S] [inst_1 : DecidableEq (Sigma α)] [Compute.Fresh S α]
[Inhabited ι] [Nonempty ι] [Subsingleton ι] [∀ (τ : S.Srt), Infinite (α τ)] {E :
Preliminaires.Rules S α} {R₀ : Compute.RuleList S α} [Nonempty S.Srt] (i₀ : ι) {W : (τ : S.Srt) →
α τ → α τ} {Γ₀ : Specification.CSystem S α ι} {θ : Preliminaires.Subst S α α} {B σ P Q : ℕ},
Specification.FreeConstsInfinite E → (∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset) →
Preliminaires.SubtermProperty R₀.toRules → (∀ p ∈ R₀.toRules, Preliminaires.Conv E p.lhs p.rhs) →
(∀ p ∈ E, Preliminaires.Conv R₀.toRules p.lhs p.rhs) → Preliminaires.Confluent R₀.toRules → (∀ (υ
: S.Srt) (l' r' : Preliminaires.Term S α υ), ⟨υ, (l', r')⟩ ∈ R₀.toRules → ∀ (y : α υ), l' ≠
Preliminaires.Term.var y) → (∀ p ∈ R₀.toRules, ∀ (f : S.Op), Preliminaires.Occurs f p.lhs ∨
Preliminaires.Occurs f p.rhs → ¬Preliminaires.FreeSem E f) → (∀ (υ : S.Srt), Specification.PubTerm
(Specification.cstTerm S α υ)) → Procedure.WFresh W Γ₀ → Specification.SysWF Γ₀ →
Specification.Sol E Γ₀ θ → ((Procedure.xStRules R₀.toRules).ncard + 2 * Procedure.xNarr R₀.toRules
(Procedure.ofCSystemW W Γ₀) i₀) * (Procedure.nPars (Procedure.ofCSystemW W Γ₀) + 1) ≤ B →
Procedure.xNarr R₀.toRules (Procedure.ofCSystemW W Γ₀) i₀ + Procedure.cCount (Procedure.ofCSystemW
W Γ₀) + Procedure.xLevelSum R₀.toRules (Procedure.ofCSystemW W Γ₀) + Procedure.xNarr R₀.toRules
(Procedure.ofCSystemW W Γ₀) i₀ * B ≤ σ → (Procedure.xKnowSize (Procedure.ofCSystemW W Γ₀) + σ + 1)
* (Procedure.xStRules R₀.toRules).ncard ≤ P → Procedure.xNres (Procedure.ofCSystemW W Γ₀) + ((σ +
1) * P + σ) * (Procedure.xStRules R₀.toRules).ncard + (Procedure.xStRules R₀.toRules).ncard ≤ Q →
∃ rc lv, Procedure.RcOk rc (Procedure.ofCSystem Γ₀) ∧ Procedure.XSatBy E
(Preliminaires.renClosureInj R₀.toRules) true rc lv (Procedure.ofCSystem Γ₀) ∧ (∀ (f : S.Op), (∃ τ
x i, Preliminaires.Occurs f (lv τ x i)) → Procedure.xValOccursOp f (Procedure.ofCSystem Γ₀) ∨ (∃
rule ∈ R₀.toRules, Preliminaires.Occurs f rule.lhs ∨ Preliminaires.Occurs f rule.rhs) ∨
Specification.Kinds.Pub f ∧ S.arity f = 0) ∧ ∀ (V : Set (Sigma α)), V.Finite → (Procedure.xLvSt lv
V i₀).ncard ≤ (Procedure.xStSys (Procedure.ofCSystemW W Γ₀) i₀).ncard + (Procedure.xNarr
R₀.toRules (Procedure.ofCSystemW W Γ₀) i₀ + ((σ + 1) * (P + Q + P * (Procedure.xStRules
R₀.toRules).ncard) + σ)) * (Procedure.xStRules R₀.toRules).ncard + V.ncard
-/
#guard_msgs (whitespace := lax) in
#check @Compute.exists_small_sol_of_sol_enum

/--
info: @exists_small_sol_of_sol : ∀ {R₀ : List (Preliminaires.Rule sig var)} {Γ₀ :
Specification.CSystem sig var Unit} {hwf : sysWFTest Γ₀ = true} {hsub :
Compute.subtermPropertyTest R₀ = true} {B σ P Q : ℕ}, Preliminaires.Confluent
(Compute.RuleList.toRules R₀) → noPcTest R₀ = true → (∀ p ∈ R₀, ∀ (f : sig.Op),
Preliminaires.Occurs f p.lhs ∨ Preliminaires.Occurs f p.rhs → ¬Preliminaires.FreeSem
(Compute.RuleList.toRules R₀) f) → (∃ θ, Specification.Sol (Compute.RuleList.toRules R₀) Γ₀ θ) →
((Procedure.xStRules (Compute.RuleList.toRules R₀)).ncard + 2 * Procedure.xNarr
(Compute.RuleList.toRules R₀) (Procedure.ofCSystemW (Wof Γ₀) Γ₀) default) * (Procedure.nPars
(Procedure.ofCSystemW (Wof Γ₀) Γ₀) + 1) ≤ B → Procedure.xNarr (Compute.RuleList.toRules R₀)
(Procedure.ofCSystemW (Wof Γ₀) Γ₀) default + Procedure.cCount (Procedure.ofCSystemW (Wof Γ₀) Γ₀) +
Procedure.xLevelSum (Compute.RuleList.toRules R₀) (Procedure.ofCSystemW (Wof Γ₀) Γ₀) +
Procedure.xNarr (Compute.RuleList.toRules R₀) (Procedure.ofCSystemW (Wof Γ₀) Γ₀) default * B ≤ σ →
(Procedure.xKnowSize (Procedure.ofCSystemW (Wof Γ₀) Γ₀) + σ + 1) * (Procedure.xStRules
(Compute.RuleList.toRules R₀)).ncard ≤ P → Procedure.xNres (Procedure.ofCSystemW (Wof Γ₀) Γ₀) +
((σ + 1) * P + σ) * (Procedure.xStRules (Compute.RuleList.toRules R₀)).ncard + (Procedure.xStRules
(Compute.RuleList.toRules R₀)).ncard ≤ Q → ∃ rc lv, Procedure.RcOk rc (Procedure.ofCSystem Γ₀) ∧
Procedure.XSatBy (Compute.RuleList.toRules R₀) (Preliminaires.renClosureInj
(Compute.RuleList.toRules R₀)) true rc lv (Procedure.ofCSystem Γ₀) ∧ (∀ (f : sig.Op), (∃ τ x i,
Preliminaires.Occurs f (lv τ x i)) → Procedure.xValOccursOp f (Procedure.ofCSystem Γ₀) ∨ (∃ rule ∈
Compute.RuleList.toRules R₀, Preliminaires.Occurs f rule.lhs ∨ Preliminaires.Occurs f rule.rhs) ∨
Specification.Kinds.Pub f ∧ sig.arity f = 0) ∧ ∀ (V : Set (Sigma var)), V.Finite →
(Procedure.xLvSt lv V default).ncard ≤ (Procedure.xStSys (Procedure.ofCSystemW (Wof Γ₀) Γ₀)
default).ncard + (Procedure.xNarr (Compute.RuleList.toRules R₀) (Procedure.ofCSystemW (Wof Γ₀) Γ₀)
default + ((σ + 1) * (P + Q + P * (Procedure.xStRules (Compute.RuleList.toRules R₀)).ncard) + σ))
* (Procedure.xStRules (Compute.RuleList.toRules R₀)).ncard + V.ncard
-/
#guard_msgs (whitespace := lax) in
#check @exists_small_sol_of_sol

/-! ### And with the polynomial given

The four arithmetic hypotheses are what stood between the clause above and `prop:resume`(1) as the
thesis states it — "la taille DAG de `λ|var¹(Σ)` est bornée par un polynôme en `|Σ|` (ne dépendant
que de `ℛ`)". They are now discharged from the size of the input, so the statement names one
polynomial and no quantity of the measure. This pin is what keeps it that way.
-/

/--
info: @exists_small_sol_of_sol_poly : ∀ {R₀ : List (Preliminaires.Rule sig var)} {Γ₀ :
Specification.CSystem sig var Unit} {hwf : sysWFTest Γ₀ = true} {hsub :
Compute.subtermPropertyTest R₀ = true}, Preliminaires.Confluent (Compute.RuleList.toRules R₀) →
noPcTest R₀ = true → (∀ p ∈ R₀, ∀ (f : sig.Op), Preliminaires.Occurs f p.lhs ∨
Preliminaires.Occurs f p.rhs → ¬Preliminaires.FreeSem (Compute.RuleList.toRules R₀) f) → (∃ θ,
Specification.Sol (Compute.RuleList.toRules R₀) Γ₀ θ) → ∃ rc lv, Procedure.RcOk rc
(Procedure.ofCSystem Γ₀) ∧ Procedure.XSatBy (Compute.RuleList.toRules R₀)
(Preliminaires.renClosureInj (Compute.RuleList.toRules R₀)) true rc lv (Procedure.ofCSystem Γ₀) ∧
(∀ (f : sig.Op), (∃ τ x i, Preliminaires.Occurs f (lv τ x i)) → Procedure.xValOccursOp f
(Procedure.ofCSystem Γ₀) ∨ (∃ rule ∈ Compute.RuleList.toRules R₀, Preliminaires.Occurs f rule.lhs
∨ Preliminaires.Occurs f rule.rhs) ∨ Specification.Kinds.Pub f ∧ sig.arity f = 0) ∧ ∀ (V : Set
(Sigma var)), V.Finite → (Procedure.xLvSt lv V default).ncard ≤ Procedure.resumeBound (2 *
Procedure.cSize Γ₀) (Procedure.xStRules (Compute.RuleList.toRules R₀)).ncard + V.ncard
-/
#guard_msgs (whitespace := lax) in
#check @exists_small_sol_of_sol_poly

/-! ## And §4.6's *second* clause, pinned

`prop:resume`(2)'s forward reading says that when the solutions of the first system are not included
in the second's, there is a witness: an assignment weakly solving the first system with the test
appended, of polynomially bounded dag, with the clause's own symbols, and satisfying its
alternative — failing to solve the second system, or separating the two frames by two of its legal
recipes. Everything in that statement is read off the two systems and the rules; the pin is what
keeps it so, the three branches of the leaf test being the three the alternative offers.
-/

/--
info: @exists_small_sol_alternative_of_not_incl : ∀ {R₀ : List (Preliminaires.Rule sig var)} {Γ₀
Γ₂ : Specification.CSystem sig var Unit} {hwf : sysWFTest Γ₀ = true} {hsub :
Compute.subtermPropertyTest R₀ = true}, sysWFTest Γ₂ = true → Preliminaires.Confluent
(Compute.RuleList.toRules R₀) → (∀ p ∈ R₀, ∀ (f : sig.Op), Preliminaires.Occurs f p.lhs ∨
Preliminaires.Occurs f p.rhs → ¬Preliminaires.FreeSem (Compute.RuleList.toRules R₀) f) → shapeTest
Γ₀ Γ₂ = true → positiveTest Γ₂ = true → (∃ θ, Specification.Sol (Compute.RuleList.toRules R₀)
(withTestCS (inclN Γ₀ Γ₂) Γ₀) θ ∧ ¬Specification.Sol (Compute.RuleList.toRules R₀) (withTestCS
(inclN Γ₀ Γ₂) Γ₂) θ) → ∃ rc lv, Procedure.XSatBy (Compute.RuleList.toRules R₀)
(Preliminaires.renClosureInj (Compute.RuleList.toRules R₀)) true (Procedure.csRead (testW (inclN
Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₀) rc) lv (Procedure.ofCSystem (withTestCS (inclN Γ₀ Γ₂)
Γ₀)) ∧ (∀ (V : Set (Sigma var)), V.Finite → (Procedure.xLvSt lv V default).ncard ≤
Procedure.resumeBound (2 * Procedure.cSize (withTestCS (inclN Γ₀ Γ₂) Γ₀)) (Procedure.xStRules
(Compute.RuleList.toRules R₀)).ncard + V.ncard) ∧ (∀ (f : sig.Op), (∃ τ y i, Preliminaires.Occurs
f (lv τ y i)) → Procedure.xValOccursOp f (Procedure.ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₀)) ∨ (∃
rule ∈ Compute.RuleList.toRules R₀, Preliminaires.Occurs f rule.lhs ∨ Preliminaires.Occurs f
rule.rhs) ∨ Specification.Kinds.Pub f ∧ sig.arity f = 0) ∧ (¬Specification.Sol
(Compute.RuleList.toRules R₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂) (Procedure.csRead (testW (inclN Γ₀ Γ₂)
Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂) rc) ∨ ∃ A B, Specification.Recipe (withTestCS (inclN Γ₀ Γ₂) Γ₀)
A ∧ Specification.Recipe (withTestCS (inclN Γ₀ Γ₂) Γ₀) B ∧ Specification.Val.Eqv
(Compute.RuleList.toRules R₀) (Specification.dsubst (Specification.fo (Procedure.csRead (testW
(inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₀) rc) (withTestCS (inclN Γ₀ Γ₂) Γ₀)) A)
(Specification.dsubst (Specification.fo (Procedure.csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS
(inclN Γ₀ Γ₂) Γ₀) rc) (withTestCS (inclN Γ₀ Γ₂) Γ₀)) B) ∧ ¬Specification.Val.Eqv
(Compute.RuleList.toRules R₀) (Specification.dsubst (Specification.fo (Procedure.csRead (testW
(inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂) rc) (withTestCS (inclN Γ₀ Γ₂) Γ₂)) A)
(Specification.dsubst (Specification.fo (Procedure.csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS
(inclN Γ₀ Γ₂) Γ₂) rc) (withTestCS (inclN Γ₀ Γ₂) Γ₂)) B))
-/
#guard_msgs (whitespace := lax) in
#check @exists_small_sol_alternative_of_not_incl

end Tool
