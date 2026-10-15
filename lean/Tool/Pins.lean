import Tool.Main

/-!
# The tool's pins

Six of the thirteen examples of `examples/`, run at compile time. `Compute/Smoke.lean` pins that the
*instances* compute; these pin that the **procedure answers**, and they are the regression test for
every layer at once: the parser, the ten enumerators, the unifier, the equality oracle, the search's
phase structure and §4.1.1's construction all have to work for a verdict to come out right.

Seven are **not** pinned, and for the same reason: `examples/decrypt.txt` is the one that needs
`Context-1`, and the three `examples/equiv*.txt` and two `examples/handshake*.txt` (one of them the
thesis' own dictionary attack) ask the **S-equivalence** question, which runs the search and then
the canonical solution and the oracle on every equation it collected. Four of the six answer in
about a second *compiled*; the two handshakes cost minutes, and what they cost is the search's
**branching**, measured: a phase multiplies the systems reached by between 6 and 150 — on
`examples/equiv-decrypt.txt` the levels are 1, 55, 8560 — so one more phase is one more factor.
At the default bounds `handshake-nokey` takes 5 s at `phases 2` and 353 s at `phases 3`, and
`handshake` needs `phases 3` (456 s) to reach the distinguisher at all. `#eval` interprets on top
of that, so pinning them is out of the question. They are run from the command line.
-/

namespace Tool

-- **An initial system, as the thesis writes one**: `Constrain` solves the equality and
-- `Project` meets the constraint with the frame's own parameter.
/-- info: "satisfiable — the system is well formed and has a solution (Tool.sol_of_decideTool), and a standard derivation from its encoding reaches this resolved system:\n  pub   w0\n  know  w0 ▷ n1\n  σ     X5 ↦ w0\n  norm  n1 ∈ 𝒩\n  σ     x1 ↦ n1\nwith this solution (prop:syst_resolus(1), Tool.canonSol_spec_decideTool):\n  X5 ↦ w0\n  x1 ↦ n1" -/
#guard_msgs in
#eval match parseProblem "pub w0 n1\nded x1\neq x1 n1" with
  | .error e => e
  | .ok p => verdict 200 6 3 p

-- **Two constraints and an equality whose values unify**: one `Constrain` step, and the two
-- constraints it leaves are met out of the frame.
/-- info: "satisfiable — the system is well formed and has a solution (Tool.sol_of_decideTool), and a standard derivation from its encoding reaches this resolved system:\n  pub   w0\n  know  w0 ▷ n1\n  pub   w1\n  know  w1 ▷ n2\n  σ     X6 ↦ w1\n  σ     X7 ↦ w0\n  norm  enc(n2,n1) ∈ 𝒩\n  σ     x1 ↦ n1\n  σ     x0 ↦ n2\nwith this solution (prop:syst_resolus(1), Tool.canonSol_spec_decideTool):\n  X6 ↦ w1\n  X7 ↦ w0\n  x1 ↦ n1\n  x0 ↦ n2" -/
#guard_msgs in
#eval match parseProblem "pub w0 n1\npub w1 n2\nded x0\nded x1\neq enc(x0,n1) enc(n2,x1)" with
  | .error e => e
  | .ok p => verdict 200 6 3 p

-- **The encryption of two published names**: `Imitate` applies the public symbol and `Project`
-- meets the two constraints it leaves. The names `Imitate` mints come from the supply above the
-- reserved block (`Tool.reserved`), which is why they read `x9`, `X9` rather than `w7`, `x8`.
/-- info: "satisfiable — the system is well formed and has a solution (Tool.sol_of_decideTool), and a standard derivation from its encoding reaches this resolved system:\n  pub   w0\n  know  w0 ▷ n1\n  pub   w1\n  know  w1 ▷ n2\n  σ     x9 ↦ w0\n  σ     X9 ↦ w1\n  σ     X7 ↦ enc(w0,w1)\n  norm  enc(n1,n2) ∈ 𝒩\n  σ     x1 ↦ enc(n1,n2)\nwith this solution (prop:syst_resolus(1), Tool.canonSol_spec_decideTool):\n  x9 ↦ w0\n  X9 ↦ w1\n  X7 ↦ enc(w0,w1)\n  x1 ↦ enc(n1,n2)" -/
#guard_msgs in
#eval match parseProblem "pub w0 n1\npub w1 n2\nded x1\neq x1 enc(n1,n2)" with
  | .error e => e
  | .ok p => verdict 200 6 3 p

-- **A free public constant**, which the attacker can always build: `Imitate` alone, with no rule
-- of the frame — and this is what §4.1.1's construction spends.
/-- info: "satisfiable — the system is well formed and has a solution (Tool.sol_of_decideTool), and a standard derivation from its encoding reaches this resolved system:\n  σ     X5 ↦ p7\n  norm  p7 ∈ 𝒩\n  σ     x1 ↦ p7\nwith this solution (prop:syst_resolus(1), Tool.canonSol_spec_decideTool):\n  X5 ↦ p7\n  x1 ↦ p7" -/
#guard_msgs in
#eval match parseProblem "ded x1\neq x1 p7" with
  | .error e => e
  | .ok p => verdict 200 6 3 p

-- **A name the frame never publishes**: the decision follows every standard derivation to its end
-- and answers that there is none — the one verdict the bounded search could never give.
/-- info: "unsatisfiable — the system is well formed and has no solution (Tool.not_sol_of_decideTool_unsat): every standard derivation from its encoding was followed to its end or pruned by the stopping condition, whose completeness is lem:comp_std at the search (Compute.decideSys_unsat), and none reaches a resolved system" -/
#guard_msgs in
#eval match parseProblem "pub w0 n1\nded x1\neq x1 n2" with
  | .error e => e
  | .ok p => verdict 200 6 3 p

-- **A third name, with a ciphertext and its key published**: `Context-1` learns to decrypt, a
-- second `Context-1` would add the decryption rule again, and clause (3) of the thesis' standard
-- derivations discards the copy first — the phase is pruned at the cut (`policyPrune`). Every
-- derivation ends or is pruned: unsatisfiable.
/-- info: "unsatisfiable — the system is well formed and has no solution (Tool.not_sol_of_decideTool_unsat): every standard derivation from its encoding was followed to its end or pruned by the stopping condition, whose completeness is lem:comp_std at the search (Compute.decideSys_unsat), and none reaches a resolved system" -/
#guard_msgs in
#eval match parseProblem
    "rule dec(enc(x0,x1),x1) x0\npub w0 enc(n1,n2)\npub w1 n2\nded x2\neq x2 n3" with
  | .error e => e
  | .ok p => verdict 200 6 3 p

/-! ## And the two directions, pinned

The verdict's two claims are what the tool is for, and what must not quietly grow a hypothesis:
`sol_of_searchFirst` says a positive answer means the system the user wrote has a solution, and
`exists_searchFirst_of_sol` says a system with a solution gets a positive answer. The second is the
one worth guarding here — it asks for **nothing beyond the chapter's own conditions on `ℛ`** (the
subterm property, convergence, termination, no rule whose left side is a variable, and no rule
inventing a variable), the input's well-formedness, and the solution. Any assumption added back to
it breaks this pin.
-/

/--
info: @exists_searchFirst_of_sol : ∀ {Γ₀ : Specification.CSystem sig var Unit}
  {R₀ : List (Preliminaires.Rule sig var)},
  Preliminaires.SubtermProperty (Compute.RuleList.toRules R₀) →
    Preliminaires.Confluent (Compute.RuleList.toRules R₀) →
      Preliminaires.Terminating (Compute.RuleList.toRules R₀) →
        (∀ (υ : sig.Srt) (l r : Preliminaires.Term sig var υ),
            ⟨υ, (l, r)⟩ ∈ Compute.RuleList.toRules R₀ → ∀ (y : var υ), l ≠
            Preliminaires.Term.var y) →
          (∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset) →
            Specification.SysWF Γ₀ →
              (∃ θ, Specification.Sol (Compute.RuleList.toRules R₀) Γ₀ θ) →
                ∃ fuel depth phases Λ,
                  Compute.searchFirst? fuel depth phases R₀ R₀ (Procedure.ofCSystemW (Wof Γ₀) Γ₀)
                  = some Λ
-/
#guard_msgs (whitespace := lax) in
#check @exists_searchFirst_of_sol

/-! ## And the decision's negative verdict, pinned

`not_sol_of_decideTool_unsat` is the claim the bounded search could never make: `unsat` means the
system the user wrote has **no** solution. It asks the same of `ℛ` as `exists_searchFirst_of_sol`
does — convergence, termination, no rule whose left side is a variable, no rule inventing a
variable — and nothing else, the subterm property and well-formedness being the two tests the
verdict comes after. Any assumption added back to it breaks this pin. -/

/--
info: @not_sol_of_decideTool_unsat : ∀ {fuel : ℕ} {R₀ : List (Preliminaires.Rule sig var)}
  {Γ₀ : Specification.CSystem sig var Unit} {hwf : sysWFTest Γ₀ = true}
  {hsub : Compute.subtermPropertyTest R₀ = true} {hpub : Compute.pubRhsTest R₀ = true},
  Preliminaires.Confluent (Compute.RuleList.toRules R₀) →
    Preliminaires.Terminating (Compute.RuleList.toRules R₀) →
      (∀ (υ : sig.Srt) (l r : Preliminaires.Term sig var υ),
          ⟨υ, (l, r)⟩ ∈ Compute.RuleList.toRules R₀ → ∀ (y : var υ), l ≠ Preliminaires.Term.var y) →
        (∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset) →
          decideTool fuel R₀ Γ₀ hwf hsub hpub = Compute.Verdict.unsat →
            ¬∃ θ, Specification.Sol (Compute.RuleList.toRules R₀) Γ₀ θ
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
info: @exists_xSol_not_sol_of_equivFind : ∀ {fuel depth phases : ℕ} {E : List (Preliminaires.Rule sig
var)} {Γ₀ Γ₂ : Specification.CSystem sig var Unit} {Λ : Procedure.XSystem sig var Unit} {V : Set
(Sigma var)} {Zs : List (Sigma var)} {M N : Preliminaires.Term sig var ()} {n : ℕ}, n = max
(maxVar Γ₀) (maxVar Γ₂) → Preliminaires.Confluent (Compute.RuleList.toRules E) → (∀ p ∈ E, ∀ (f
: sig.Op), Preliminaires.Occurs f p.lhs ∨ Preliminaires.Occurs f p.rhs → ¬Preliminaires.FreeSem
(Compute.RuleList.toRules E) f) → Specification.SysWF Γ₀ → equivFind? fuel depth phases E Γ₀ Γ₂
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
info: @exists_xSol_not_sol_of_equivFind_of_tests : ∀ {fuel depth phases : ℕ} {E : List
(Preliminaires.Rule sig var)} {Γ₀ Γ₂ : Specification.CSystem sig var Unit} {Λ :
Procedure.XSystem sig var Unit} {V : Set (Sigma var)} {Zs : List (Sigma var)} {M N :
Preliminaires.Term sig var ()} {n : ℕ}, n = max (maxVar Γ₀) (maxVar Γ₂) →
Preliminaires.Confluent (Compute.RuleList.toRules E) → (∀ p ∈ E, ∀ (f : sig.Op),
Preliminaires.Occurs f p.lhs ∨ Preliminaires.Occurs f p.rhs → ¬Preliminaires.FreeSem
(Compute.RuleList.toRules E) f) → Specification.SysWF Γ₀ → equivFind? fuel depth phases E Γ₀ Γ₂
= some (Λ, Zs, M, N) → ∀ (hk : kindsTest Λ = true), (dedNormTest? E Λ (canonSol Λ E hk).1
(canonSol Λ E hk).2 (Preliminaires.Term.subst (closeOf Zs) (Preliminaires.Term.subst (canonSol Λ
E hk).1 M))).isSome = true → recipeTest Λ (Preliminaires.Term.subst (closeOf Zs)
(Preliminaires.Term.subst (canonSol Λ E hk).1 M)) = true → ∃ θ, Procedure.XSol
(Compute.RuleList.toRules E) (Preliminaires.renClosureInj (Compute.RuleList.toRules E)) false V
θ Λ ∧ ¬Specification.Sol (Compute.RuleList.toRules E) (Γ₂ ++ Specification.sTest (testFo n).1
(testFo n).2) (Procedure.csRead (testW n Γ₀) Γ₂ θ)
-/
#guard_msgs (whitespace := lax) in
#check @exists_xSol_not_sol_of_equivFind_of_tests

end Tool
