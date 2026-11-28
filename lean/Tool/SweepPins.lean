import Tool.Main

/-!
# What the pending-set pre-resolution sweep prunes, measured

`Compute.preSteps` looks for the principal constraint at every position; `Compute.pendStepsAt`
fixes the leftmost pending constraint in `(Σ, P)`, trying `Coalesce` first and otherwise
`Imitate`/`Project` (or dropping a bare variable from `P`). `Compute.pendSat` runs that sweep to
saturation and is the pre-resolution driver the decision procedure (`Compute/Decide.lean`,
`Compute/Leaves.lean`, `Tool/Main.lean`) actually executes.

This file measures the difference against the unrestricted `Compute.preSat` on four families:

* `indep n` — `n` pairwise independent constraints, each met by one environment rule. `preSat`
  explores all `n!` orderings and returns `n!` identical leaves; `pendSat` offers one step and
  returns one leaf.
* `dup n` — `n` constraints on the same term, met by one environment rule. `Coalesce` applies to
  every pair and `Project` to every one, giving 3, 18, 180 leaves for `n = 2, 3, 4` under `preSat`;
  `pendSat` collapses them to 1.
* `ambig k` — one constraint and `k` environment rules that each meet it. This is genuine branching
  differing in `σ`, and `pendSat` keeps all `k` leaves.
* `recs n` — a mid-run shape: one environment rule whose value is `f(n0)`, and `n` constraints each
  asking for `f(yᵢ)`, each solvable by `Imitate` or `Project`. `preSat` produces `(n+1)!` distinct
  systems (differing in record and inserted-item order), while `pendSat` produces exactly `2ⁿ`
  systems — one per solution — and reaches the exact same set of `2ⁿ` solutions.
-/

namespace Tool

open Preliminaires Specification Procedure Compute

/-- **`n` pairwise independent constraints**: `n` parameters, each known to be a distinct name,
then `n` constraints asking for those names. -/
def indep (n : ℕ) : XSystem sig var Unit :=
  (List.range n).flatMap
      (fun i => [XItem.pub (τ := ()) i, XItem.know (Term.var (τ := ()) i) (fun _ => nmT i)])
    ++ (List.range n).map (fun i => XItem.ded (τ := ()) (n + i) (fun _ => nmT i))

/-- **One constraint and `k` environment rules that each meet it**: `k` parameters all known to be
the same name. `Project` can use any of the `k` rules, and the `k` results differ in `σ`, so this is
genuine branching that `pendSat` preserves. -/
def ambig (k : ℕ) : XSystem sig var Unit :=
  (List.range k).flatMap
      (fun i => [XItem.pub (τ := ()) i, XItem.know (Term.var (τ := ()) i) (fun _ => nmT 0)])
    ++ [XItem.ded (τ := ()) (k + 1) (fun _ => nmT 0)]

/-- **`n` constraints on the same term**, met by one environment rule: `Coalesce` applies to every
pair and `Project` to every one. -/
def dup (n : ℕ) : XSystem sig var Unit :=
  [XItem.pub (τ := ()) 0, XItem.know (Term.var (τ := ()) 0) (fun _ => nmT 0)]
    ++ (List.range n).map (fun i => XItem.ded (τ := ()) (i + 1) (fun _ => nmT 0))

/-- The unrestricted enumerator's branching against `pendStepsAt`'s at the initial pending set
`xDedVars (indep n)`. -/
def sweepBranching (n : ℕ) : ℕ × ℕ :=
  let Γ := indep n
  ((preSteps Γ).length, (pendStepsAt Γ (xDedVars Γ)).length)

/-- The leaves `preSat` returns, how many `showSystem` distinguishes, the same two for `pendSat`,
and whether the two distinct sets coincide. -/
def sweepCompare (Γ : XSystem sig var Unit) : ℕ × ℕ × ℕ × ℕ × Bool :=
  let full := preSat Γ
  let fullD := (full.map showSystem).eraseDups
  let run := pendSat Γ
  let runD := (run.map showSystem).eraseDups
  (full.length, fullD.length, run.length, runD.length,
    run.all preResolvedTest && runD.all (· ∈ fullD) && fullD.all (· ∈ runD))

-- **The unrestricted enumerator offers one step per constraint; `pendStepsAt` offers one.**
/-- info: [(2, 1), (3, 1), (4, 1), (5, 1)] -/
#guard_msgs in
#eval [2, 3, 4, 5].map sweepBranching

-- **The `n!` blowup on independent constraints collapses to 1.**
/-- info: [(2, 1, 1, 1, true), (6, 1, 1, 1, true), (24, 1, 1, 1, true), (120, 1, 1, 1, true)] -/
#guard_msgs in
#eval [2, 3, 4, 5].map (fun n => sweepCompare (indep n))

-- **Constraints on the same term collapse the same way.**
/-- info: [(3, 1, 1, 1, true), (18, 1, 1, 1, true), (180, 1, 1, 1, true)] -/
#guard_msgs in
#eval [2, 3, 4].map (fun n => sweepCompare (dup n))

-- **Genuine branching survives**: `k` rules meeting one constraint give `k` leaves either way.
/-- info: [(1, 1, 1, 1, true), (2, 2, 2, 2, true), (3, 3, 3, 3, true)] -/
#guard_msgs in
#eval [1, 2, 3].map (fun k => sweepCompare (ambig k))

/-! ## Mid-run shape: fewer systems, the exact same solutions -/

/-- **A mid-run shape**: one environment rule whose value is `f(n0)`, and `n` constraints each
asking for `f(yᵢ)`. Each can be met by `Imitate` or by `Project`, and a `Project` records
`yᵢ := n0` at the end of the system. -/
def recs (n : ℕ) : XSystem sig var Unit :=
  [XItem.pub (τ := ()) 0,
   XItem.know (Term.var (τ := ()) 0) (fun _ => userT "f" true [nmT 0])]
    ++ (List.range n).map (fun i => XItem.ded (τ := ()) (100 + i)
        (fun _ => userT "f" true [(Term.var (200 + i) : Term sig var ())]))

/-- **The canonical solution read at the original variables only**: the `n` second-order variables
of the constraints and the `n` first-order variables of their values. -/
def solAt (n : ℕ) (Γ : XSystem sig var Unit) : String :=
  if h : kindsTest Γ = true then
    let q := canonSol Γ [] h
    String.intercalate "; "
      ((List.range n).map (fun i => s!"X{i}↦{showTerm (q.1 () (100 + i))}")
        ++ (List.range n).map (fun i => s!"y{i}↦{showTerm (q.2 () (200 + i) ())}"))
  else "kinds fail"

/-- The distinct leaves of `preSat` and `pendSat`, then the distinct solutions of each, then
whether `pendSat`'s leaves are among `preSat`'s and whether the two solution sets coincide. -/
def sweepSolCompare (n : ℕ) : ℕ × ℕ × ℕ × ℕ × Bool × Bool :=
  let Γ := recs n
  let full := preSat Γ
  let run := pendSat Γ
  let fullD := (full.map showSystem).eraseDups
  let runD := (run.map showSystem).eraseDups
  let fullS := (full.map (solAt n)).eraseDups
  let runS := (run.map (solAt n)).eraseDups
  (fullD.length, runD.length, fullS.length, runS.length,
    run.all preResolvedTest && runD.all (· ∈ fullD),
    runS.all (· ∈ fullS) && fullS.all (· ∈ runS))

-- **Fewer systems, the same solutions**: `(n+1)!` distinct leaves under `preSat` vs `2ⁿ` under
-- `pendSat`, reaching the exact same `2ⁿ` solutions.
/-- info: [(6, 4, 4, 4, true, true), (24, 8, 8, 8, true, true), (120, 16, 16, 16, true, true)] -/
#guard_msgs in
#eval [2, 3, 4].map sweepSolCompare

/-! ## Three-rule satisfiability branching (`mainStepsSat` vs `mainSteps₄`)

For satisfiability alone (`Procedure/SatComplete.lean`), `Relate` and `Context-2` are omitted,
leaving only `Constrain` and `Narrowing` (`mainStepsSat`) plus `Context-1`. Below we compare
`(mainSteps₄.length, mainStepsSat.length, stepContext₁Data.length)` at the encoded initial system
of `decrypt.txt`, `declared-key.txt`, and `unsat-decrypt` (`Tool/Pins.lean`). -/

/-- Compare 5-rule (`mainSteps₄` + `Context-1`) vs 3-rule (`mainStepsSat` + `Context-1`) main-step
branching at the encoded initial system of a parsed problem. -/
def satMainCompare (src : String) : Option (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  match parseProblem src with
  | .error _ => none
  | .ok p =>
    letI : Fresh sig var := freshNatAbove (reserved p.rules p.system)
    let Γ := encoded p
    let c4 := (mainSteps₄ p.rules Γ).length
    let csat := (mainStepsSat p.rules Γ).length
    let c1 := (stepContext₁Data p.rules Γ).length
    some (c4, csat, c1, c4 + c1, csat + c1)

-- **Root branching drop on `decrypt`, `declared-key`, and `unsat-decrypt`**:
-- `(mainSteps₄, mainStepsSat, ctx₁, total₅, total₃)` drops from 12→5 (58%) and 21→5 (76%).
/-- info: [some (8, 1, 4, 12, 5), some (17, 1, 4, 21, 5), some (8, 1, 4, 12, 5)] -/
#guard_msgs in
#eval [
  "fun enc/2\nfun dec/2\nrule dec(enc(x0,x1),x1) x0\n" ++
    "pub w0 enc(n1,n2)\npub w1 n2\nded x2\neq x2 n1",
  "fun pk/1\nfun aenc/2\nfun adec/2\nrule adec(aenc(x0,pk(x1)),x1) x0\n" ++
    "pub w0 pk(n1)\npub w1 aenc(n2,pk(n1))\npub w2 n1\nded x3\neq x3 n2",
  "fun enc/2\nfun dec/2\nrule dec(enc(x0,x1),x1) x0\n" ++
    "pub w0 enc(n1,n2)\npub w1 n2\nded x2\neq x2 n3"
].map satMainCompare

end Tool
