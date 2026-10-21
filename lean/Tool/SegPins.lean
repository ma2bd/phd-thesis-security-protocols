import Tool.Main
import Compute.Segments

/-!
# What the procedure prunes, measured

`Compute.preSteps` looks for the principal item at every position; `Compute.segPreSteps` takes it
to be the head of `fresh`, the one item the procedure has in hand. This file measures the
difference on
the system that isolates it: `n` parameters, each known to be a distinct name, and `n` constraints
asking for those names. The constraints are pairwise independent — no two share a variable, none
feeds another — and each is met by exactly one environment rule, so there is nothing for the search
to decide except an order.

The full enumerator offers `n` steps there, one per constraint, and `preSat` accordingly returns
`n!` systems of which **one** is distinct: every order of resolving the `n` constraints reaches the
same pre-resolved system, and nothing in the relation prefers one order. The procedure offers
**one**
step, and returns one system. The `n!` was the choice of which item to work on, and nothing else.

The pins below are the regression test for that claim, on four families.

* `indep n` — `n` independent constraints. `n!` leaves, one distinct; the procedure returns one.
* `dup n` — `n` constraints on the **same** term, so `Coalesce` applies to every pair and `Project`
  to every one. Worse than `n!`: 3, 18, 180 leaves for `n = 2, 3, 4`, all identical. The procedure
  returns one.
* `ambig k` — one constraint and `k` environment rules that each meet it. This is branching the
  problem really has, the `k` leaves differing in `σ`, and the procedure **keeps all `k`**.

In each of those three the procedure reaches, up to `showSystem`, exactly the distinct pre-resolved
systems the full search reaches — the last column of `segCompare`. A fourth family shows that this
is **not** the general shape of the claim.

* `recs n` — a mid-run shape: one environment rule whose value is `f(n0)`, and `n` constraints each
  asking for `f(yᵢ)`. Each constraint can be met two ways, by `Imitate` or by `Project`, and a
  `Project` here **records** `yᵢ := n0`; records are appended at the *end* of the system, so they
  accumulate in the order the steps fired. Here the procedure reaches strictly fewer systems
  than the
  full search, and no amount of bookkeeping closes the gap: measured outside the build, neither
  canonically renaming the invented variables nor sorting the record block makes the leaf sets
  agree at `n = 3` (8 against 14). What differs besides is the **position** of the items `Imitate`
  inserted, which depends on the order of the steps.

The **solutions**, on the other hand, agree exactly: `2ⁿ` of them — one per constraint's two ways,
independently — reached by both. So completeness of the restriction is **semantic, not syntactic**,
which is also the form §4.1's criterion needs, since it reads the solutions and not the list. And
the procedure's leaves number exactly `2ⁿ` where the full search's distinct leaves number
`(n+1)!`: the
procedure does not merely explore less, it explores one system per answer.
-/

namespace Tool

open Preliminaires Specification Procedure Compute

/-- **`n` pairwise independent constraints**: `n` parameters, each known to be a distinct name,
then `n` constraints asking for those names. -/
def indep (n : ℕ) : XSystem sig var Unit :=
  (List.range n).flatMap
      (fun i => [XItem.pub (τ := ()) i, XItem.know (Term.var (τ := ()) i) (fun _ => nmT i)])
    ++ (List.range n).map (fun i => XItem.ded (τ := ()) (n + i) (fun _ => nmT i))

/-- **One run over a system with nothing held back**, following every branch: `seen` is the first
`k` items and the rest is in hand. When nothing applies to the item in hand it is retired; when
something does, every option is followed. `fuel` bounds the recursion — this is a measurement of
the restricted enumerator, not the algorithm, which will carry its own termination. -/
def runAll : ℕ → ℕ → XSystem sig var Unit → List (XSystem sig var Unit)
  | 0, _, Γ => [Γ]
  | fuel + 1, k, Γ =>
    if k ≥ Γ.length then [Γ]
    else
      match segPreSteps (⟨Γ.take k, Γ.drop k, []⟩ : XSeg sig var Unit) with
      | [] => runAll fuel (k + 1) Γ
      | opts => opts.flatMap (runAll fuel k)

/-- **One constraint and `k` environment rules that each meet it**: `k` parameters all known to be
the same name. `Project` can use any of the `k` rules, and the `k` results differ in `σ`, so this is
branching the problem really has and nothing may prune it. -/
def ambig (k : ℕ) : XSystem sig var Unit :=
  (List.range k).flatMap
      (fun i => [XItem.pub (τ := ()) i, XItem.know (Term.var (τ := ()) i) (fun _ => nmT 0)])
    ++ [XItem.ded (τ := ()) (k + 1) (fun _ => nmT 0)]

/-- **`n` constraints on the same term**, met by one environment rule: `Coalesce` applies to every
pair and `Project` to every one, which is the worst case for the full enumerator's two position
loops. -/
def dup (n : ℕ) : XSystem sig var Unit :=
  [XItem.pub (τ := ()) 0, XItem.know (Term.var (τ := ()) 0) (fun _ => nmT 0)]
    ++ (List.range n).map (fun i => XItem.ded (τ := ()) (i + 1) (fun _ => nmT 0))

/-- The full enumerator's branching against the procedure's, at the first constraint of `indep
n`. -/
def segBranching (n : ℕ) : ℕ × ℕ :=
  let Γ := indep n
  ((preSteps Γ).length,
    (segPreSteps (⟨Γ.take (2 * n), Γ.drop (2 * n), []⟩ : XSeg sig var Unit)).length)

/-- The leaves the full pre-resolution search returns, how many `showSystem` can tell apart, the
same two for the procedure, and whether the two **distinct** sets coincide. -/
def segCompare (Γ : XSystem sig var Unit) : ℕ × ℕ × ℕ × ℕ × Bool :=
  let full := preSat Γ
  let fullD := (full.map showSystem).eraseDups
  let run := runAll 256 0 Γ
  let runD := (run.map showSystem).eraseDups
  (full.length, fullD.length, run.length, runD.length,
    run.all preResolvedTest && runD.all (· ∈ fullD) && fullD.all (· ∈ runD))

-- **The full enumerator offers one step per constraint; the procedure offers one.**
/-- info: [(2, 1), (3, 1), (4, 1), (5, 1)] -/
#guard_msgs in
#eval [2, 3, 4, 5].map segBranching

-- **So the `n!` is the choice of which item to work on, and nothing else.**
/-- info: [(2, 1, 1, 1, true), (6, 1, 1, 1, true), (24, 1, 1, 1, true), (120, 1, 1, 1, true)] -/
#guard_msgs in
#eval [2, 3, 4, 5].map (fun n => segCompare (indep n))

-- **Constraints on the same term are the worse case, and collapse the same way.**
/-- info: [(3, 1, 1, 1, true), (18, 1, 1, 1, true), (180, 1, 1, 1, true)] -/
#guard_msgs in
#eval [2, 3, 4].map (fun n => segCompare (dup n))

-- **And genuine branching survives**: `k` rules meeting one constraint give `k` leaves either way.
/-- info: [(1, 1, 1, 1, true), (2, 2, 2, 2, true), (3, 3, 3, 3, true)] -/
#guard_msgs in
#eval [1, 2, 3].map (fun k => segCompare (ambig k))

/-! ## Where the restriction loses systems, and keeps solutions -/

/-- **A mid-run shape**: one environment rule whose value is `f(n0)`, and `n` constraints each
asking for `f(yᵢ)`. Each can be met by `Imitate` or by `Project`, and a `Project` records
`yᵢ := n0` — and records are appended at the end of the system, so they accumulate in the order the
steps fired. A constraint on a bare variable is already pre-resolved, so this shape is the one a
main rule produces and not one an input can write: it is why the sixteen examples exercise none of
this. -/
def recs (n : ℕ) : XSystem sig var Unit :=
  [XItem.pub (τ := ()) 0,
   XItem.know (Term.var (τ := ()) 0) (fun _ => userT "f" true [nmT 0])]
    ++ (List.range n).map (fun i => XItem.ded (τ := ()) (100 + i)
        (fun _ => userT "f" true [(Term.var (200 + i) : Term sig var ())]))

/-- **The canonical solution read at the original variables only**: the `n` second-order variables
of the constraints and the `n` first-order variables of their values. Those names are the same in
every leaf, so this comparison is not confounded by the names a rule invented. -/
def solAt (n : ℕ) (Γ : XSystem sig var Unit) : String :=
  if h : kindsTest Γ = true then
    let q := canonSol Γ [] h
    String.intercalate "; "
      ((List.range n).map (fun i => s!"X{i}↦{showTerm (q.1 () (100 + i))}")
        ++ (List.range n).map (fun i => s!"y{i}↦{showTerm (q.2 () (200 + i) ())}"))
  else "kinds fail"

/-- The distinct leaves of the full search and of the procedure, then the distinct **solutions** of
each, then whether the procedure's leaves are among the full search's, and whether the two
solution sets
coincide. -/
def segSolCompare (n : ℕ) : ℕ × ℕ × ℕ × ℕ × Bool × Bool :=
  let Γ := recs n
  let full := preSat Γ
  let run := runAll 256 0 Γ
  let fullD := (full.map showSystem).eraseDups
  let runD := (run.map showSystem).eraseDups
  let fullS := (full.map (solAt n)).eraseDups
  let runS := (run.map (solAt n)).eraseDups
  (fullD.length, runD.length, fullS.length, runS.length,
    run.all preResolvedTest && runD.all (· ∈ fullD),
    runS.all (· ∈ fullS) && fullS.all (· ∈ runS))

-- **Fewer systems, the same solutions.** The full search's distinct leaves are `(n+1)!` and the
-- procedure's are `2ⁿ` — exactly the number of solutions, which the two reach alike.
/-- info: [(6, 4, 4, 4, true, true), (24, 8, 8, 8, true, true), (120, 16, 16, 16, true, true)] -/
#guard_msgs in
#eval [2, 3, 4].map segSolCompare

end Tool
