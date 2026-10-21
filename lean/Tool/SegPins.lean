import Tool.Main
import Compute.Segments

/-!
# What the scan prunes, measured

`Compute.preSteps` looks for the principal item at every position; `Compute.segPreSteps` takes it
to be the head of `fresh`, the one item the scan has in hand. This file measures the difference on
the system that isolates it: `n` parameters, each known to be a distinct name, and `n` constraints
asking for those names. The constraints are pairwise independent — no two share a variable, none
feeds another — and each is met by exactly one environment rule, so there is nothing for the search
to decide except an order.

The full enumerator offers `n` steps there, one per constraint, and `preSat` accordingly returns
`n!` systems of which **one** is distinct: every order of resolving the `n` constraints reaches the
same pre-resolved system, and nothing in the relation prefers one order. The scan offers **one**
step, and returns one system. The `n!` was the choice of which item to work on, and nothing else.

The pins below are the regression test for that claim, on three families.

* `indep n` — `n` independent constraints. `n!` leaves, one distinct; the scan returns one.
* `dup n` — `n` constraints on the **same** term, so `Coalesce` applies to every pair and `Project`
  to every one. Worse than `n!`: 3, 18, 180 leaves for `n = 2, 3, 4`, all identical. The scan
  returns one.
* `ambig k` — one constraint and `k` environment rules that each meet it. This is branching the
  problem really has, the `k` leaves differing in `σ`, and the scan **keeps all `k`**.

In every case the scan reaches, up to `showSystem`, exactly the distinct pre-resolved systems the
full search reaches — the last column of `segCompare`. That is the empirical content of the
completeness statement item 3 still owes; it is evidence for it, not a proof of it.
-/

namespace Tool

open Preliminaires Specification Procedure Compute

/-- **`n` pairwise independent constraints**: `n` parameters, each known to be a distinct name,
then `n` constraints asking for those names. -/
def indep (n : ℕ) : XSystem sig var Unit :=
  (List.range n).flatMap
      (fun i => [XItem.pub (τ := ()) i, XItem.know (Term.var (τ := ()) i) (fun _ => nmT i)])
    ++ (List.range n).map (fun i => XItem.ded (τ := ()) (n + i) (fun _ => nmT i))

/-- **One scan over a system with nothing held back**, following every branch: `seen` is the first
`k` items and the rest is in hand. When nothing applies to the item in hand it is retired; when
something does, every option is followed. `fuel` bounds the recursion — this is a measurement of
the restricted enumerator, not the algorithm, which will carry its own termination. -/
def scanAll : ℕ → ℕ → XSystem sig var Unit → List (XSystem sig var Unit)
  | 0, _, Γ => [Γ]
  | fuel + 1, k, Γ =>
    if k ≥ Γ.length then [Γ]
    else
      match segPreSteps (⟨Γ.take k, Γ.drop k, []⟩ : XSeg sig var Unit) with
      | [] => scanAll fuel (k + 1) Γ
      | opts => opts.flatMap (scanAll fuel k)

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

/-- The full enumerator's branching against the scan's, at the first constraint of `indep n`. -/
def segBranching (n : ℕ) : ℕ × ℕ :=
  let Γ := indep n
  ((preSteps Γ).length,
    (segPreSteps (⟨Γ.take (2 * n), Γ.drop (2 * n), []⟩ : XSeg sig var Unit)).length)

/-- The leaves the full pre-resolution search returns, how many `showSystem` can tell apart, the
same two for the scan, and whether the two **distinct** sets coincide. -/
def segCompare (Γ : XSystem sig var Unit) : ℕ × ℕ × ℕ × ℕ × Bool :=
  let full := preSat Γ
  let fullD := (full.map showSystem).eraseDups
  let scan := scanAll 256 0 Γ
  let scanD := (scan.map showSystem).eraseDups
  (full.length, fullD.length, scan.length, scanD.length,
    scan.all preResolvedTest && scanD.all (· ∈ fullD) && fullD.all (· ∈ scanD))

-- **The full enumerator offers one step per constraint; the scan offers one.**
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

end Tool
