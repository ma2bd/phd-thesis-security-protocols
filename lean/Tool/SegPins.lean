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

The pin below is the regression test for that claim. The columns are: the full enumerator's
branching, the scan's, the leaves `preSat` returns, how many of those `showSystem` can tell apart,
and the leaves the scan returns.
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

/-- The five numbers of the module docstring, at one `n`. The scan is started at the first
constraint, the frame being behind the frontier. -/
def segMeasure (n : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let Γ := indep n
  ((preSteps Γ).length,
    (segPreSteps (⟨Γ.take (2 * n), Γ.drop (2 * n), []⟩ : XSeg sig var Unit)).length,
    (preSat Γ).length,
    ((preSat Γ).map showSystem).eraseDups.length,
    (scanAll 64 0 Γ).length)

-- **The `n!` is the choice of which item to work on, and nothing else.**
/-- info: [(2, 1, 2, 1, 1), (3, 1, 6, 1, 1), (4, 1, 24, 1, 1), (5, 1, 120, 1, 1)] -/
#guard_msgs in
#eval [2, 3, 4, 5].map segMeasure

end Tool
