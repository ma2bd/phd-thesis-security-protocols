import Compute.DecEq
import Specification.Handshake

/-!
# The computability pins

What the executable procedure needs of the development is not only that a predicate be *decidable*
but that the instance **compute** — a `Decidable` instance built with `Classical.propDecidable` is
useless to a tool. `#eval` is the only check of that, and a `#guard_msgs` pin turns it into a
regression test: if an instance on this path is ever made `noncomputable`, this file breaks rather
than the tool.

The signature is §3.6's handshake example, which already carries the concrete `DecidableEq`
instances a tool needs.
-/

namespace Compute

open Preliminaires Specification Specification.Handshake

-- **Equality of terms computes.**
/-- info: (true, false, true, false) -/
#guard_msgs in
#eval
  let x : Term sig var () := .var 0
  let y : Term sig var () := .var 1
  let k : Term sig var () := .app .ffun rfl fun _ => x
  let k' : Term sig var () := .app .ffun rfl fun _ => y
  (decide (x = x), decide (x = y), decide (k = k), decide (k = k'))

end Compute
