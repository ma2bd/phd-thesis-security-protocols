import Compute.DecEq
import Compute.Finsets
import Procedure.Equations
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

-- **And the readings the rules test compute, through their finite twins.**
/-- info: (true, false, true, false) -/
#guard_msgs in
#eval
  let Γ : Procedure.XSystem sig var Unit :=
    [.pub (τ := ()) 0, .ded (τ := ()) 1 (fun _ => Term.var 0)]
  (decide ((⟨(), 0⟩ : Sigma var) ∈ xParsFinset Γ),
   decide ((⟨(), 1⟩ : Sigma var) ∈ xParsFinset Γ),
   decide ((⟨(), 1⟩ : Sigma var) ∈ xDedFinset Γ),
   decide ((⟨(), 0⟩ : Sigma var) ∈ xDedFinset Γ))

-- **And the frame and the evaluation of a recipe in it compute**, which is the deduction oracle
-- `Project` and `Discard` test: over a frame, deducibility *is* evaluation (`xDed_xEval`).
/-- info: (true, true, true) -/
#guard_msgs in
#eval
  let Γ : Procedure.XSystem sig var Unit :=
    [.pub (τ := ()) 0, .know (Term.var (0 : var ())) (fun _ => Term.var 7),
     .ded (τ := ()) 1 (fun _ => Term.var 2)]
  let lv : ∀ τ : sig.Srt, var τ → Val sig var Unit τ := fun _ x _ => Term.var x
  (decide (Procedure.xFrame Γ lv () 0 () = Term.var 7),
   decide (Procedure.xEval Γ lv (Term.var (0 : var ())) () = Term.var 7),
   decide (Procedure.xEval Γ lv (Term.var (1 : var ())) () = Term.var 1))

end Compute
