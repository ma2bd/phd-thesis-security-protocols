import Preliminaires
import Specification
import Procedure
import Compute
import Tool
import Lean.Util.CollectAxioms

/-!
# The axiom audit

Every declaration of the five libraries depends on no axiom beyond `propext`, `Classical.choice`
and `Quot.sound`. The build already rules out `sorry`; this walks the compiled environment and so
also catches `native_decide` (`Lean.ofReduceBool`) and any axiom declared by hand. It is not part of
any library — it is run after the build, as `lake env lean Audit.lean`, and fails loudly.

`lean-action`'s own audit covers one module root, and the development has five, which is why this
file exists rather than that option being switched on.
-/

open Lean

/-- The axioms the development is allowed. -/
def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The module roots the audit covers. -/
def roots : List Name := [`Preliminaires, `Specification, `Procedure, `Compute, `Tool]

def isOurs (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some idx =>
    let m := env.header.moduleNames[idx.toNat]!
    roots.any fun r => r.isPrefixOf m
  | none => false

#eval show CoreM Unit from do
  let env ← getEnv
  let mut checked := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if c.isInternal || !isOurs env c then continue
    checked := checked + 1
    let axioms ← collectAxioms c
    let offending := axioms.filter fun a => !allowed.contains a
    if !offending.isEmpty then bad := bad.push (c, offending)
  if bad.isEmpty then
    IO.println s!"axiom audit: {checked} declarations, none beyond {allowed}"
  else
    for (c, ax) in bad do
      IO.eprintln s!"axiom audit: {c} depends on {ax}"
    throwError "axiom audit failed: {bad.size} declaration(s) use a disallowed axiom"
