import Lake
open Lake DSL

/-!
The manual is a **sibling** package: it requires the development by path, and the development
requires nothing of it. `lake build` at the repository root is therefore untouched by anything
here, and a Verso or dependency problem can only break the manual.
-/

require verso from git "https://github.com/leanprover/verso" @ "v4.34.0"
require Preliminaires from ".."

package doc where
  leanOptions := #[⟨`pp.rawOnError, true⟩]

lean_lib Doc where
  roots := #[`Doc]

@[default_target]
lean_exe doc where
  root := `Main
  supportInterpreter := true
