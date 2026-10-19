import Lake
open Lake DSL

/-!
The manual is a **sibling** package: it requires the development by path, and the development
requires nothing of it. `lake build` at the repository root is therefore untouched by anything
here, and a Verso or dependency problem can only break the manual.
-/

-- Verso comes from the fork rather than from `leanprover/verso`, so that a change the manual
-- needs can be carried there. The revision is upstream's `v4.34.0` tag to the commit — the fork
-- serves it, having been forked after it — and is written out because the fork carries no tags;
-- push `v4.34.0` to the fork and this reads `@ "v4.34.0"` again.
require verso from git "https://github.com/ma2bd/verso"
  @ "cad4b633e75ea769b851f12f9ca3b4f0dfcc625f"
require Preliminaires from ".."

package doc where
  leanOptions := #[⟨`pp.rawOnError, true⟩]

lean_lib Doc where
  roots := #[`Doc]

@[default_target]
lean_exe doc where
  root := `Main
  supportInterpreter := true
