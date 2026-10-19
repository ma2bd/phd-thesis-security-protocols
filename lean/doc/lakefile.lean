import Lake
open Lake DSL

/-!
The manual is a **sibling** package: it requires the development by path, and the development
requires nothing of it. `lake build` at the repository root is therefore untouched by anything
here, and a Verso or dependency problem can only break the manual.
-/

-- Verso comes from the fork rather than from `leanprover/verso`, because the manual wants a change
-- that is carried there: `mb/keyboard-page-navigation-v4.34.0` is upstream's `v4.34.0` tag plus the
-- arrow-key page navigation, back-ported to this toolchain (the fork's own branches sit on
-- v4.36.0-rc1, where Verso's HTML quasiquotation is a different syntax). Everything else in the
-- tree is upstream's `v4.34.0` to the commit.
require verso from git "https://github.com/ma2bd/verso"
  @ "mb/keyboard-page-navigation-v4.34.0"
require Preliminaires from ".."

package doc where
  leanOptions := #[⟨`pp.rawOnError, true⟩]

lean_lib Doc where
  roots := #[`Doc]

@[default_target]
lean_exe doc where
  root := `Main
  supportInterpreter := true
