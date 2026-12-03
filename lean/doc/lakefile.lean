import Lake
open Lake DSL

/-!
The manual is a **sibling** package: it requires the development by path, and the development
requires nothing of it. `lake build` at the repository root is therefore untouched by anything
here, and a Verso or dependency problem can only break the manual.
-/

-- Verso comes from the fork rather than from `leanprover/verso`, because the manual uses features
-- carried there: `mb/keyboard-page-navigation-v4.34.0` is upstream's `v4.34.0` tag plus arrow-key
-- page navigation and `verso.docstring.showPropDefs`/`showTypeDefs` (displaying the defining body
-- of `Prop`- and `Type`-valued definitions in `{docstring}`), back-ported to this toolchain (the
-- fork's own `main` branch sits on v4.36.0-rc1). Everything else in the tree is upstream's `v4.34.0`.
require verso from git "https://github.com/ma2bd/verso"
  @ "mb/keyboard-page-navigation-v4.34.0"
require Preliminaires from ".."

package doc where
  leanOptions := #[
    ⟨`pp.rawOnError, true⟩,
    ⟨`weak.verso.docstring.showPropDefs, true⟩,
    ⟨`weak.verso.docstring.showTypeDefs, true⟩
  ]

lean_lib Doc where
  roots := #[`Doc]

@[default_target]
lean_exe doc where
  root := `Main
  supportInterpreter := true
