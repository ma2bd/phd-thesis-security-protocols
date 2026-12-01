import Tool.Main
import Tool.Stats

/-!
# The executable's entry point

A module of its own, and that is the point: `_root_.main` is a name the whole environment shares,
so a *library* module must not declare one. `Tool/Main.lean` is the library — the verdicts and the
printer — and this is the three lines the `lean_exe` target reads.
-/

/-- `lake exe decide-constraints <file>`, `lake exe decide-constraints --include <file>` for
one-way S-inclusion (`Γ₁ ⊑_S Γ₂`), and `lake exe decide-constraints --stats <file>` for the size
statistics of `Tool/Stats.lean`. The file's format is `Tool/Parse.lean`'s: one item per line,
with `fun` declaring a symbol. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "--stats" :: rest => Tool.statsMain rest
  | "--include" :: rest => Tool.includeMain rest
  | _ => Tool.main args
