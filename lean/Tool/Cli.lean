import Tool.Main

/-!
# The executable's entry point

A module of its own, and that is the point: `_root_.main` is a name the whole environment shares,
so a *library* module must not declare one. `Tool/Main.lean` is the library — the verdicts and the
printer — and this is the three lines the `lean_exe` target reads.
-/

/-- `lake exe decide-constraints`. -/
def main (args : List String) : IO UInt32 := Tool.main args
