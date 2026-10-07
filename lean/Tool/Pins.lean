import Tool.Main

/-!
# The tool's pins

The five examples of `examples/`, run at compile time. `Compute/Smoke.lean` pins that the
*instances* compute; these pin that the **procedure answers**, and they are the regression test for
every layer at once: the parser, the eight enumerators, the unifier, the equality oracle and the
search's phase structure all have to work for a verdict to come out right.
-/

namespace Tool

/-- info: "satisfiable — a standard derivation reaches this resolved system:\n  norm  enc(n2,n1) ∈ 𝒩\n  σ     x1 ↦ n1\n  σ     x0 ↦ n2" -/
#guard_msgs in
#eval match parseProblem "eq enc(x0,n1) enc(n2,x1)" with
  | .error e => e
  | .ok p => verdict 200 6 3 p

/-- info: "satisfiable — a standard derivation reaches this resolved system:\n  pub   w0\n  know  w0 ▷ n1\n  σ     X1 ↦ w0\n  norm  n1 ∈ 𝒩\n  σ     x1 ↦ n1" -/
#guard_msgs in
#eval match parseProblem "pub w0\nknow w0 n1\nded X1 x1\neq x1 n1" with
  | .error e => e
  | .ok p => verdict 200 6 3 p

/-- info: "satisfiable — a standard derivation reaches this resolved system:\n  pub   w0\n  pub   w1\n  know  w0 ▷ n1\n  know  w1 ▷ n2\n  σ     w2 ↦ w0\n  σ     x3 ↦ w1\n  σ     X2 ↦ enc(w0,w1)\n  norm  enc(n1,n2) ∈ 𝒩\n  σ     x1 ↦ enc(n1,n2)" -/
#guard_msgs in
#eval match parseProblem
    "pub w0\npub w1\nknow w0 n1\nknow w1 n2\nded X2 x1\neq x1 enc(n1,n2)" with
  | .error e => e
  | .ok p => verdict 200 6 3 p

/-- info: "satisfiable — a standard derivation reaches this resolved system:\n  σ     X1 ↦ p7\n  norm  p7 ∈ 𝒩\n  σ     x1 ↦ p7" -/
#guard_msgs in
#eval match parseProblem "ded X1 x1\neq x1 p7" with
  | .error e => e
  | .ok p => verdict 200 6 3 p

/-- info: "unsatisfiable — a constraint asks for a term whose head is private and no environment rule meets it" -/
#guard_msgs in
#eval match parseProblem "ded X1 n1" with
  | .error e => e
  | .ok p => verdict 200 6 3 p

end Tool
