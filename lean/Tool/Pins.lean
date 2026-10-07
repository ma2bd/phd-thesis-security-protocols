import Tool.Main

/-!
# The tool's pins

Five of the six examples of `examples/`, run at compile time. `Compute/Smoke.lean` pins that the
*instances* compute; these pin that the **procedure answers**, and they are the regression test for
every layer at once: the parser, the ten enumerators, the unifier, the equality oracle and the
search's phase structure all have to work for a verdict to come out right.

Seven of the twelve examples are **not** pinned, and for the same reason: `examples/decrypt.txt` is the
one that needs `Context-1`, and the three `examples/equiv*.txt` two `examples/handshake*.txt` and
`examples/guessing.txt` ask the **S-equivalence** question, which runs the search and then the canonical solution and the
oracle on every equation it collected. Four of the seven answer in about a second *compiled*, and the
handshake and the dictionary attack in seven, thirty-four and thirty-nine; `#eval` interprets, so pinning them would cost minutes
on every rebuild of this file. They are run from the command line.
-/

namespace Tool

/-- info: "satisfiable \u2014 a standard derivation reaches this resolved system:\n  norm  enc(n2,n1) \u2208 \ud835\udca9\n  \u03c3     x1 \u21a6 n1\n  \u03c3     x0 \u21a6 n2\nwith this solution (prop:syst_resolus(1), Tool.canonSol_spec):\n  x1 \u21a6 n1\n  x0 \u21a6 n2" -/
#guard_msgs in
#eval match parseProblem "eq enc(x0,n1) enc(n2,x1)" with
  | .error e => e
  | .ok p => verdict 200 6 3 p

/-- info: "satisfiable \u2014 a standard derivation reaches this resolved system:\n  pub   w0\n  know  w0 \u25b7 n1\n  \u03c3     X1 \u21a6 w0\n  norm  n1 \u2208 \ud835\udca9\n  \u03c3     x1 \u21a6 n1\nwith this solution (prop:syst_resolus(1), Tool.canonSol_spec):\n  X1 \u21a6 w0\n  x1 \u21a6 n1" -/
#guard_msgs in
#eval match parseProblem "pub w0\nknow w0 n1\nded X1 x1\neq x1 n1" with
  | .error e => e
  | .ok p => verdict 200 6 3 p

/-- info: "satisfiable \u2014 a standard derivation reaches this resolved system:\n  pub   w0\n  pub   w1\n  know  w0 \u25b7 n1\n  know  w1 \u25b7 n2\n  \u03c3     w2 \u21a6 w0\n  \u03c3     x3 \u21a6 w1\n  \u03c3     X2 \u21a6 enc(w0,w1)\n  norm  enc(n1,n2) \u2208 \ud835\udca9\n  \u03c3     x1 \u21a6 enc(n1,n2)\nwith this solution (prop:syst_resolus(1), Tool.canonSol_spec):\n  w2 \u21a6 w0\n  x3 \u21a6 w1\n  X2 \u21a6 enc(w0,w1)\n  x1 \u21a6 enc(n1,n2)" -/
#guard_msgs in
#eval match parseProblem
    "pub w0\npub w1\nknow w0 n1\nknow w1 n2\nded X2 x1\neq x1 enc(n1,n2)" with
  | .error e => e
  | .ok p => verdict 200 6 3 p

/-- info: "satisfiable \u2014 a standard derivation reaches this resolved system:\n  \u03c3     X1 \u21a6 p7\n  norm  p7 \u2208 \ud835\udca9\n  \u03c3     x1 \u21a6 p7\nwith this solution (prop:syst_resolus(1), Tool.canonSol_spec):\n  X1 \u21a6 p7\n  x1 \u21a6 p7" -/
#guard_msgs in
#eval match parseProblem "ded X1 x1\neq x1 p7" with
  | .error e => e
  | .ok p => verdict 200 6 3 p

/-- info: "unsatisfiable \u2014 a constraint asks for a term whose head is private and no environment rule meets it" -/
#guard_msgs in
#eval match parseProblem "ded X1 n1" with
  | .error e => e
  | .ok p => verdict 200 6 3 p

end Tool
