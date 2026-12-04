import VersoManual
import Procedure.Inclusion

open Verso.Genre Manual
open Preliminaires Specification Procedure

set_option pp.rawOnError true

#doc (Manual) "Questions: satisfiability and S-equivalence" =>

Chapter 3 is where the two questions are asked, and chapter 4 answers them. This section is the
part of it the procedure reads: the signature's partition into public symbols and names, values,
intruder constraint systems and their solutions, S-equivalence, and the bridge from a chapter-3
system to the extended systems the procedure works on.

The `Specification` library is considerably larger than this — the applied-pi calculus, its
concrete and symbolic semantics, trace equivalence and the safety properties, the decidability
results of §3.5 and the 3-SAT reduction of §3.6 — but only the interface the procedure reads is
described here.

# Public symbols, names and values

{docstring Kinds}

{docstring PubTerm}

{docstring Val}

A value is one term per *component*. With `ι = Unit` it is a term, which is the thesis' §3.1.1; with
`ι = Bool` it is a double term `diff[u₁,u₂]`, which is §3.1.4. Chapter 3 shares its calculus and
symbolic semantics across both via `ι`, and projects bi-processes to single-component systems
(`CSystem S α Unit`) via `csFst` and `csSnd`. Chapter 4 starts from `CSystem S α Unit` (`ofCSystem`,
`ofCSystemW`) and works directly on plain terms `Term S α τ`, with no component index.

# Intruder constraint systems

{docstring Item}

{docstring CSystem}

{docstring SysWF}

Like an extended system, a chapter-3 system is a *chronological list*, and the arity of a
constraint's second-order variable is the number of `pub` items before it. That reading is
chapter 3's own, and chapter 4 keeps it rather than attaching an arity to each variable.

# Solutions, in chapter 3's sense

{docstring Runs}

{docstring Sol}

{docstring Satisfiable}

# S-equivalence of two systems

{docstring CEquiv}

{docstring sTest}

{docstring SEquivAt}

{docstring SEquiv}

The test is what makes the second question an instance of the first: appending `sTest x y` to both
systems turns "the solution sets are included" into a question about one system, which is why the
tool runs the same search in both modes.

# From chapter 3's systems to chapter 4's

The two chapters do not work on the same object. Chapter 3 asks its questions about a constraint
system `Σ = Φ; 𝒞` — a frame and some constraints. Chapter 4's rules act on an _extended_ system,
which carries more: the environment rules the frame's values are published by, the records of the
substitution built so far, the normalisation conditions, and the equations a derivation collects.

So the procedure never runs on the system a question is asked about — it runs on an encoding of it,
and what a verdict means depends on that encoding being faithful. Below are the encoding and the
two facts that make it so: the encoded system is well formed, and it is satisfiable exactly when
the original is.

{docstring ofItem}

{docstring ofCSystem}

{docstring xSysWF_ofCSystem}

{docstring xSatisfiable_ofCSystem}

A `pub` item becomes *two* items — the parameter it declares, and the environment rule that
publishes its value — and that split is what lets `Discard` remove a published rule without
renumbering the arities after it. A constraint `X ▷? x` keeps chapter 3's reading, where the
second-order variable is named by the variable it deduces; §4.1 wants the two kinds separated, and
`ofCSystemW` is the reading that separates them.

{docstring ofCSystemW}
