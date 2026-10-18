import VersoManual
import Tool.Equiv
import Tool.Decide

open Verso.Genre Manual
open Preliminaires Specification Procedure Tool

set_option pp.rawOnError true

#doc (Manual) "What is not done" =>

Nothing in the development is `sorry`ed, so everything stated above is proved. What follows is the
other half of an accurate description: the places where a *statement* is weaker than the chapter's,
or carries a hypothesis the chapter discharges in prose. Each is recorded as a numbered finding in
`PLAN-CH4.md`, and the source says so at the declaration concerned.

# §4.6's second clause

The *first* clause is proved, and with nothing assumed of the derivation. `prop:terminaison`'s
second clause — hypothesis (P), that the system a derivation reaches is polynomially bounded in the
one it starts from — holds along the derivations the construction builds, so §4.1.1's witness at
the system reached is bounded by an explicit polynomial in the input's own dag. The four hypotheses
the statement carries are arithmetic namings of that polynomial's pieces, each dischargeable by
`le_refl`.

{docstring Compute.exists_small_sol_of_sol_enum}

The statement the bound is read on top of returns the system reached rather than evaluating the
bound, and that is now a convenience rather than a gap.

{docstring exists_xSatBy_small}

What is left of §4.6 is the *second* clause, and it rests on the S-equivalence criterion below
rather than on anything in §4.6 itself.

# `Discard` as a main rule

Table 4.3 makes `Discard` a priority rule, so in the thesis' derivations it belongs to a phase's
tail. On lists the encoding has to say so, and it is said as a condition on the derivation. The
completeness construction delivers it, so the termination results hold for every derivation the
development builds; the general case stays open, a `Discard` phase being a legitimate reading of
`XStdStar`.

# The S-equivalence criterion

The forward half of `prop:syst_resolus`(2) is instantiated with one hypothesis left: the recipe the
witness puts on the `λ` side has to be a member of the equation's `⋈`-class that the frame derives
to a value in normal form. Its *positional* half — legality where the test's surviving constraint
stands — is a theorem about what the search reaches, and the other two parts are decided per run by
the tool. What is not proved is the general invariant behind them: that every equation a system
carries has such a member. It holds at the one place the procedure creates an equation, it travels
along a derivation, and read at a solution it is exactly what the forward half asks.

{docstring XEqnsVis}

{docstring XEqnsVis.atSol}

What the travel owes is two clauses of one kind, and the first of them is *false* as stated: an
initial system carries no normalisation condition, so "the value is one `Φ^𝒩` keeps" collapses
there to "closed and reduced", which a frame publishing one non-ground value twice refutes at its
first `Discard`. So the demand itself is the open end — what the criterion needs is that *some*
value the frame derives the closed side to be normal *under the solution*, with `Φ^𝒩` kept as the
sufficient condition the other rules supply.

{docstring XEqnsVisOwed}

{docstring exists_xSol_not_sol_of_equivFind_of_tests}

The *backward* half is not instantiated: three of its hypotheses are still the thesis' own
assumptions, which is why a negative answer from the tool reports inclusion through that half
rather than outright.

# The executable's signature

The signature the tool runs on is fixed, rather than read from the input. A signature parser would
make the `Signature` value depend on the input, and every instance the procedure needs — the kinds,
the decidability of being public, the fresh supply — would have to be built alongside it. That is
engineering with no proof content, and it is deliberately left for later.
