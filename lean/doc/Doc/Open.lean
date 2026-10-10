import VersoManual
import Tool.Equiv

open Verso.Genre Manual
open Preliminaires Specification Procedure Tool

set_option pp.rawOnError true

#doc (Manual) "What is not done" =>

Nothing in the development is `sorry`ed, so everything stated above is proved. What follows is the
other half of an accurate description: the places where a *statement* is weaker than the chapter's,
or carries a hypothesis the chapter discharges in prose. Each is recorded as a numbered finding in
`PLAN-CH4.md`, and the source says so at the declaration concerned.

# §4.6's polynomial bound

`prop:terminaison`'s second clause — that the system a derivation reaches is polynomially bounded
in the one it starts from — is not proved. The consequence is visible in the criterion: it returns
the system reached rather than evaluating a bound on it.

{docstring exists_xSatBy_small}

# §4.5's rule set

§4.1's rules each ask for a *fresh instance* of a rule of `ℛ`, so the set a step's membership
premise is read in is the renaming closure. §4.5's measure and its reservations, on the other hand,
are about the finite `ℛ` itself. The two have to be two parameters of the termination argument and
are at present one, which is what stands between the finite cover and the derivations the criterion
is about.

{docstring sol_iff_exists_resolved}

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
carries has such a member. It holds at the one place the procedure creates an equation, and what is
owed is its travel along a derivation.

{docstring XEqnsVis}

{docstring exists_xSol_not_sol_of_equivFind_of_tests}

The *backward* half is not instantiated: three of its hypotheses are still the thesis' own
assumptions, which is why a negative answer from the tool reports inclusion through that half
rather than outright.

# The executable's signature

The signature the tool runs on is fixed, rather than read from the input. A signature parser would
make the `Signature` value depend on the input, and every instance the procedure needs — the kinds,
the decidability of being public, the fresh supply — would have to be built alongside it. That is
engineering with no proof content, and it is deliberately left for later.
