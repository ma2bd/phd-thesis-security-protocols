import VersoManual
import Procedure.Inclusion

open Verso.Genre Manual
open Preliminaires Specification Procedure

set_option pp.rawOnError true

#doc (Manual) "Transformation rules" =>

`tab:proc_rules1`'s four rules act on the deduction constraints; `tab:proc_rules2`'s six act on
everything else. The split is not presentational: §4.4's priority order puts the first four *above*
the last six, so a derivation is a sequence of *phases*, each one main rule followed by a run of the
priority rules, and almost every statement in the chapter is read along a phase rather than along a
step.

# Pre-resolution rules

An environment rule of the system — the thesis' `Φ`, the frame together with everything the
procedure has derived — is one kind of item, which is what lets `Discard` remove a derived rule
without renumbering the arities after it.

{docstring XRule}

{docstring XStep}

`Fail` is the one rule with no target: a constraint that no rule of the frame meets and no public
symbol can build is unsatisfiable, so the relation's second argument is an `Option` and `Fail` is
its `none`. Every other rule of the development is a relation between two systems.

# Main rules

{docstring XMainStep}

## One rule at a time

A hypothesis `XMainStep R Γ Γ'` cannot be taken apart without answering for the other five rules,
and three of the six carry enough theory of their own to be worth separating. Each of these is one
constructor of `XMainStep` with its premises named, interchangeable with it in both directions.

{docstring XNarrowStep}

{docstring XContext₁Step}

{docstring XContext₂Step}

# Priority order, and standard derivations

§4.4 reads the priority rules of a standard derivation as `tab:proc_rules1`'s *together with*
`Discard`. §4.4 needs that reading: saturation for all four is what gives `lem:comp_prio` its
property (a), that no environment rule asks for a bare variable.

{docstring XPrioStep}

{docstring XPreStar}

{docstring XPrioStar}

A phase runs the pre-resolution rules to saturation and *then* `Discard`, in that order, which is
why `Discard` also has a run of its own: it removes a rule, so the transfer that
`cor:appl_relate` to `cor:appl_narrowing` rest on — every rule of the new system is the image of
an old one — is not available across it.

{docstring XDiscardStep}

{docstring XDiscardStar}

{docstring XStdStar}

So a standard derivation is read as: an opening run of priority rules, then a phase for each main
rule. The priority order is two levels and no more — the four pre-resolution rules above `Discard`,
`Discard` above the five main rules — and that is all this encoding represents: `XStep` carries the
four as unordered constructors and `XPrioStep` has exactly two. No order among the four is needed,
saturation of the pool being what §4.4 reads. The stopping condition belongs with §4.5's
termination, the only place that reads it.

# Where a derivation stops

A phase begins at a *pre-resolved* system and the run that closes it goes on until the system is
pre-resolved again; a derivation stops when the system is *resolved*, which is the test the search
applies.

{docstring XPreResolved}

{docstring XPrioResolved}

{docstring XResolved}

The two readings of pre-resolvedness — a condition on the items, and "no pre-resolution rule
applies" — are tied together by `xPreResolved_iff`, which is what lets the search decide the
condition and the proofs use the rules.

{docstring xPreResolved_iff}
