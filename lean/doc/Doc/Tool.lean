import VersoManual
import Tool.Equiv
import Tool.Main

open Verso.Genre Manual
open Preliminaires Specification Procedure Compute Tool

set_option pp.rawOnError true

#doc (Manual) "The executable" =>

Everything above is a `Prop` or a `Set`. The executable is the same procedure as a `Bool`, an
`Option` or a `List`, with a soundness proof tying each computation back to the relation it decides
— and, where the procedure's completeness needs it, a completeness proof too.

It is built in layers, each one closed before the next opens:

: layer 0

  decidable equality and finite sets, so that a rule's side conditions can be *tested*

: layer 1

  the oracle: rewriting, matching, normal forms and convertibility modulo `E`

: layer 2

  first-order unification, §2.2's algorithm, with the orientation convention the two `Context`
  rules need

: layer 3

  one enumerator per rule, each proved to list the step the chapter takes

: layer 4

  the search: the stopping condition, and a traversal of the phases over §4.5's measure — total,
  with no bound anywhere

: layer 5

  the executable — a parser, a printer, a fixed signature, and two verdicts

# Deciding resolvedness

{docstring resolvedTest}

# The search

{docstring searchFirst?}

{docstring searchFirst?_sound}

{docstring searchFirst?_isSome}

Soundness is what the *satisfiable* verdict rests on; `searchFirst?_isSome` is the other direction,
and it is what makes a negative answer mean unsatisfiable rather than "not found".

# The second mode: S-equivalence

The question is inclusion of solution sets, and the tool asks it by appending a test pair to the
first system and running the same search. What it looks for in the system the search stops on is an
equation of `Ψ` that fails in the *second* system's frame.

{docstring encodedTest}

{docstring equivTest?}

{docstring equivTest?_sound}

{docstring refutes}

{docstring equivFind?}

# What the tool decides rather than assumes

`prop:syst_resolus`(2)'s forward half has sixteen hypotheses. Fifteen come from the construction of
the question. The sixteenth is a condition on the recipe the witness puts on the `λ` side, and it
is three statements about a term the tool has in hand — so the tool decides them.

{docstring dedNormTest?}

{docstring dedNormTest?_sound}

{docstring recipeTest}

{docstring witnessTest}

{docstring exists_xSol_not_sol_of_equivFind_of_tests}

# The verdicts

{docstring verdict}

{docstring inclusionVerdict}

Each verdict names the lemmas it rests on, so that what the run has proved and what it is still
assuming can be read off the output. The second one runs no bounded search: the leaf test sits
inside the search's own recursion, so a negative answer names the leaf the rules reached and the
test that failed at it.

{docstring failMessage}
