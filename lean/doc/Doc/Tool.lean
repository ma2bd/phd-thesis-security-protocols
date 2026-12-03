import VersoManual
import Tool.Main

open Verso.Genre Manual
open Preliminaires Specification Procedure Compute Tool

set_option pp.rawOnError true

#doc (Manual) "Executable: computing the verdicts" =>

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

  the executable — a parser that reads the input's own symbol declarations, a printer, a
  signature, and three verdicts (satisfiability, S-equivalence, and one-way S-inclusion)

# Deciding resolvedness

{docstring resolvedTest}

# Satisfiability over §4.5's measure

The satisfiability decision runs the total search over §4.5's termination measure with no depth or
phase bound anywhere. Soundness is what a *satisfiable* verdict rests on (together with the
canonical witness printed from the resolved system); completeness makes an *unsatisfiable* answer
mean no solution exists rather than "not found".

{docstring decideTool}

{docstring sol_of_decideTool}

{docstring canonSol_spec_decideTool}

{docstring not_sol_of_decideTool_unsat}

# S-equivalence and one-way S-inclusion

For inclusion of solution sets, the tool appends a fresh test pair to both systems and explores the
pruned search tree of the first system over §4.5's measure, testing each leaf (and its pending
equations from pruned twins) against the second system inside the recursion so search stops at the
first failing leaf. One-way inclusion (`--include`) runs one direction (requiring positivity only on
the target system); S-equivalence (`decideEquiv`) runs both directions.

{docstring inclFail?}

{docstring sol_of_includeTest}

{docstring exists_sol_not_sol_of_includeFind}

{docstring decideEquiv}

{docstring sEquiv_of_decideEquiv}

{docstring not_sEquiv_of_decideEquiv}

# Input format

A file describes a satisfiability, S-equivalence, or one-way S-inclusion problem in the thesis' own
notation, one item per line. The last
five kinds are chapter 3's items, so what a file names is the system `Σ = Φ; 𝒞` the question is
about; the procedure runs on its _encoding_.

: `fun f/2`

  declares a function symbol of arity 2, public unless followed by `[private]`. ProVerif's own
  shape is accepted too — `fun f(bitstring, bitstring): bitstring.` — with the sorts read for
  their number only, this signature having one sort. *Nothing is predeclared.*

: `pub w0 <value>`

  the frame publishes a value, named by the parameter `w0`

: `ded x1`

  a deduction constraint: the attacker must build `x1`

: `eq <value> <value>`, `neq <value> <value>`

  an equality and a disequality constraint

: `rule <term> <term>`

  a rewrite rule of `ℛ`, read as an equation of `E` as well

Terms are written as in the thesis: `g(t,u)` for a declared `g`, `x3` for a first-order variable,
`X3` and `w3` for the second-order ones and for parameters, `n3` for a name and `p3` for one of
§3.1.1's free public constants. The names and those constants need *no* declaration — they are
the two infinite supplies the specification demands, which no finite list of declarations could
give. A line beginning with `#` is a comment.

A line of three dashes or more separates *two* systems, and then the question is S-equivalence
rather than satisfiability (or one-way S-inclusion from the first system to the second when
invoked with `--include`, which requires positivity only on the second system); the rewrite rules
are read from either side.

The `Signature` the procedure runs on does *not* depend on any of this. What the procedure asks of
a symbol is that its publicity be decidable — it tests whether a symbol it is handed is public and
never enumerates the public symbols — so the signature need not be small, only large enough to hold
whatever an input declares; and it is, its symbols being a name with an arity and a kind, together
with the two infinite supplies. So a declaration picks symbols out of one fixed signature, and the
instances the procedure needs are built once.

{docstring parseProblem}

# Verdicts

{docstring verdict}

{docstring inclusionVerdict}

{docstring oneWayInclusionVerdict}

Each verdict names the lemmas it rests on, so that what the run has proved and what it is still
assuming can be read off the output. The inclusion verdicts run no bounded search: the leaf test
sits inside the search's own recursion, so a negative answer names the leaf the rules reached and
the test that failed at it.

{docstring failMessage}

# What the verdicts ask of the rewrite system

Nothing that is not tested. §4.1 fixes a convention on `ℛ` — convergent, no symbol free for the
theory it generates, and the shape conditions that make a rule a first-order rewrite rule — and
each part of it is either decided by the tool before the search or a consequence of a part that is.

: well-formedness of the input, and the subterm property of the rules

  decided outright, by `sysWFTest` and `subtermPropertyTest`

: termination of `ℛ`, no rule whose left-hand side is a variable, and no rule inventing a
  variable on its right

  *not asked at all*: the first is `prop:term_theorie_st` from the subterm property, and the other
  two follow from it because a variable has no proper subterm and a proper subterm's variables are
  among the term's

: no rule mentions one of §3.1.1's free public constants

  decided, §4.1.1's construction needing those constants free for the theory

: confluence of `ℛ`

  decided — the subterm property gives termination, so convergence is _local_ confluence, and
  that is settled by the critical pairs, one unification per overlap

: no symbol the rules mention is free for `E`

  *not asked*: §4.1 states this one without loss of generality, and
  `prop:symb_libres_syst_canoniques` is why — a canonical system contains no free symbol — so
  interreducedness is what the tool decides instead

{docstring noPcTest}

{docstring noPc_of_test}

{docstring confluenceTest}

{docstring confluent_of_confluenceTest}

{docstring not_confluent_of_confluenceTest}

The test is exact in both directions, so a negative answer is a refutation and not merely a failed
comparison.

{docstring Preliminaires.confluent_iff_criticalPairsJoinable}

{docstring Compute.interreducedTest}

{docstring noFree_of_tests}
