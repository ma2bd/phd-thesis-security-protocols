import VersoManual
import Procedure.Contract
import Procedure.Inclusion
import Procedure.ClosureCover

open Verso.Genre Manual
open Preliminaires Specification Procedure

set_option pp.rawOnError true

#doc (Manual) "Results: soundness, completeness, termination" =>

Chapter 4 proves the procedure sound, complete and terminating, and joins the three into a decision
procedure. This section states what the development has, in the order the chapter does.

Ten of these statements are pinned with `#guard_msgs` in `Procedure/Contract.lean`, so a refactor
that weakens one breaks that file rather than passing unnoticed. The pinned ones are soundness,
completeness and §4.1's criterion, together with the three statements chapter 3 contributes; the
termination results are proved but not pinned.

# Soundness

A resolved system the procedure reaches has only solutions the original system had.

{docstring sol_of_resolved_stdStarW}

{docstring xSatisfiable_of_resolved_derivation}

# Completeness

`prop:completude`: from a solution of an initial system, a standard derivation to a resolved system
the same solution satisfies.

{docstring exists_resolved_of_initial_renClosure}

{docstring exists_resolved_of_initial}

The two differ in the rule set the derivation is read over. §4.1's rules each ask for a *fresh
instance* of a rule of `ℛ`, so the set a step's membership premise is read in is the renaming
closure, over which §4.1's renaming convention is a theorem rather than a hypothesis.

# Soundness and completeness together

{docstring sol_iff_exists_resolved}

{docstring xSatisfiable_ofCSystem}

This is the decision procedure of §4.6's first paragraph in the only form the development states
it: the search space is the systems a standard derivation reaches, and the test is resolvedness.

# Witness a resolved system has

{docstring canonFrom}

{docstring xSatBy_canonFrom}

{docstring exists_xSatBy_small}

# Termination

{docstring wellFounded_xTermPhase}

{docstring exists_finite_cover_stdStar}

Well-foundedness and finite branching are what make the search space finite; the König step the
thesis invokes is not needed, a well-founded finitely branching relation reaching finitely many
points by the same induction that gives termination.

Both are stated at one rule set, and the derivations the criterion is about take their rules in the
renaming closure — §4.1's _fresh instance_ of a rule — while §4.5's measure and reservations are
about the finite `ℛ` itself. The two are decoupled: the relations take the step's rule set and the
measure's separately, and both results hold with the steps over the closure and everything §4.5
reads at `ℛ`.

{docstring wellFounded_xTermPhase_renClosureInj}

{docstring exists_finite_cover_stdStar_renClosureInj}

# S-equivalence: §4.1's criterion

The second question is inclusion of solution sets, which §4.6 decides by the same search with a test
pair appended. `prop:syst_resolus`(2)'s forward half turns a refuting equation of the resolved
system into a solution of the first system that the second misses.

{docstring SEquivAt}

{docstring exists_xSol_not_sol_of_eqn_cases}
