import VersoManual
import Tool.Decide
import Procedure.Backward
import Compute.Size

open Verso.Genre Manual
open Preliminaires Specification Procedure Tool

set_option pp.rawOnError true

#doc (Manual) "Scope and formalisation notes" =>

Nothing in the development is `sorry`ed, and the executable's verdicts assume nothing of the input
or rewrite system beyond what the tool itself decides. This final section records what lies outside
the formalisation's scope and notes the few places where a Lean statement's formulation differs
slightly from the thesis' prose.

# Outside the formalisation's scope

Part II of the thesis (chapters 5 and 6, computational soundness) is outside the scope of this
development, as are complexity-class statements that require a formal model of computation (in
chapter 3, the 3-SAT reduction is formalised as a polynomial-size construction in `Specification/`
rather than a Turing-machine complexity claim).

Inside chapter 4 itself, every numbered statement is proved and cited from the Lean source, bar two:

: `th:decision`

  The chapter's complexity theorem — satisfiability of intruder constraint systems in NP and
  S-equivalence of positive systems in co-NP — is a statement about a model of computation, which
  this development does not introduce. Every mathematical ingredient it rests on is proved: the
  polynomial size bound `cor:taille_poly`, the termination and size bounds of `prop:terminaison`,
  and both small-witness clauses of `prop:resume`.

: `th:deduc_equiv_stc`

  Abadi and Cortier's PTIME procedure for deduction and static equivalence is cited from the
  literature rather than proved in the thesis itself, and enters as a hypothesis where §4.6 uses it.

# Notes on specific statements

## Small-witness bounds (§4.6)

Both clauses of `prop:resume` are proved at an arbitrary signature and subterm-convergent theory.
The first clause bounds the witness' dag by an explicit polynomial in the input's size whose
coefficients depend on `ℛ` only through the size of its own dag.

{docstring Compute.exists_small_sol_of_sol_poly}

The second clause rests on the backward half of the S-equivalence criterion: a failure of inclusion
yields a witness that weakly solves the first system, whose dag is bounded and whose symbols belong
to the input, the rules, or public constants, and that either fails to solve the second system or
carries an equation of the leaf that fails in that frame.

{docstring Procedure.small_sol_alternative_of_derivation}

{docstring Compute.exists_leaf_linked_of_sol}

One minor formulation detail remains on this second clause: the thesis asks for the binders of the
leaf's equations to be fresh for the second system. Because the enumerators' steps are *covered*
only up to a renaming fixing the old variables, freshness for the second system is not read off an
arbitrary covered derivation; the tool discharges it by α-renaming the leaf's binders into a fresh
block above both systems.

## `Discard` as a main rule

§4.4 makes `Discard` a priority rule, so in the thesis' derivations it belongs to a phase's tail.
In Lean, `XStdStar` syntactically allows a `Discard`-headed phase, so the termination lemmas carry
a side condition excluding such phases; the completeness construction always produces derivations
without them, so all termination and decision results hold unconditionally for every derivation the
development builds.

## S-equivalence criterion (`prop:syst_resolus`(2))

The forward half of `prop:syst_resolus`(2) is proved with no extra hypotheses: it exhibits a
solution of the *initial* system that the second system misses by re-pointing the test pair to the
failing equation's two closed sides, using a free public symbol to carry equations of another sort
into the test pair's sort (the one place the chapter's extra convention on the signature is spent).

{docstring exists_sol_not_sol_of_eqn}

{docstring exists_sol_not_sol_of_eqn_app}

As the thesis' own remark after `prop:syst_resolus` points out, asking for that witness at the
*resolved* system rather than the initial one does not hold in general, because the sides of an
equation `Discard` records may compute a reducible value violating `𝒩`. The decision procedure
needs only the initial-system witness above, together with the backward half proved in
`Procedure/Backward.lean`.
