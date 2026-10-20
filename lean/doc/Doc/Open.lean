import VersoManual
import Tool.Equiv
import Tool.Decide
import Procedure.Backward
import Compute.Size

open Verso.Genre Manual
open Preliminaires Specification Procedure Tool

set_option pp.rawOnError true

#doc (Manual) "What is not done" =>

Nothing in the development is `sorry`ed, so everything stated above is proved. What follows is the
other half of an accurate description: the places where a *statement* is weaker than the chapter's,
or carries a hypothesis the chapter discharges in prose. Each is described in full below, and the
docstring of the declaration concerned says the same thing where the declaration is used.

# §4.6's second clause

The *first* clause is proved, and with nothing assumed of the derivation. `prop:terminaison`'s
second clause — the size bound, that the system a derivation reaches is polynomially bounded in the
one it starts from — holds along the derivations the construction builds, so §4.1.1's witness at
the system reached is bounded by an explicit polynomial in the input's own dag. The four hypotheses
the statement carries are arithmetic namings of that polynomial's pieces, each dischargeable by
`le_refl`.

{docstring Compute.exists_small_sol_of_sol_enum}

And with the polynomial given rather than named, which is the clause as the thesis states it — the
witness' dag bounded by a polynomial in the input's *size*, whose coefficients depend on the rewrite
system only through the size of its own dag.

{docstring Compute.exists_small_sol_of_sol_poly}

The statement the bound is read on top of returns the system reached rather than evaluating the
bound, and that is now a convenience rather than a gap.

{docstring exists_xSatBy_small}

The *second* clause holds at the chapter's level too, at an arbitrary signature and
subterm-convergent theory, and it rests on the S-equivalence criterion below — on that criterion's
*backward* half, read contrapositively — rather than on anything in §4.6 itself. A failure of
inclusion gives a witness that weakly solves the first system, whose dag is bounded and whose
symbols are the input's, the rules' or public constants, and which satisfies the clause's
alternative: either it fails to solve the second system, or it carries an equation of the leaf that
fails in that frame.

{docstring Procedure.small_sol_alternative_of_derivation}

The leaf it speaks of is produced from the chapter's hypotheses on `ℛ` alone.

{docstring Compute.exists_leaf_linked_of_sol}

What the clause asks beyond those is what the thesis asks: the binders of the leaf's equations
fresh for the second system. Those cannot be read off the derivation, and the reason is precise —
the enumerators' steps are *covered* rather than enumerated, covering is only up to a renaming
fixing the old names, so a covered derivation may name its new variables anywhere. The tool meets
the conditions by computing a leaf whose binders are an α-renamed block above both systems.

# `Discard` as a main rule

Table 4.3 makes `Discard` a priority rule, so in the thesis' derivations it belongs to a phase's
tail. On lists the encoding has to say so, and it is said as a condition on the derivation. The
completeness construction delivers it, so the termination results hold for every derivation the
development builds; the general case stays open, a `Discard` phase being a legitimate reading of
`XStdStar`.

# The S-equivalence criterion

The forward half of `prop:syst_resolus`(2) exhibits a solution of the *initial* system that the
second system misses, and it is proved: the witness re-points the test pair to the equation's two
closed sides, which the `Φ₀`-correctness of `Ψ` equates in the first frame and the criterion
separates in the second. An initial system carries no normalisation condition — `𝒩` is empty — so
nothing is asked of the value either side computes, and the tool's negative S-equivalence verdict
carries no hypothesis about the witness.

{docstring exists_sol_not_sol_of_eqn}

The test pair has one sort and the equations are sorted, so an equation of another sort is carried
over by a free public symbol into the pair's own — the one place the chapter's extra
convention on the signature is spent: a free public symbol into the test pair's sort from every
other sort.

{docstring exists_sol_not_sol_of_eqn_app}

A *stronger* reading asks for a witness at the resolved system itself, and the thesis' remark after
the proposition says that one does not exist in general: the sides of an equation `Discard` records
may compute a reducible value, which a test pair that `𝒩` asks to be normal cannot take. The
invariant behind that reading is `Ψ`'s visibility — it holds at the one place the procedure creates
an equation, it travels along a derivation, and read at a solution it is exactly what the stronger
reading asks.

{docstring XEqnsVis}

{docstring XEqnsVis.atSol}

What the travel owes is two clauses of one kind, and the first of them is *false* as stated: an
initial system carries no normalisation condition, so "the value is one `Φ^𝒩` keeps" collapses
there to "closed and reduced", which a frame publishing one non-ground value twice refutes at its
first `Discard`. That is the open end of the stronger reading, not of the chapter's.

{docstring XEqnsVisOwed}

{docstring exists_xSol_not_sol_of_equivFind_of_tests}

That reading of the criterion is the older equivalence mode's. The decision's route proves the
*backward* half as well, in the form the criterion needs, and discharges every one of its
conditions, so a negative answer is inclusion outright; what the thesis' own proof organises
through its replacement `κ` is a different form, and one the criterion's test does not produce.

# The two statements with no Lean proof

Every numbered statement of chapter 4 is cited from the Lean source that proves it, bar two, and
neither is an omission.

`th:decision`, the chapter's own theorem, says that satisfiability of intruder constraint systems
is in NP and S-equivalence between positive systems in co-NP. That is a statement about a model of
computation, and this development has none: it proves what the theorem rests on — the polynomial
size bound `cor:taille_poly` and both small-witness clauses of `prop:resume` — and stops there.

`th:deduc_equiv_stc` is Abadi and Cortier's PTIME procedure for deduction and static equivalence,
cited from the literature rather than proved, and it enters as a hypothesis where §4.6 uses it.

# The executable's signature

The signature the tool runs on is fixed, rather than read from the input. A signature parser would
make the `Signature` value depend on the input, and every instance the procedure needs — the kinds,
the decidability of being public, the fresh supply — would have to be built alongside it. That is
engineering with no proof content, and it is deliberately left for later.
