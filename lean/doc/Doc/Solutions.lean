import VersoManual
import Procedure.Inclusion

open Verso.Genre Manual
open Preliminaires Specification Procedure

set_option pp.rawOnError true

#doc (Manual) "Solutions of an extended system" =>

`def:solutions_sce` defines a solution of an extended system; `def:std_deriv` weakens it to a *weak*
solution, which asks deducibility modulo the theory rather than on the nose, relaxes the records of
`σ` to `=_E`, and drops the normalisation conditions. Here the two are one definition with a `weak :
Bool` flag, because almost every lemma holds of both and the few that do not say which they mean.
The flag is not a convenience: `Project`'s soundness holds only up to `=_E`, so the weak reading is
what the soundness argument actually travels in.

# What an item asks

A system is an ordered list, and an item's second-order variable takes its arity from its position,
so what an item asks of an assignment depends on *where* the item stands — matching `def:SCE`'s
ordered sequence and its component projections `comp(Σ)`.

{docstring XItemOk}

{docstring XRunsFrom}

{docstring XSatBy}

The traversal is the reason the rules are workable: a rule inserts, deletes or replaces items in
the *middle* of the list, and reading the conditions with the prefix as an accumulator makes the
effect of such a change local.

{docstring RcOk}

# Congruence the equations generate

{docstring XEqv}

The thesis defines `⋈_Ψ` through positions; here it is the congruence closure of the equations,
the way chapter 2 treats `→_R`. Reading `⋈` as a commutative symbol makes the closure symmetric.

{docstring XLinked}

# Solutions, assembled

{docstring XSol}

{docstring XSol.weaken}
