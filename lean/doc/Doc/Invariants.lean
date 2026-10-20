import VersoManual
import Procedure.Inclusion

open Verso.Genre Manual
open Preliminaires Specification Procedure

set_option pp.rawOnError true

#doc (Manual) "Invariants a derivation carries" =>

§4.3 is a sequence of invariants, each preserved by all ten rules. On a chronological list most of
them become conditions on the order, which is where the positional encoding pays: a recipe is legal
*where it stands*, and "where it stands" is a prefix of the list.

# Well-formedness

{docstring XItem.RecipesOk}

{docstring XSysWF}

The relation is built by `snoc` rather than `cons`, matching the order the conditions are read in:
an item is well formed in the system that *precedes* it.

# Proposition 4.19

{docstring XRuleOk}

{docstring XItem.StratOk}

{docstring XStrat}

The thesis states this invariant in the pre-order — every variable of an environment rule `M ▷ t`
is covered by a constraint `X ▷? t'` with `X ⪯ M`. For an initial system the two agree, every
recipe there being a parameter; for a rule `Context-1` derives they are different statements, and
the sharp one is what §4.3.5 and §4.4 use.

# What is not pre-resolved is normalised

{docstring XNpsOk}

# Definition 4.1's condition on `σ`

{docstring XSigmaOk}

{docstring XValsOk}

# Positional conditions

These two are what the arity-by-position reading costs, and they are cheap: no rule removes or
reorders a `pub` item, so no rule changes the arity of a constraint it keeps.

{docstring XLevelsOk}

{docstring XRecordOk}

# Four conditions §4.5 reads the measure under

Not every invariant above is needed to read the termination measure. Four of them are, and those
four are about the system alone rather than about a step — which is what lets a step carry them
with no hypothesis of its own.

{docstring XSysOk}
