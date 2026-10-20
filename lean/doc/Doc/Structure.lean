import VersoManual
import Procedure.Inclusion

open Verso.Genre Manual
open Preliminaires Specification Procedure

set_option pp.rawOnError true

#doc (Manual) "Data structure: extended constraint systems" =>

A system is a *chronological list* of items. That is the one design decision the rest of the
encoding follows from, and it is not the thesis': the thesis attaches an _arity_ to every
second-order variable and states its conditions as `maxpar(M), maxar(M) ≤ ar(X)`. Chapter 3 instead
reads arity by _position_ — the arity of a second-order variable is the number of `pub` items
before it — and this development keeps that reading at chapter 4 as well.

What the position buys is that several of the thesis' side conditions become structural. `Project`'s
and `Fail`'s two arity conditions collapse into "the recipe is legal at this point"; `Coalesce`'s
`ar(X₁) ≤ ar(X₂)` becomes "`X₁`'s item comes first"; and §4.3's stratification invariant becomes a
condition on the list.

# Items and systems

{docstring XItem}

{docstring XSystem}

## The selectors

An item is read through a handful of `Option`-valued selectors, and every set of variables the
procedure speaks of is one of them collected along the list.

{docstring XItem.par}

{docstring XItem.dedVar}

{docstring XItem.bound}

{docstring XItem.intro}

## What a system mentions

{docstring xPars}

{docstring xDed}

{docstring xBound}

{docstring xIntro}

{docstring xVars}

The four nest: a parameter and a constraint's variable are variables the system *binds*, a bound
variable is one it introduces, and an introduced variable is one it mentions. Every freshness
condition in the development is spent along that chain.

{docstring xPars_subset_xBound}

{docstring xDed_subset_xBound}

{docstring xBound_subset_xIntro}

# Arities, read as positions

{docstring nPars}

{docstring parLevel}

{docstring dedLevel}

{docstring maxpar}

{docstring maxar}

The two readings of "legal at this position" agree, which is what lets the positional encoding
discharge the thesis' arity conditions.

{docstring subset_xPars_iff_maxpar_le}

# Recipes, facts and deduction

{docstring RecipeIn}

{docstring XRecipe}

{docstring XRecipeOpen}

{docstring XFact}

{docstring xFacts}

{docstring xFactsSyn}

{docstring XDed}

Over a frame, deducibility _is_ evaluation — which is why no search over the facts is needed
anywhere except at `Discard`, the one rule that guesses a recipe.

{docstring xEval}
