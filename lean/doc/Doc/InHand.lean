import VersoManual
import Procedure.Segments
import Compute.Segments

open Verso.Genre Manual
open Preliminaires Specification Procedure Compute

set_option pp.rawOnError true

#doc (Manual) "The item in hand" =>

Everything so far has been about the relation `XStep` and what holds along it. This part is about
the *algorithm*, which is a different thing: the rules of `tab:proc_rules1` are stated as _patterns_
on a system — `Coalesce` reads it as two constraints on one term, `Project` as a constraint preceded
by the rules that may meet it. Every component of such a pattern is an existential — there is _some_
way of cutting the system here — and anything enumerating a system's successors has to try them all.
Here the existentials go away: the algorithm carries its own position in the system, and every rule
acts at that position.

Nothing in this part is a new relation. Each restricted rule is shown to be a step of `XStep`, so
everything the earlier parts prove of that relation holds of the algorithm without restatement —
and, in the other direction, every standard derivation is matched by a run of the algorithm, which
is what keeps §4.1's criterion applicable.

# A system, with the position in it

Two frontiers cut a system into three consecutive segments, written `seen │ fresh │ todo` in the
thesis and carried as a triple here. The concatenation is the system; the triple is the system
_together with_ where the algorithm stands in it.

{docstring XSeg}

{docstring XSeg.flatten}

{docstring XSeg.ofSystem}

What the three segments claim is not symmetric. `todo` is simply what the algorithm has not
reached. `fresh` is what is _new_ since it last passed — an item it has not yet worked on, or one
a rule has just produced. `seen` is what it has worked over, and this does *not* claim that
those items are settled: a main rule may substitute into them (`Narrowing`) or insert items before
them (`Context-1`). It claims only that *every instance of a rule reading `seen` alone has already
been considered*.

That claim is sound because of a property of the rules rather than of the segments. A rule
instance applicable to a system, all of whose items were already present and unchanged before a
step, was already applicable before that step; so each instance may be considered once, at the
step that makes the last of its ingredients new. The discipline is semi-naive evaluation's. The
only way it could fail is a side condition satisfied _now_ because something was removed — and of
the twenty-two negative premises the ten rules make of the system, twenty constrain the _name_ a
rule gives what it introduces, which is immaterial up to renaming, while the two that remain are
monotone in the right direction.

## Three moves

{docstring XSeg.push}

{docstring XSeg.retire}

{docstring XSeg.rewind}

All three leave `XSeg.flatten` alone: the position moves, the system does not. Saturation for the
pre-resolution rules is then not a quantification over the rules but a property of the state.

{docstring XSeg.Saturated}

{docstring XSeg.saturated_rewind_iff}

# The rules, with one position

A step at the item in hand applies one of `tab:proc_rules1`'s rules with the first item of `fresh`
for the constraint it acts on.

{docstring inHand}

{docstring XInHandStep}

Three of the four need a construction and a lemma: the construction says where the rule's output
goes relative to the frontiers, and the lemma says that flattening it is a step of `XStep`.

{docstring xStep_coalesceSeg}

{docstring xStep_imitateSeg}

{docstring xStep_projectSeg}

`Coalesce` searching only `seen` for its partner loses nothing, because the rule keeps the
constraint of smaller arity: of two constraints on one term it is always the later that is
resolved, and a partner still in `todo` will find this one in `seen` when the algorithm reaches
it. `Project`'s search for an environment rule, by contrast, *cannot* be localised — the arity
discipline bounds the _recipe_, not the position of the rule carrying it, so a rule standing after
a constraint may meet it, which a `Context-1` step is free to bring about.

{docstring XInHandStep.sound}

# Runs, and the two phases

{docstring XInHandStar}

{docstring XInHandStar.toPreStar}

That is the whole of soundness: a run of the algorithm _is_ a run of the pre-resolution rules, so
§4.4's invariants and §4.5's termination apply to it unchanged.

{docstring XInHandDeriv}

{docstring XInHandDeriv.toTransStar}

## Why completeness is inherited rather than re-proved

The question §4.1's criterion asks is `prop:completude`'s: that for every solution of the initial
system the algorithm reaches a resolved system preserving it. Against _that_ question the
restriction costs nothing, and for a reason already in the relation — during the rules `retire`
carries no guard, so any item can be brought into hand, and the algorithm can follow any standard
derivation step for step.

{docstring XInHandStar.toSplit'}

{docstring exists_inHandStar_of_preStar}

{docstring exists_inHandDeriv_of_stdStar}

It is worth being precise about what is _not_ claimed. The algorithm does not reach the same
systems an unrestricted search reaches, and nothing needs it to: measured, on a system where
`Project` records a binding it reaches strictly fewer, because records are appended at the end and
so accumulate in the order the steps fired. What it reaches is the same *solutions* — one system
per answer, where the unrestricted search explores a factorial number of orderings of the same
work.

# The drain

A phase ends with the rules exhausted, and the invariant §4.1 wants holds of nothing yet: `retire`
was unguarded. So the algorithm rewinds to the start and walks through once with the guard on.

{docstring XInHandRun}

{docstring xPreResolved_append}

The guard asks nothing at all of an item other than a deduction constraint — no other kind has a
right-hand side or covers a variable — and of a constraint `X ▷? t` exactly two local, decidable
things: that `t` be a variable, and that no constraint of `seen` ask for that same variable. Both
are what "no rule applies" gives, which is `lem:preres_sat`'s two halves localised to the item in
hand.

{docstring varRhs_of_no_xStep_at}

{docstring exists_coalesce_of_covered}

{docstring exists_inHandRun_drain}

{docstring XInHandRun.preResolved}

{docstring exists_complete_run}

## Why the frontier never has to come back

Three rules reach into `seen` — `Narrowing` replaces a term throughout, `Project` applies a
first-order unifier to the whole system, and the two `Context` rules insert at a position of their
choosing — so each appears to owe a rewind of whatever suffix of `seen` it disturbed. No local
guard removes the debt for `Project`: a _ground_ constraint in hand can still have a `Project`
whose unifier reaches `seen` through the environment rule's own value.

The debt is never called, because nothing depends on `seen` until the rules are exhausted and the
drain then starts from `seen` empty. So the only rewind the algorithm uses is the one that empties
`seen` outright, at a phase boundary — which is also where the main rules are applied, there being
then no item for a replacement to reach, no value for a unifier to move and no position to insert
before.

{docstring XSeg.seen_eq_of_narrows_free}

{docstring rewind_contextSeg}

{docstring xDiscardStep_block₁}

# Termination

The measure is the chapter's, with the position's contribution appended: a priority step decreases
§4.5's measure, and when it does not fire, a `push` or a `retire` decreases the position's.

{docstring XSeg.meas}

{docstring XSeg.meas_lt_of_prioStep}

{docstring XSeg.meas_lt_of_push}

{docstring XSeg.meas_lt_of_retire}

# The computable restriction

`Compute.preSteps` enumerates every rule at every position; the algorithm's enumerator takes the
principal item to be the one in hand.

{docstring segPreSteps}

{docstring segPreSteps_of_saturated}

{docstring segPreSteps_subset}

{docstring segPreSteps_sound}
