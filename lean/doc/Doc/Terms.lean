import VersoManual
import Procedure.Inclusion

open Verso.Genre Manual
open Preliminaires Specification Procedure

set_option pp.rawOnError true

#doc (Manual) "Terms, rewriting and unification" =>

Chapter 2's material, as far as chapters 3 and 4 read it. Two choices made here are felt
everywhere above.

*Terms are intrinsically sorted.* `Term S α τ` is the type of terms of sort `τ`, so sort
correctness is not a predicate to carry but a typing judgement, and a rule, an equation or a
substitution cannot be ill-sorted by construction.

*Substitutions are total.* A `Subst` is a sort-preserving function on variables, so the thesis'
bookkeeping about domains, supports and finiteness disappears — and where the support *is* the
point, as in §4.1's conventions on the unifiers, it is said explicitly rather than assumed.

# Signatures, sorts and symbols

{docstring Preliminaires.Signature}

{docstring Preliminaires.Term}

{docstring Preliminaires.Subst}

The designated constant `cst` is chapter 4's `c_τ`. It is a *field* of the signature rather than a
hypothesis because the `Context-1` rule names it: a rule free to pick its own closed public recipe
each time would branch infinitely.

# Rewriting

{docstring Preliminaires.Rule}

{docstring Preliminaires.Rules}

{docstring Preliminaires.Step}

{docstring Preliminaires.Conv}

{docstring Preliminaires.Normal}

{docstring Preliminaires.Confluent}

{docstring Preliminaires.Terminating}

{docstring Preliminaires.SubtermProperty}

{docstring Preliminaires.SubtermConvergent}

Subterm-convergence is the standing assumption on the intruder theory, and it is what makes
deducibility decidable at all.

# Dag of a term

{docstring Preliminaires.Term.subterms}

The *distinct* subterms of a term, as a set rather than a multiset. §4.5's first and fourth
measure components count them, §3.5's resource bounds read them, and §2.2's unifier is proved to
build its images out of them — three places far enough apart that the dag sits upstream of all
three.

# Unification

{docstring Preliminaires.Unifies}

{docstring Preliminaires.Mgu}

{docstring Preliminaires.exists_mgu}

What `exists_mgu` delivers beyond most generality is what chapter 4 spends: the unifier is
idempotent, its support and its images stay inside the problem's variables — §4.1's convention that
the algorithm creates no variables — and every node of an image is an *instance* of a node of the
problem.

{docstring Preliminaires.MguClosed}

{docstring Preliminaires.MguClosed.of_mgu}

That last one is not a property of the algorithm but a theorem about most general unifiers, which
is what lets §4.5's bound `|Σμ|¹_st ≤ |Σ|¹_st` be read at whichever unifier a rule records.

# Fresh rules issued from a rule set

{docstring Preliminaires.renClosure}

§4.1's rules each ask for a "règle fraîche issue de `ℛ`" — a rule of `ℛ` with its variables renamed
fresh for the system. Reading that as a *rule set* rather than as a side condition makes the
renaming convention a theorem, and it costs nothing: `Step (renClosure R)` is literally `Step R` as
a relation, so normality, the theory, confluence, termination and the subterm property all transfer
both ways.
