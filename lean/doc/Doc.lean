import VersoManual

import Doc.Notation
import Doc.Numbers
import Doc.Terms
import Doc.Questions
import Doc.Structure
import Doc.Rules
import Doc.Solutions
import Doc.Invariants
import Doc.Theorems
import Doc.InHand
import Doc.Tool
import Doc.Open

open Verso.Genre Manual

set_option pp.rawOnError true

#doc (Manual) "Deciding Intruder Constraint Systems, Formalised" =>

%%%
shortTitle := "Deciding Intruder Constraint Systems"
%%%

This manual describes a Lean 4 formalisation of the symbolic decision procedure of chapter 4 of a
PhD thesis: the procedure that decides satisfiability of _intruder deducibility constraints_ modulo
a subterm-convergent rewrite system, and with it inclusion of the solution sets of two such
systems — static equivalence.

It describes the code *as it is*. Every declaration named here is a reference the build checks:
rename a definition and this manual stops compiling. Every description of a declaration is its own
docstring, pulled from the source, so the two cannot drift apart.

The first two parts are for looking things up: the *notation*, the thesis' glyphs against the names
the sources use, and the *thesis numbers*, which every citation below needs. Citations name a
result by its label — `prop:completude` rather than a number — because a number moves
whenever a chapter gains a result and a label does not; the second part is the table back.

# What the development contains

Five libraries, in dependency order.

: `Preliminaires`

  Terms over a many-sorted signature, rewriting, convertibility, free symbols, and the renaming
  closure of a rule set. Chapter 2's material, as far as chapter 4 needs it.

: `Specification`

  Chapter 3: the applied-pi calculus, its concrete and symbolic semantics, trace equivalence and
  the safety properties, §3.5's decidability results and §3.6's 3-SAT reduction. This is the layer
  the _questions_ are asked at — satisfiability of an intruder constraint system, and
  S-equivalence of two — and the part of it the procedure reads is described below. The rest of
  that library is outside this report's subject.

: `Procedure`

  Chapter 4: the extended constraint systems the procedure works on, its ten rules, the priority
  order that makes a derivation _standard_, the invariants a derivation carries, the two
  lexicographic measures, and the two decision criteria.

: `Compute`

  The computable counterparts. Everything in `Procedure` is a `Prop` or a `Set`; everything here is
  a `Bool`, an `Option` or a `List`, with a soundness proof tying it back — and, where the
  procedure's completeness needs it, a completeness proof too.

: `Tool`

  The executable: a parser, a printer, a concrete signature, and three verdicts (satisfiability,
  S-equivalence, and one-way S-inclusion).

## What the build enforces

Three invariants hold of every commit, and they are what makes the rest of this manual worth
reading.

* Nothing is `sorry`ed.
* The build has *zero warnings*, including Mathlib's style linters. Where a declaration does not
  use a section variable it is relocated rather than exempted.
* The axioms are `propext`, `Classical.choice` and `Quot.sound` — no others, anywhere. `Audit.lean`
  at the package root walks the compiled environment of all five libraries after each build and
  fails on any declaration that depends on anything else, `sorryAx` and `Lean.ofReduceBool`
  included.

{include 0 Doc.Notation}

{include 0 Doc.Numbers}

{include 0 Doc.Terms}

{include 0 Doc.Questions}

{include 0 Doc.Structure}

{include 0 Doc.Rules}

{include 0 Doc.Solutions}

{include 0 Doc.Invariants}

{include 0 Doc.Theorems}

{include 0 Doc.InHand}

{include 0 Doc.Tool}

{include 0 Doc.Open}
