import VersoManual
import Procedure.PreSweep
import Compute.PreSweep
import Compute.Strip

open Verso.Genre Manual
open Preliminaires Specification Procedure Compute

set_option pp.rawOnError true

/-!
The glossary below names declarations in running prose rather than in `{docstring}` blocks, so the
build would not otherwise check them. This list is the check: the double-backquote syntax resolves a
name at elaboration time, so renaming any of them fails this file.
-/
private def notationGuard : List Lean.Name :=
  [``XSystem, ``XItem, ``xDedVars, ``XPendInv, ``findPending, ``pendSat,
   ``XItem.pub, ``XItem.know, ``XItem.ded, ``XItem.eq, ``XItem.neq,
   ``XItem.eqn, ``XItem.norm, ``XItem.solFo, ``XItem.solSo,
   ``xPars, ``xDed, ``xDedList, ``xEqns, ``xNormVals, ``xNps,
   ``xSolved, ``xSolvedFo, ``xSolvedSo,
   ``XRule, ``XFact, ``XVal, ``XStep, ``XSatBy, ``XSatisfiable]

#doc (Manual) "Notation" =>

The thesis writes its objects with glyphs, consistently, and never writes down the conventions.
This is the table; it is also the quickest way into the development, since every name below is the
one the sources use.

A system is an ordered sequence of items, and the thesis' five components are _projections_ of it
rather than fields — `comp(Σ) = (Φ, Ψ, 𝒞, 𝒩, σ)`. So each row names an item kind and, where there
is one, the projection that collects it.

: `Σ` — a constraint system

  `XSystem`, which is `List XItem`.

: `wₖ` — the frame publishes a parameter

  `XItem.pub`, collected by `xPars`. Its position in the sequence is its index, which
  is how the arities are carried.

: `M ▷ t` — an environment rule: the recipe `M` yields the value `t`

  `XItem.know` for a derived rule, and `XItem.pub` carries one of its own. Either way
  the pair is an `XRule`. The thesis' `Φ` is the rules of the sequence.

: `X ▷? t` — a deduction constraint: the attacker must build `t`

  `XItem.ded`. Its second-order variables are `xDed` as a set, `xDedList` in order,
  and `xDedVars` as a `Finset`. The thesis' `𝒞` is the constraints of the sequence.

: `u =ᴱ? v` and `u ≠ᴱ? v` — side conditions on first-order terms

  `XItem.eq` and `XItem.neq`, read modulo the rewrite system.

: `∀Zs. M ⋈ N` — an equation between recipes

  `XItem.eqn`, collected by `xEqns`. The thesis' `Ψ`: the equations §4.6's criterion
  reads, with the bound variables standing for the recipes a solution may choose.

: `t ∈ 𝒩` — a normality side condition

  `XItem.norm`, collected by `xNormVals` as values and `xNps` as the set
  `Narrowing` tests against. It only ever grows.

: `x ↦ t` and `X ↦ M` — the substitution the procedure has built

  `XItem.solFo` and `XItem.solSo`. The thesis' `σ` is these records; the variables they
  solve are `xSolved`, split as `xSolvedFo` and `xSolvedSo`.

: `Σ ⟹ Σ'` — one transformation step

  `XStep`. Its second argument is an `Option`, `Fail` being the `none`.

: `θ, λ ⊨ Σ` — a solution of a system

  `XSatBy`, and `XSatisfiable` for the existence of one. A value is an `XVal` and
  what a rule states of one is an `XFact`.

: `(Σ, P)` — pending-set pre-resolution state

  A system `XSystem` paired with a pending set `P : Finset (Sigma α)` satisfying `XPendInv`.
  `findPending` picks the leftmost pending constraint and `pendSat` runs the sweep to saturation;
  see _Pending-set pre-resolution_.

Two conventions that are not glyphs. A name beginning `x` is the extended-system counterpart of a
chapter-3 notion (`xDed` against the frame's own), and a capitalised name is a `Prop` or a `Set`
where its lowercase twin is the computable `Bool`, `Option` or `List` — `XSatBy` against
`Compute`'s deciders.
