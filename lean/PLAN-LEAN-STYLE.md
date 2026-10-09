# Lean 4 style: where this development stands, and what to change

Audited against <https://lean4.dev/language/best-practices> on 2026-10-09, at 130,582 lines over
136 files (`Preliminaires` 6,243 · `Specification` 26,870 · `Procedure` 84,173 · `Compute` 11,125 ·
`Tool` 2,036). Every figure below is measured, not estimated.

The twelve rules the page states, each with what the audit found.

## Already satisfied — no action

| rule | measured |
|---|---|
| **UpperCamelCase** for types, structures, classes, namespaces, modules | 149 `inductive`/`structure`, 2 `class`, 136 modules: all conform |
| **snake_case** for theorems | 5,017 theorems; four exceptions, below |
| **Avoid `partial`** | **0** occurrences. The search takes `fuel`, `depth` and `phases` instead, which is why `searchFirst?` can appear in proofs at all |
| **`do` for monadic code, not raw `>>=`** | **0** occurrences of `>>=`; `do` in the three files that have monadic code (`Tool/Main.lean`, `Procedure/Main.lean`, `Procedure/TermStep.lean`) |
| **`structure` for data, `class` for behaviour** | 2 classes, `Kinds` and `Fresh`, both behaviour found by resolution; everything else — `XStdFrame`, `XSysOk`, `FreshConsts`, `Decomp` — is data or a bundled conjunction, built explicitly |
| **Prefer `match`** | **0** uses of a raw recursor in code; the one `casesOn` in the tree is a word inside a docstring |
| **Check the standard library first** | **0** definitions added to `List`, `Option`, `Array` or `String`. `Compute/Lists.lean` holds `List` *twins* of `Finset`/`Set` notions (`Term.varList`, `xStList`), not re-implementations. The one generic helper, `piList` — the dependent product `((i : Fin n) → List (β i)) → List ((i : Fin n) → β i)` — has no core or Mathlib equivalent; `List.traverse` is the non-dependent case |
| **`'` for variants** | used that way throughout (`xPars_of_derivation'`, `XStep.fail'`, `xBoundFinset'`) |
| **Annotate top-level signatures** | every `def` and `theorem` carries its type; `Tool/Sig.lean` annotates the ambiguous literals |

Also: `theorem` is used exclusively — the five matches for `lemma` are the English word inside
docstrings.

## A deliberate deviation, to be documented rather than fixed

The page says "lowerCamelCase for functions, definitions". **256 definitions here are
UpperCamelCase**, and all of them are `Prop`-valued: `XSol`, `XStdArity`, `XTestOnly`, `XLevelsOk`,
`PositiveSys`, `XItem.IsEq`. That is **Mathlib's** rule — a `Prop`-valued definition is a
proposition and takes the type convention — and the codebase relies on it to tell twins apart:
`XItem.isEq : XItem → Bool` and `XItem.IsEq : XItem → Prop` are the decidable twin and the
specification, and the capital is what distinguishes them at a glance. Thirteen such pairs exist.

**Done**: the convention is now stated in `Procedure/Extended.lean`'s header, so a reader meets it
as a choice rather than as an inconsistency. No renaming.

## Done

### 1. Four thesis-numbered theorem names

A name should let the reader *guess* it from the statement, and a thesis number cannot be guessed.
The four are renamed to their conclusions, each keeping its number in the docstring, which is where
every other result in the development already carries its thesis reference:

| was | is |
|---|---|
| `prop_2_1` | `forall_convModE_iff_degenerate` |
| `prop_2_9` | `thesisReduct_spec` |
| `cor_2_3` | `conv_args_of_conv_app` |
| `cor_2_4` | `not_conv_app_of_not_occurs` |

### 2. Fifteen `Option`-returning definitions without `?`

The suffix convention was the one rule the development applied unevenly. `step?`, `rootStep?`,
`ruleStep?`, `dedLevel?`, `parLevel?` had it; these fifteen did not, and now do — together with the
theorem names that mention them (`convDec?_sound`, `stdFind?_mem`, `xStdC_of_equivFind?`), as
Mathlib spells `List.head?_eq_some`:

| | |
|---|---|
| `Compute/Match.lean` | `matchTerm?` |
| `Compute/Narrow.lean` | `targetAt?` |
| `Compute/Rewrite.lean` | `convDec?` |
| `Compute/Search.lean` | `resolvedTest?`, `neqTest?`, `searchFind?`, `phaseFind?`, `searchFirst?`, `stdFind?`, `discardFind?` |
| `Compute/Steps.lean` | `coalesceOne?`, `coalesceAt?` |
| `Tool/Equiv.lean` | `equivTest?`, `equivFind?`, `dedNormTest?` |

351 occurrences over 16 files, docstrings, verdict strings and the plan files included.

Worth noting what the rename *bought* beyond conformance. A `Bool` test and an `Option Bool` test mean
different things here: `preResolvedTest`, `normTest`, `coveredDisjTest`, `sysWFTest` and `kindsTest`
decide, while `resolvedTest?` and `neqTest?` may answer `none` because the **oracle ran out of fuel**.
Nothing at the call site used to say which; with `?` the fuel-dependence is visible in the name, and
the five deciders keep their plain names because they really do decide.

## To fix — expensive, and best done in one scripted pass

### 3. Twelve `Option`-valued selectors

`XItem.par`, `XItem.dedVar`, `XItem.bound`, `XItem.solvedVar`, `XItem.solvedFo`, `XItem.solvedSo`,
`XItem.frameVar`, `XItem.soVar`, `XItem.eqnData`, `XItem.knowRecipe`, `XItem.fact`, `XItem.factC`,
and their `Item.*` counterparts in `Specification`. Together **1,297 use sites**.

These are the spine of the development: `xPars Γ = {p | some p ∈ Γ.map XItem.par}` and the whole
selector algebra above it. The rename is mechanical — `par` → `par?` and so on — but it touches
every file and needs one full rebuild to confirm, so it should be a commit of its own with no other
change in it, done when nothing else is in flight.

Two cautions for whoever does it. `XItem.fact`/`factC` must move with the rest even though they read
like data rather than selectors, because they are `Option`-valued for the same reason. And the
`Finset` twins in `Compute/Finsets.lean` are built from these selectors by name (`xSelFinset
XItem.par`), so they change in the same pass.

## What is left

Only §3, the twelve selectors. It is the one item that touches every file, so it wants a commit of
its own with nothing else in flight — and it is the one whose benefit is purely conformance, the
selectors already reading unambiguously in context (`XItem.par it = some p`). Worth doing, not
urgent.
