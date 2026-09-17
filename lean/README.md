# Formalisation of chapter 2 (Préliminaires)

A Lean 4 + mathlib formalisation of the rewriting part of chapter 2 of the thesis,
started to check the corrections found while reviewing §2.5–2.6.

## Build

```sh
lake exe cache get   # mathlib olean cache
lake build
```

Lean toolchain and mathlib version are pinned in `lean-toolchain` and `lake-manifest.json`
(currently v4.34.0).

## Layout

| File | Thesis | Contents |
|---|---|---|
| `Preliminaires/ARS.lean` | §2.3 (abstract part) | termination, (local) confluence, normal forms, **Newman's lemma**, Church–Rosser, uniqueness of normal forms |
| `Preliminaires/Terms.lean` | §2.1–2.2 | signatures, terms, substitution and its composition, proper subterms, renaming |
| `Preliminaires/Rewriting.lean` | §2.3, §2.6 | the rewrite relation `Step`, stability under substitution, congruence and inversion lemmas, `Interreduced`, `Canonical`, the thesis' `R'`, encompassment, `VariantFree` |
| `Preliminaires/Size.lean` | — | term size, variable sets, and the measure that makes strict encompassment well founded |
| `Preliminaires/Interreduction.lean` | §2.6 | **the corrected Proposition 2.6** |
| `Preliminaires/Counterexample.lean` | §2.6 | counterexample to Proposition 2.6 as stated |

## Status

Everything below is proved, with no `sorry` and only Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

**Abstract rewriting** (`ARS.lean`): Newman's lemma (mathlib has `Relation.church_rosser`
but not Newman), existence and uniqueness of normal forms, Church–Rosser from confluence.

**Terms** (`Terms.lean`, `Size.lean`): substitution and its composition, proper subterms,
size, the set of variables, and the measure

  `measure t = size t * size t + (size t - numVars t)`

with `Term.measure_lt_of_encompasses`: if `l` encompasses `l'` and they are not variants,
then `l'` has the strictly smaller measure. This replaces well-foundedness of strict
encompassment. (Note that `WellFounded StrictlyEncompasses` is *false* as I first stated
it: `a`, `f(a)`, `f(f(a))`, … is an infinite chain. The order has to be taken the other
way round, and the measure sidesteps the issue.)

**Corrected Proposition 2.6** (`Interreduction.lean`): `thesisReduct_correct` states that
for a convergent, `VariantFree` `R`, the system `R'` is convergent, interreduced, and
generates the same equational theory. The proof is not the thesis': the thesis inducts on
`→_R` from the term being reduced and applies the induction hypothesis to `l[r'σ']_q`,
which is not an `R`-successor of that term. Here the induction is on `Term.measure` of the
rule's left-hand side, through the key lemma `exists_step_reduct`: everything `R` can
rewrite, `R'` can rewrite too.

Two by-products worth recording:

* `reduct_interreduced` needs no `VariantFree` hypothesis — interreducedness alone was
  never at risk; what fails without it is generating the same theory.
* `exists_step_reduct` is exactly where `VariantFree` is used, which pinpoints the error.

**Counterexample** (`Counterexample.lean`): for the ground system
`R₀ = {a → b, a → c, b → c}`, `thesisReduct_changes_theory` proves that `R₀` is convergent,
`a =_R₀ c`, and `a ≠_R' c`; `thesisReduct_R₀` proves `R' = {b → c}`; and
`R₀_not_variantFree` proves `R₀` is precisely what the corrected hypothesis excludes.

## Design choices

* **No positions.** `Step` is defined as the closure of the rules under substitution and
  contexts. This is equivalent to the thesis' definition through `T|ₚ` and `T[r σ]ₚ` but
  avoids all reasoning about positions, which chapter 2 needs only for critical pairs.
* **No sorts.** Indexing terms by sorts would make `Term` a dependent family and bring
  `HEq` into every proof. Sorts matter only for the degeneracy conditions of
  Corollaries 2.3/2.4 and can be added later as a `WellSorted` predicate.
* **Substitutions are total functions** `α → Term S β`, so the domain/support/finiteness
  bookkeeping of §2.2 disappears. Incidentally, the erroneous characterisation of
  idempotence in the thesis (`supp σ ∩ im σ = ∅`, l.175) cannot even be stated here: the
  two sides have different types.
* **Own `Term` type** rather than mathlib's `FirstOrder.Language.Term`, for freedom to
  add sorts later; mathlib is still used for `Relation.*`, well-foundedness and tactics.

## Next steps

1. Equational logic (Table 2.1) and its equivalence with `=_R` (the "Birkhoff" step,
   l.243).
2. Replacement modulo `E` (§2.5) as an inductive *relation*, non-ambiguity as a
   functionality lemma, then free symbols and the corrected proof of (2)⇒(1) of
   Theorem-definition 2.2 — the other gap found in the review.
3. Rewriting modulo `E` (`→_{R/E}`) and Proposition 2.1; sorts, if the degeneracy
   conditions of Corollaries 2.3/2.4 are wanted.
