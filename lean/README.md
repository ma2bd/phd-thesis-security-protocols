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
| `Preliminaires/Rewriting.lean` | §2.3, §2.6 | the rewrite relation `Step`, stability under substitution, `Interreduced`, `Canonical`, the thesis' `R'` construction, encompassment, and the two remaining targets |
| `Preliminaires/Counterexample.lean` | §2.6 | machine-checked counterexample to Proposition 2.6 |

## Status

Proved, with no `sorry` and only the standard axioms:

* Newman's lemma (mathlib has `Relation.church_rosser` but not Newman).
* Uniqueness of normal forms; convertible normal terms are equal.
* Substitution composition; stability of rewriting under substitution.
* **`Counterexample.thesisReduct_changes_theory`**: for the ground system
  `R₀ = {a → b, a → c, b → c}` over three constants, `R₀` is convergent, `a =_R₀ c`,
  and yet `a ≠_R' c` where `R'` is the system built by Proposition 2.6. Both rules with
  left-hand side `a` are dropped, because each makes `a` reducible for the other, leaving
  `R' = {b → c}`. This is the error found in the review.

Stated but not proved yet (`sorry`, in `Rewriting.lean`):

* `thesisReduct_correct`: the corrected Proposition 2.6, with the `VariantFree`
  hypothesis added. The proof should go by well-founded induction on strict
  encompassment — every `R`-reducible term is `R'`-reducible — rather than by the
  induction on `→_R` used in the thesis, which applies the induction hypothesis to a
  term that is not a successor of `T`.
* `strictlyEncompasses_wf`: well-foundedness of strict encompassment, via the
  lexicographic measure (term size, number of distinct variables).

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

1. `strictlyEncompasses_wf`, then `thesisReduct_correct`.
2. Equational logic (Table 2.1) and its equivalence with `=_R` (the "Birkhoff" step,
   l.243).
3. Replacement modulo `E` (§2.5) as an inductive *relation*, non-ambiguity as a
   functionality lemma, then free symbols and the corrected proof of (2)⇒(1) of
   Theorem-definition 2.2.
