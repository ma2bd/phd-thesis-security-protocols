# Chapter 2 (Préliminaires): the development's record

*Internal working notes, moved out of `README.md` on 19 October 2026 when that file became the
project's short front page. This is the per-file inventory, the status and the design choices for
`Preliminaires/`, written as the work went along; the reader-facing account is the Verso manual in
`doc/`.*

## Layout

| File | Thesis | Contents |
|---|---|---|
| `Preliminaires/ARS.lean` | §2.3 (abstract part) | termination, (local) confluence, normal forms, **Newman's lemma**, Church–Rosser, uniqueness of normal forms |
| `Preliminaires/Terms.lean` | §2.1–2.2 | signatures, terms, substitution and its composition, proper subterms, renaming. A signature also designates a **constant of each sort** (`cst`), which is chapter 4's fixed `c_τ`: §4.1's `Context-1` rule names it, so it cannot be a hypothesis (finding 132 in `PLAN-CH4.md`), and one constant per sort is strictly less than §3.1.1's standing assumption grants |
| `Preliminaires/Rewriting.lean` | §2.3, §2.6 | the rewrite relation `Step`, stability under substitution, congruence and inversion lemmas, `Interreduced`, `Canonical`, the thesis' `R'`, encompassment, `VariantFree` |
| `Preliminaires/Size.lean` | — | term size, variable sets, and the measure that makes strict encompassment well founded |
| `Preliminaires/Subterms.lean` | — | the **dag** of a term: its distinct subterms, how substitution moves them (`subterms_subst`), and the bridge to the variables. Read in three places far apart — §3.5's resource bounds, §4.5's first and fourth components, and §2.2's unifier, whose images are made of *instances* of the problem's nodes (finding 89) — so it sits upstream of all three |
| `Preliminaires/Interreduction.lean` | §2.6 | **the corrected `prop:syst_canoniques`** |
| `Preliminaires/Equational.lean` | `tab:logique_eq`, l.243 | equational logic and its equivalence with `=_E` |
| `Preliminaires/Replacement.lean` | §2.5 | replacement modulo `E`, free symbols, (1) ⇒ (2) |
| `Preliminaires/FreeSymbols.lean` | §2.5 | **(2) ⇒ (1)**, the other gap found in the review |
| `Preliminaires/JointFree.lean` | §2.5 | families of free symbols, and replacement of free constants |
| `Preliminaires/SubtermConvergent.lean` | §2.7 | subterm property (every right-hand side a proper subterm of its left-hand side), **`prop:term_theorie_st`**, most of **`prop:presentation_theorie_st`** |
| `Preliminaires/RuleRenaming.lean` | §4.1.2 | **the fresh rules issued from a system** (`renClosure`): every renaming of every rule, which is the set §4.1.2's `Narrowing` and `Context` rules actually read — each asks for a "règle fraîche issue de `ℛ`", not a rule of `ℛ`. The closure costs nothing: `Step (renClosure R)` is **literally** `Step R` as a relation, applying a renamed rule under `σ` being applying the rule under `ρσ`, so normality, the equational theory, confluence, termination, the subterm property, a left-hand side that is no variable and `var(r) ⊆ var(l)` all transfer both ways — and the closure is closed under renaming, which is what makes §4.1's renaming convention a theorem (finding 83) · **And a renaming does not enlarge a dag** (18 October 2026): every node of `tρ` is the image of a node of `t` (`subterms_subst_of_isRen`, `ncard_subterms_subst_of_isRen`) — `Term.subterms_subst`'s second half collapses because a renaming's values are variables and a variable of `t` is already a node of it — which is what lets §4.5's and §4.6's per-phase bounds stay at the finite `ℛ` while the step fires at a copy taken from the closure |
| `Preliminaires/MultiReplacement.lean` | §2.5 | **`prop:symb_libre`** in full: simultaneous replacements |
| `Preliminaires/Degenerate.lean` | §2.3, §2.5 | degenerate sorts, **`cor:symb_libre1` and `cor:symb_libre2`** |
| `Preliminaires/ModuloE.lean` | §2.3 | rewriting modulo `E`, Church–Rosser modulo `E`, **`prop:degen_conv`** |
| `Preliminaires/NoFreeSymbols.lean` | §2.6–2.7 | **`prop:symb_libres_syst_canoniques`**, and **`prop:presentation_theorie_st` in full** |
| `Preliminaires/Counterexample.lean` | §2.6 | counterexample to `prop:syst_canoniques` as stated |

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

**Corrected `prop:syst_canoniques`** (`Interreduction.lean`): `thesisReduct_correct` states that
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

**Equational logic** (`Equational.lean`): the rules of `tab:logique_eq` as an inductive
`Derives`, and `derives_iff_conv : Derives E s t ↔ Conv E s t`. This is the step the thesis
calls Birkhoff's theorem (l.243); the proof is a pair of inductions and uses no semantics,
which is the point of the review remark. The context rule needs the arguments to be
converted one at a time (`conv_congr`).

**Replacement modulo `E`** (`Replacement.lean`): the thesis defines `T ρ` by a case
analysis on "`∀ i, Tᵢ =_E Uᵢ`", which is undecidable, so here `Replaces` is an inductive
relation. The thesis' non-ambiguity side condition becomes `Replaces.unique`, and
definedness becomes `Replaces.total`.

**Theorem-definition 2.2** (`Replacement.lean`, `FreeSymbols.lean`):
`freeSyn_iff_freeSem : FreeSyn E h ↔ FreeSem E h`, both directions proved.

* (1) ⇒ (2) follows the thesis' argument, with the case analysis on positions replaced by
  the structure of the `Step` derivation.
* (2) ⇒ (1) does *not* follow the thesis. The thesis concludes with "chaque `T ≐ S` est une
  instance de `α(T ≐ S)`", which is false: substituting `x ↦ S₁` back returns terms only
  `E`-equal to `T` and `S`. The repair is to take `E₀` to be the `h`-free equations of the
  theory and induct on the number of occurrences of `h`, always choosing an *innermost*
  occurrence so the equations needed to undo the replacement are smaller
  (`conv_freePart_undo`, `conv_freePart_step`).

Worth noting: `freeSyn_iff_freeSem` carries an `[Infinite α]` hypothesis and nothing else.
That is exactly the thesis' assumption of infinitely many variables of each sort (§2.1),
and the formalisation shows it is needed only in (2) ⇒ (1), to pick a fresh `x`.

**Families of free symbols** (`JointFree.lean`): the review's third finding was that
`prop:symb_libre`'s "la démonstration est identique" needs a *single* generating set avoiding
all the head symbols, which freeness of each symbol separately does not give.
`freeSynAny_of_forall_freeSem` supplies it: the whole argument of `FreeSymbols.lean`
generalises from one symbol to a family `P`, counting occurrences of all its symbols
together. `conv_replaceConsts` then proves what the thesis states after `prop:symb_libre` and
what later chapters actually use: `E`-equality survives the simultaneous replacement of free
constants by arbitrary terms.

**§2.7 subterm-convergent theories** (`SubtermConvergent.lean`):

* `terminating_of_subtermProperty` — **`prop:term_theorie_st`**, with the thesis' measure (the
  number of non-normal positions) written structurally, since there are no positions here.
* `subtermConvergent_thesisReduct` — **`prop:presentation_theorie_st`** apart from its last clause, which
  depends on `prop:symb_libres_syst_canoniques`. Like `prop:syst_canoniques` it needs `VariantFree`; the same
  counterexample applies, since `{f(x,x) → x, f(y,y) → y}` is subterm-convergent.
* `normal_rhs_of_kept` — the thesis' remark that the two descriptions of `R'` in
  `prop:presentation_theorie_st` agree: a kept rule already has a normal right-hand side.

**`prop:symb_libres_syst_canoniques`** (`NoFreeSymbols.lean`): `not_occurs_of_canonical` — the rules of a
canonical system contain no symbol free in the theory. The review found two gaps in the
thesis' proof, and both are avoided rather than patched:

* the case `l{T₀ ↦ x} = x` needs `x ∉ var(r')` to reach a degenerate sort. Here convertible
  *normal* terms are equal, so the replaced `r` is literally `x`, which forces `l = r`, and
  a rule `l → l` contradicts termination (`not_step_self`).
* "for every `l' →* U`, `U` contains no instance of `l'`" is false for the empty derivation.
  Counting occurrences of the symbol replaces that step: an instance of `l` inside the
  replaced `l'` would need at least as many occurrences of `h` as `l` has, and the
  replacement strictly removed one.

Two facts the thesis uses silently are proved on the way: variables are normal in a
terminating system (`normal_var`, since a variable left-hand side would make every term
reducible), and the proper subterms of a left-hand side are normal in an interreduced one
(`normal_of_isProperSubterm_lhs`). `replaces_subst_back` is the thesis' "il est donc
syntaxique": between normal terms, matching modulo the theory *is* syntactic matching.

`thesisReduct_spec` then states `prop:presentation_theorie_st` in full, final clause included: `R'` is
subterm-convergent, interreduced, generates the same theory, and contains no free symbol.
`FreeSem.of_conv_iff` supplies the missing step — freeness depends on the theory, not on
the presentation that generates it.

## Design choices

* **No positions.** `Step` is defined as the closure of the rules under substitution and
  contexts. This is equivalent to the thesis' definition through `T|ₚ` and `T[r σ]ₚ` but
  avoids all reasoning about positions, which chapter 2 needs only for critical pairs.
* **Sorts, via an index and an equation.** Terms are indexed by their sort, so only
  well-sorted terms exist and `sort(T)` is the type index, as in §2.1:

  ```lean
  inductive Term (S : Signature) (α : S.Srt → Type) : S.Srt → Type where
    | var {τ : S.Srt} : α τ → Term S α τ
    | app {τ : S.Srt} (f : S.Op) (hf : S.resSort f = τ)
        (ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) : Term S α τ
  ```

  The sort of an application is an index *variable* `τ` constrained by the field
  `S.resSort f = τ`, rather than the computed `S.resSort f`. Without that, case analysis
  on a term of sort `S.resSort h` fails with "failed to solve `S.resSort h = S.resSort f`"
  — and that case analysis is exactly what the replacement machinery of §2.5 needs. With
  it, essentially every proof written for the unsorted version ported unchanged, up to an
  extra `hf` binder in `app` patterns.
* **Consequences of sorts.** A rule is a `Sigma` type `(τ : S.Srt) × Term S α τ × Term S α τ`
  (both sides share a sort), variables form a family `α : S.Srt → Type` so the variable set
  of a term is a `Finset (Sigma α)`, and the thesis' "infinitely many variables of each
  sort" is literally `∀ τ, Infinite (α τ)`. Termination and confluence quantify over
  sorts, since `Step R` is now a family of relations.
* **Substitutions are total functions** `α → Term S β`, so the domain/support/finiteness
  bookkeeping of §2.2 disappears. Incidentally, the erroneous characterisation of
  idempotence in the thesis (`supp σ ∩ im σ = ∅`, l.175) cannot even be stated here: the
  two sides have different types.
* **Own `Term` type** rather than mathlib's `FirstOrder.Language.Term`, which is
  single-sorted; mathlib is still used for `Relation.*`, well-foundedness and tactics.
* **One naming trap.** A constructor may not be called `below`: that name collides with the
  auxiliary `X.below` Lean generates for structural recursion, and the failure surfaces as
  an obscure kernel error about "invalid occurrence of datatype".

## Coverage of chapter 2

**Every numbered statement of the chapter is proved**, with no `sorry`:

| Thesis | Lean |
|---|---|
| `prop:degen_conv` | `forall_convModE_iff_degenerate` |
| Theorem-definition 2.2 | `freeSyn_iff_freeSem` (both directions) |
| `cor:symb_libre1` | `conv_args_of_conv_app` |
| `cor:symb_libre2` | `not_conv_app_of_not_occurs` |
| `prop:symb_libre` | `conv_multiReplaces` |
| `prop:syst_canoniques` | `thesisReduct_correct` (corrected; counterexample to the original) |
| `prop:symb_libres_syst_canoniques` | `not_occurs_of_canonical` |
| `def:theorie_st`, `prop:term_theorie_st` | `SubtermProperty`, `terminating_of_subtermProperty` |
| `prop:presentation_theorie_st` | `thesisReduct_spec` |

Plus the unnumbered material: Newman's lemma, Church–Rosser (both plain and modulo `E`),
uniqueness of normal forms, the "Birkhoff" equivalence of `tab:logique_eq` with `=_R`, replacement
modulo `E`, joint freeness, and stability under replacement of free constants.

## What is deliberately not formalised

* **§2.2's unification paragraph** — unifiers, principal unifiers, `mgu`. Never used
  downstream in the chapter.
* **§2.2's idempotence** — unstatable here by construction, which is the point: the thesis'
  `supp σ ∩ im σ = ∅` does not typecheck when substitutions are total functions.
* **§2.4's complexity discussion** — `Term.size` exists as a measure, but the DAG encoding
  and the size-of-representation argument are about encodings, not statements about terms.
* **The examples** — `ex:rho`, the systems `R₁`–`R₄`, and the comparison with
  public-collapsing theories.
