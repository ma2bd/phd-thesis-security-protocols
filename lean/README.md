# Formalisation of chapters 2 and 3

A Lean 4 + mathlib formalisation of the thesis, started to check the corrections found while
reviewing §2.5–2.6. Chapter 2 (Préliminaires) is complete; chapter 3 (Spécification de
protocoles cryptographiques) is under way, §3.1 first.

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
| `Preliminaires/Subterms.lean` | — | the **dag** of a term: its distinct subterms, how substitution moves them (`subterms_subst`), and the bridge to the variables. Read in three places far apart — §3.5's resource bounds, §4.5's first and fourth components, and §2.2's unifier, whose images are made of *instances* of the problem's nodes (finding 89) — so it sits upstream of all three |
| `Preliminaires/Interreduction.lean` | §2.6 | **the corrected Proposition 2.6** |
| `Preliminaires/Equational.lean` | Table 2.1, l.243 | equational logic and its equivalence with `=_E` |
| `Preliminaires/Replacement.lean` | §2.5 | replacement modulo `E`, free symbols, (1) ⇒ (2) |
| `Preliminaires/FreeSymbols.lean` | §2.5 | **(2) ⇒ (1)**, the other gap found in the review |
| `Preliminaires/JointFree.lean` | §2.5 | families of free symbols, and replacement of free constants |
| `Preliminaires/SubtermConvergent.lean` | §2.7 | subterm property, **Proposition 2.8**, most of **Proposition 2.9** |
| `Preliminaires/RuleRenaming.lean` | §4.1.2 | **the fresh rules issued from a system** (`renClosure`): every renaming of every rule, which is the set §4.1.2's `Narrowing` and `Context` rules actually read — each asks for a "règle fraîche issue de `ℛ`", not a rule of `ℛ`. The closure costs nothing: `Step (renClosure R)` is **literally** `Step R` as a relation, applying a renamed rule under `σ` being applying the rule under `ρσ`, so normality, the equational theory, confluence, termination, the subterm property, a left-hand side that is no variable and `var(r) ⊆ var(l)` all transfer both ways — and the closure is closed under renaming, which is what makes §4.1's renaming convention a theorem (finding 83) |
| `Preliminaires/MultiReplacement.lean` | §2.5 | **Proposition 2.5** in full: simultaneous replacements |
| `Preliminaires/Degenerate.lean` | §2.3, §2.5 | degenerate sorts, **Corollaries 2.3 and 2.4** |
| `Preliminaires/ModuloE.lean` | §2.3 | rewriting modulo `E`, Church–Rosser modulo `E`, **Proposition 2.1** |
| `Preliminaires/NoFreeSymbols.lean` | §2.6–2.7 | **Proposition 2.7**, and **Proposition 2.9 in full** |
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

**Equational logic** (`Equational.lean`): the rules of Table 2.1 as an inductive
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
Proposition 2.5's "la démonstration est identique" needs a *single* generating set avoiding
all the head symbols, which freeness of each symbol separately does not give.
`freeSynAny_of_forall_freeSem` supplies it: the whole argument of `FreeSymbols.lean`
generalises from one symbol to a family `P`, counting occurrences of all its symbols
together. `conv_replaceConsts` then proves what the thesis states after Proposition 2.5 and
what later chapters actually use: `E`-equality survives the simultaneous replacement of free
constants by arbitrary terms.

**§2.7 subterm-convergent theories** (`SubtermConvergent.lean`):

* `terminating_of_subtermProperty` — **Proposition 2.8**, with the thesis' measure (the
  number of non-normal positions) written structurally, since there are no positions here.
* `subtermConvergent_thesisReduct` — **Proposition 2.9** apart from its last clause, which
  depends on Proposition 2.7. Like Proposition 2.6 it needs `VariantFree`; the same
  counterexample applies, since `{f(x,x) → x, f(y,y) → y}` is subterm-convergent.
* `normal_rhs_of_kept` — the thesis' remark that the two descriptions of `R'` in
  Proposition 2.9 agree: a kept rule already has a normal right-hand side.

**Proposition 2.7** (`NoFreeSymbols.lean`): `not_occurs_of_canonical` — the rules of a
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

`prop_2_9` then states Proposition 2.9 in full, final clause included: `R'` is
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
| Proposition 2.1 | `prop_2_1` |
| Theorem-definition 2.2 | `freeSyn_iff_freeSem` (both directions) |
| Corollary 2.3 | `cor_2_3` |
| Corollary 2.4 | `cor_2_4` |
| Proposition 2.5 | `conv_multiReplaces` |
| Proposition 2.6 | `thesisReduct_correct` (corrected; counterexample to the original) |
| Proposition 2.7 | `not_occurs_of_canonical` |
| Definition 2.2, Proposition 2.8 | `SubtermProperty`, `terminating_of_subtermProperty` |
| Proposition 2.9 | `prop_2_9` |

Plus the unnumbered material: Newman's lemma, Church–Rosser (both plain and modulo `E`),
uniqueness of normal forms, the "Birkhoff" equivalence of Table 2.1 with `=_R`, replacement
modulo `E`, joint freeness, and stability under replacement of free constants.

## What is deliberately not formalised

* **§2.2's unification paragraph** — unifiers, principal unifiers, `mgu`. Never used
  downstream in the chapter.
* **§2.2's idempotence** — unstatable here by construction, which is the point: the thesis'
  `supp σ ∩ im σ = ∅` does not typecheck when substitutions are total functions.
* **§2.4's complexity discussion** — `Term.size` exists as a measure, but the DAG encoding
  and the size-of-representation argument are about encodings, not statements about terms.
* **The examples** — Example 2.1, the systems `R₁`–`R₄`, and the comparison with
  public-collapsing theories.

# Chapter 3: the process calculus

## Layout

| File | Thesis | Contents |
|---|---|---|
| `Specification/Processes.lean` | §3.1.1, §3.1.4 | the signature partition (`Kinds`), names as free constants, values, the process syntax, reindexing, substitution, closedness, public processes |
| `Specification/Semantics.lean` | §3.1.2, §3.1.4 | configurations, composition, the transition relation of Tables 3.1 and 3.2, divergence (Table 3.3), `ℰ ⊆ ℰ'`, and the transitions that survive composition |
| `Specification/Projection.lean` | §3.1.4 | inverting a projection, and **lifting a transition of one component** to the whole configuration |
| `Specification/Equivalences.lean` | §3.1.3–§3.1.5 | barbs, `≈may`, barbed and strong barbed (pre-)congruences, **Lemma 3.1**, `≈sel`, and **Theorem 3.4** |
| `Specification/Renaming.lean` | §3.1.1, §3.1.4 | renamings of names, the stability of `=_E` under them, **Proposition 3.2** and **Lemma 3.3** |
| `Specification/Contexts.lean` | §3.2 | process contexts, `scope`, free variables, **Lemma 3.5** |
| `Specification/Safety.lean` | §3.2 | replacing the signal `bad` by `diff[c₀,c₁]`, and **Lemma 3.7** |
| `Specification/SecurityProperties.lean` | §3.2 | simple secrecy, off-line hiding, strong secrecy (Definitions 3.7, 3.9, 3.10) |
| `Specification/Examples.lean` | §3.1.5 | the equivalences have content: `≈diff` is reflexive, `0 \| 0 ≉bf 0`, `!0 ≉bf 0`, and `≈diff ⊊ ≈bf` |
| `Specification/Handshake.lean` | §3.1.1, §3.2, Example 3.5 | a concrete signature and theory, a model of it, and **the dictionary attack on the Handshake keys** |
| `Specification/HandshakeSymb.lean` | §3.4.1, Examples 3.6–3.8 | the constraint system of the main session, the two systems the dictionary attack separates, and S-equivalence as static equivalence |
| `Specification/Open.lean` | §3.3.1 | deducibility from the attacker's knowledge, extended configurations, the open semantics of Tables 3.4 and 3.5, and instantiation of a simple process by a history |
| `Specification/OpenSound.lean` | §3.3.2 | **Lemma 3.9** (local soundness) and **Theorem 3.10, (ii) ⇒ (i)** |
| `Specification/Publication.lean` | §3.3.2 | the relation `≼pub_n`: replacing the attacker's names by free public constants, and the transfer of `→` and `↑` along it |
| `Specification/OpenComplete.lean` | §3.3.2 | **Lemma 3.8** (local completeness) and **Theorem 3.10** |
| `Specification/OpenShape.lean` | §3.3.2 | the diagonal configurations that cannot diverge, and the phase change a divergence of `P*` has to cross |
| `Specification/OpenDict.lean` | §3.2, §3.3.2 | **Lemma 3.11** and **Proposition 3.6** in full |
| `Specification/Constraints.lean` | §3.4.1 | intruder constraint systems, solutions, equivalence and S-equivalence, and **Proposition 3.12** |
| `Specification/Symbolic.lean` | §3.4.2 | symbolic configurations, Tables 3.9 and 3.10, and the instantiation relation `≼` |
| `Specification/SymbComplete.lean` | §3.4.3 | recipes as deducibility, incoherence as divergence, and **Lemma 3.13** |
| `Specification/SymbSound.lean` | §3.4.3 | **Lemma 3.14** and **Theorem 3.15** |
| `Specification/SymbRename.lean` | §3.5.1 | **Lemma 3.16** for variables: renaming preserves solutions, S-equivalence, divergence and every transition |
| `Specification/SymbNames.lean` | §3.5.1 | **Lemma 3.16** for names, and the immateriality of the name (new) chooses |
| `Specification/SymbSearch.lean` | §3.5.1 | the canonical successors, the finite branching modulo `≅nam`, and the reduction of divergence to finitely many S-equivalence problems |
| `Specification/Positive.lean` | §3.5.1 | positive configurations and the choice of disequalities the corrected proof of (*) makes |
| `Specification/Replay.lean` | §3.5.1 | the transitions without (test-2), the refreshing of a run, **the statement (*)** of Theorem 3.17(2), and the immateriality of the variables a rule chooses |
| `Specification/Access.lean` | §3.5.1 | the characterisation inside **Theorem 3.18**, corrected, and the shape invariant its proof reads off the rules |
| `Specification/Bounds.lean` | §3.5 | what a symbolic run costs: the measure it decreases, and the dag a configuration is |
| `Specification/SatReduce.lean` | §3.5.2 | **Proposition 3.19**: satisfiability into reachability |
| `Specification/Reductions.lean` | §3.5.2 | **Proposition 3.20**: `E`-unification into satisfiability |
| `Specification/ThreeSat.lean` | §3.5.2 | **Proposition 3.21**: 3-SAT into satisfiability, over the empty theory |

## Status

All of §3.1 and the provable content of §3.2 are formalised, with no `sorry` and only Lean's
standard axioms.

**Theorem 3.4** (`equiv_incl`): `≈sel ⊆ ≈bf ⊆ ≈b ⊆ ≈may`. The last two inclusions follow
from Lemma 3.1 and maximality; the first is `isStrongBarbedPrecong_diffEquiv`, which shows
diff-equivalence is a strong barbed pre-congruence.

**Lemma 3.1** on barbed pre-congruences, in both the weak and the strong form: the empty
relation and equality are pre-congruences, unions of them are, `(∼₁∼₂) ∪ (∼₂∼₁)` is, and so
are the reflexive and transitive closures. Hence `≈b` and `≈bf` are equivalence relations
(`barbedCong_refl`, `BarbedCong.symm`, `BarbedCong.trans`, and their strong counterparts).

**Theorem 3.10** (`divergesStar_iff_openDivergesStar`): for a double configuration `𝒦`, some
public configuration makes it diverge exactly when the extended configuration `ℐ(𝒦) = 𝒦; ∅`
reaches a divergent one. Both directions, from **Lemma 3.9** (local soundness) and **Lemma 3.8**
(local completeness). This is what removes the quantifier over the attacker. See "The open
semantics" below.

**Definition 3.1** (`Transition.wellFormed`): the semantics keeps a configuration well formed.
Both halves: the processes stay closed, the rules (comm) and (new) substituting a *closed* value
(`Transition.allClosed`), and their names stay restricted, (new) adding its name to `ℰ`
(`Transition.allNamesIn`).

**Example 3.5** (`not_hiddenOffline`, `Specification/Handshake.lean`): the shared key of the
Handshake protocol is not hidden from an off-line dictionary attack — the property of
Definition 3.9 fails for `≈diff`. See "The dictionary attack" below.

**Lemma 3.3** (`transition_rename_iff`, `diverges_rename_iff`): renaming names changes
neither `→` nor `↑`. **Proposition 3.2** (`DiffEquiv.rename`): diff-equivalence is stable
under renaming. Renaming a term *is* chapter 2's replacement of free constants, so the
stability of `=_E` is `conv_replaceConsts` applied to the thesis' hypothesis that the names
are free in `E` (`FreeNames`) — this is the one place where chapter 3 uses the hard part of
chapter 2. A renaming is taken to be a permutation of the symbols that maps names to names of
the same sort and fixes everything else; the thesis' bijections between two *finite* sets of
names extend to such a permutation, there being infinitely many names of each sort.

## Design choices

* **One syntax for processes and bi-processes.** A process carries an `ι`-indexed family of
  terms per syntactic position: `ι = Unit` gives the processes of §3.1.1 and `ι = Bool` the
  bi-processes of §3.1.4. The projections `fst` and `snd` are the two reindexings along
  `Unit → Bool`, so Tables 3.1 and 3.2 are *one* relation (`Transition`), the conditions
  `u =ᴱ v` and `u ≠ᴱ v` being "in every component". Consequences:

  - the conservativity of the double semantics over the single one is one lemma,
    `Transition.map` (transitions survive any reindexing);
  - divergence is impossible when `ι` is a subsingleton (`not_diverges`), which is the
    thesis' remark that single configurations never diverge;
  - the whole development is uniform in `ι`, so an `n`-ary diff-equivalence would come for
    free.

* **Binders without α-conversion.** `input` and `new` bind a variable, and the thesis works
  up to renaming of bound variables. That is not needed here: the semantics only ever
  substitutes *closed* values (a received message, a fresh name), and a closed value captures
  nothing. `Proc.substVar` is therefore the naive substitution, shadowing included.

* **Names are free constants, as in the thesis.** `Kinds` records the partition
  `ℱ = ℱpub ⊎ ℱpriv ⊎ 𝒩` through the two predicates used below, with names constants of the
  signature and infinitely many of each sort (`exists_fresh_name`, which is what makes (new)
  applicable). Freeness in `E` is a hypothesis where it is needed, and it is chapter 2's
  `conv_replaceConsts` that turns it into the stability of `=_E` under replacement of names.

* **Per-component name sets.** A double configuration of §3.1.4 restricts a finite set of
  *double* names, which the thesis requires to be a partial injection so that `fst` and `snd`
  of that set make sense. Here each component carries its own finite set of names and a
  projection reads off a component, so the pairing — the only use of the injectivity
  condition — is not needed. `PreConfig.SimpleNames` is the convention of §3.1.4 that those
  sets agree, and it is exactly what the lifting lemma needs.

* **Pre-configurations, and composition without a side condition.** `Transition` is defined
  on pre-configurations; `PreConfig.WellFormed` is Definition 3.1 (closed processes, names
  restricted). Composition asks nothing of the two name sets: every composition used in
  §3.1 is with a *public* configuration, which restricts no name.

## Two points the thesis leaves out

* **Lifting a transition needs the simple-name convention.** In the proof of Theorem 3.4,
  "par inspection des règles" produces, from a transition of `fst(𝒦)`, a transition of `𝒦`.
  Besides the absence of divergence, this needs the components to restrict the *same* names
  (`Transition.of_map`): otherwise the rule (new) cannot be lifted, since a name fresh for
  one component need not be fresh for another. The thesis reduces to that case first, by
  Proposition 3.2, and the convention that follows it.

* **"Comme 𝒦 est sans divergence, 𝒦' l'est également."** For every rule but (next) this is
  immediate, because `ℒ | 𝒦 → ℒ | 𝒦'`. The rule (next) drops the *attacker's* running
  processes as well, so `ℒ | 𝒦'` is in general not reachable from `ℒ | 𝒦`. The attacker has
  to be repackaged: its running processes go to the waiting multiset and its waiting
  processes behind a `wait`, so that the phase change hands both back
  (`NoDiv.transition`, using `transitions_unwrap_wait`).

**Lemma 3.5** (`Ctx.freeVars_fill`): `var(C[Q]) = var(C) ∪ (var(Q) - scope(C))`, with the
closedness criterion the thesis draws from it (`Ctx.closed_fill_iff`).

**Lemma 3.7** (`Split.codage_surete`): for a private free constant `bad` occurring only in the
signal, and two public constants that `E` keeps apart, some public context makes `𝒦` emit on
`bad` exactly when some public context makes `𝒦{bad ↦ diff[c₀,c₁]}` diverge. This is what lets
the safety properties of §3.2 be read as diff-equivalence problems, and it is where chapter 2
is used a second time: **Corollary 2.4** is what shows the signal is never consumed *inside*
the configuration, since no `bad`-free channel is `E`-equal to `bad`.

Three things the formalisation of Lemma 3.7 turned up:

* The non-degeneracy assumption that §3.2 attaches to the sort of `bad` need not be assumed
  in Lemma 3.7: it follows from `¬ c₀ =_E c₁`, since a degenerate sort would identify the two
  public constants (`Split.not_degenerate`).
* Condition (*) can be weakened. The proof never uses that the signal's *message* is `bad`, nor
  that its continuation is `0`; it only needs every occurrence of `bad` to be the channel of an
  emission, and that channel to be the constant `bad` itself (`Split.SignalOnly`). The signal
  is never consumed, so its message and continuation are irrelevant.
* The two directions do not need the same hypotheses. Recovering a transition of `𝒦` from one
  of `𝒦{bad ↦ diff[c₀,c₁]}` (`Split.transition_of_config`, the direction (ii) ⇒ (i)) uses only
  that `E` keeps `c₀` and `c₁` apart; the freeness of `bad` and Corollary 2.4 are needed for
  (i) ⇒ (ii) alone.

## The dictionary attack (Example 3.5)

`Specification/Handshake.lean` is the first file that needs a *concrete* signature: everything
before it is parametric in `S` and `E`. The symbols are the fragment of Example 3.1 the attack
uses — symmetric encryption `enc`, its decryption `dec`, the function `f`, the public channel `c`
and a countable family of names — and `E` is Example 3.1's theory `E₀` in full, both equations of
a deterministic surjective cipher: `dec(enc(x,y),y) ≐ x` and `enc(dec(x,y),y) ≐ x`. (The shared
key is a restricted name rather than `k(a,b)` for a private binary symbol; all the attack uses of
it is that the attacker cannot build it.)

The whole attack rests on two equational facts about `m₁ = {N}ₖ` and `m₂ = {f(N)}ₖ`:

* `f(dec(m₁,k)) =ᴱ dec(m₂,k)` — both sides convert to `f(N)` (`conv_test_key`);
* `f(dec(m₁,n)) ≠ᴱ dec(m₂,n)` for any other name `n` (`not_conv_test_name`).

The negative fact is where chapter 2's setting shows a gap: it has no critical pairs, so `E₀`
cannot be shown convergent there. Instead the file exhibits a *model* and proves
`eval_eq_of_conv`: an algebra validating every rule of a system cannot distinguish convertible
terms, so separating two terms in it refutes their convertibility. The algebra is a **group**,
with `enc(u,v) = u · v` and `dec(u,v) = u · v⁻¹`: both equations of `E₀` become group axioms
whatever the other symbols are sent to, which is just a restatement of `enc(·,v)` being a
bijection with inverse `dec(·,v)`. Sending every name but the key to the unit and reading `f(u)`
as `u · φ`, the two sides of the test become `κ · φ` and `φ · κ`, which any non-abelian group
tells apart (`DihedralGroup 3` here). This is a cheap and reusable way to get negative equational
facts in a position-free formalisation, and it is the argument now written out in the thesis.

`not_hiddenOffline` is the negation of Definition 3.9 instantiated at that protocol: the context
is one finished session, publishing `m₁` and `m₂`, the observation point is `0`, and the secret
is the shared key. What makes it provable at all is that a diff-equivalence between two
configurations running a *single* process has only one candidate witness — the bi-process
pairing them, by `PreConfig.eq_of_proj_singleton` — so it is enough to make that one
configuration diverge. The public attacker records the two messages, waits for the phase change,
receives the revealed value `y` and tests `f(dec(m₁,y)) = dec(m₂,y)`; nine transitions later the
test succeeds on the component that revealed the key and fails on the one that revealed a fresh
name, which is divergence.

What is *not* formalised is the size of `P₁*` and `P₂*` as Example 3.5 writes them: the roles
`P_A` and `P_B`, the key function `k(·,·)`, the intruder's own sessions and the replications are
all there so that *some* run hands `m₁` and `m₂` to the attacker, and a context that publishes
the two messages directly takes their place. The equational facts, the phase change, the forced
witness and the divergence are the same.

## The open semantics (§3.3)

The point of §3.3 is to remove the quantifier over public configurations: a configuration carries
the set `𝒮` of messages the attacker knows, and the attacker's moves become rules of the
transition relation. `Deducible` is `ℱpub[𝒮]`, `ExtConfig` is `𝒦; 𝒮`, `OpenTransition` is
Table 3.4 and `OpenDiverges` Table 3.5.

**Lemma 3.9** (local soundness) is the direction that turns the open semantics back into the
ordinary one. The attacker it builds is a *simple* process `P` whose variables name the messages
received so far; `Proc.dinst σ P` instantiates them, and `extend σ y t` is what a reception does
to the history. `Attacks E σ Dv I` packages the conclusion. Unwinding an open run back to its
start leaves the history empty, where `Proc.dinst_dsubstVars` says `Pσ` is just `P` read
diagonally — so `P` is the simple public closed process Theorem 3.10 asks for.

Two things the thesis leaves out, both found while formalising it:

* The hypothesis `𝒮 ⊆ ℱpub[im(σ)]` of Lemma 3.9 is not enough. The conclusion
  `expr(Pσ) ⊆ ℱpub[𝒳¹ ∪ 𝒮]` needs the *other* inclusion as well, since `P` is built out of the
  variables that `σ` sends into `𝒮`. The `Names` structure carries both. (In the formalisation
  the conclusion is strengthened to `P.Public`, which is what makes the invariant compose and is
  also what Theorem 3.10 actually needs.)
* The case analysis on the rule assigns `P = wait.P'` to the rule (wait) and `P = P'` to
  everything else. **It is the other way round.** For (wait) the attacker is untouched:
  `𝒦 | Pσ → 𝒦' | Pσ` directly. It is (next) that needs the `wait`, because it drops the running
  processes — the attacker's included — so `𝒦 | Pσ` does not reach `𝒦' | Pσ`; with `P = wait.P'`
  the attacker steps into the waiting multiset first and the phase change hands it back. This is
  the same gap as in the proof of Theorem 3.4 (`NoDiv.transition`), in the same place.

### Local completeness and the relation `≼pub_n`

The completeness half needs `≼pub_n`: the attacker's own restricted names are replaced by fresh
*free public constants*, so that the configuration alongside `𝒦` keeps an empty name set and its
terms stay in `ℱpub[𝒳¹ ∪ 𝒮]`. `Specification/Publication.lean` supplies the machinery. A `Publication` is the thesis' `ρ`: a
finite set of names, each sent injectively to a free public constant. `publish` and `unpublish`
are the two replacements of free constants, `unpublish_publish` is their round trip on terms that
do not already mention the published constants, and `conv_publish_iff` is the consequence chapter
2 gives: `=_E` is both preserved *and reflected*, which is what the rules (test-2) and (div-*)
need, since they assert a *failure* of `=_E`. `Transition.publish` and `Diverges.publish` transfer
the semantics, and `Transition.noImg` is the invariant that no rule ever introduces a published
constant — the only symbol the semantics creates is a name. `FreeConstsInfinite` records the
assumption §3.1.1 makes "pour des raisons techniques" and nothing before §3.3.2 uses, that `ℱpub`
contains infinitely many *free* constants of each sort, with `exists_fresh_freeConst` the freshness
it buys. Freeness is part of that assumption and not asked of the other public constants: every
proof that needs a free constant picks one fresh, so it can take the freeness from the supply. (The cut-down signature of `Handshake.lean` does not satisfy it — it has the one public
constant `c` — where Example 3.1 supplies the family `ℱ_c`; nothing in the dictionary attack
depends on it.)

**Lemma 3.8(1)** is proved (`locComplete_diverges`): whether the divergence sits inside `𝒦₁`,
across the two parts, or inside the attacker, the open semantics accounts for it — by
(div-comm)/(div-test), by (div-recv)/(div-send), or by (div-static). `Decomp` is the invariant
(`𝒦 ≼pub_n 𝒦₁ | 𝒦₂`, the attacker restricting no name and building its values out of `𝒮`), and
`cons_eq_add_cases` is the multiset-addition inversion that the thesis' "selon son
positionnement" amounts to. `Deducible.of_closed` records why the `𝒳¹` of `ℱpub[𝒳¹ ∪ 𝒮]` is
superfluous for the values of a configuration: those are closed, and a closed deducible value
needs no variable.

### A third finding about the rule (next)

**The thesis' case analysis for Lemma 3.8(2) omits the rule (next), and for (next) the lemma is
false as stated.** The listed cases are "a transition inside `𝒦₁`", "inside `𝒦₂` other than
(new)", "(new) inside `𝒦₂`" and "(comm) between the two"; (next) is in none of them, acting on the
configuration as a whole. And it cannot be repaired by adding a case: (next) drops every running
process and replaces them by the waiting ones, so if all the waiting processes happen to be the
*attacker's*, the tracked part `𝒦₁` is left with nothing running and nothing waiting, and **no**
open transition takes `𝒦₁; 𝒮` there — the open (→) rule would need `𝒦₁` itself to have a waiting
process.

Nothing is lost, and the formalisation records why (`openDivergesStar_of_empty`): such a `𝒦₁` is
*stuck* in the open semantics (`not_openTransition_empty`), and the only divergence it admits is
(div-static) (`openDiverges_empty_static`), which depends on `𝒮` alone — so it was already
available before the step. The repair is therefore to state Lemma 3.8(2) with its conclusion
turned round, as the implication `𝒦₁'; 𝒮' ⇑o → 𝒦₁; 𝒮 ⇑o` rather than `𝒦₁; 𝒮 →o* 𝒦₁'; 𝒮'`; that
is what the induction of Theorem 3.10 uses anyway, and it is how Lemma 3.9(2) is stated here.

This is the third time the rule (next) is the gap, in the same shape each time: the proof of
Theorem 3.4 ("comme 𝒦 est sans divergence, 𝒦' l'est également"), the case analysis of Lemma 3.9,
and now Lemma 3.8. In each the culprit is that (next) discards the *attacker's* running processes
along with the protocol's.

### Lemma 3.8(2) and Theorem 3.10

`locComplete_step` is Lemma 3.8(2), by the case analysis `Transition.comp_inv` supplies: a
transition of `𝒦₁ | 𝒦₂` happens inside one of the two, creates a name there, is a (comm) across
them, or is the phase change (`CompStep`). The two interesting cases:

* a (comm) across the two is where the open rules (recv) and (send) come from, the message and
  the channel being deducible because the attacker's running processes are closed and their values
  lie in `ℱpub[𝒳¹ ∪ 𝒮]` (`Deducible.of_closed` is what discards the `𝒳¹`);
* a (new) *inside the attacker* is the one case that changes the publication.
  `Publication.cons` extends it by that name, sent to a public constant chosen fresh for the
  configuration — whence `PreConfig.symbols` and `ι` finite, a cost of keeping the development
  generic in `ι` that shows up nowhere else and is harmless for double configurations.
  `PreConfig.publish_cons_eq` is what makes it compose: publishing one more name is publishing,
  then publishing that one. Everywhere else `Transition.exprsIn` applies, and its statement
  records the asymmetry: every rule *but* (new) keeps the attacker's values deducible, (new) being
  the exception because it puts a *name* into the process, which the attacker cannot build.

`divergesStar_iff_openDivergesStar` is Theorem 3.10. Its hypotheses are the ones §3.1.1 and §3.3.2
ask for: the names free in `E` (`FreeNames`), infinitely many free public constants of each sort
(`FreeConstsInfinite`), and the configuration well formed with simple names.

Definition 3.1 had to be proved preserved along the way, both halves (`Transition.wellFormed`):
the (new) case of Lemma 3.8(2) needs to know that a name fresh for `ℰ` really occurs nowhere.

### Lemma 3.11: the shape of the attacker

Lemma 3.11 says the attacker of Theorem 3.10 can be taken to be a *single sequential* process
`C_L[wait. c(x₁) … c(xₙ). if u = v then 0 else 0]`, `C_L` built from `u(x)` and `ū⟨v⟩`
instructions only, with `n ≥ 1`. The thesis proves it in one sentence, *"étant donné la forme de
`P` et la sémantique du `wait`, la preuve de (ii) ⇒ (i), à l'aide du lemme 3.9, montre l'existence
d'un contexte `L` de la forme voulue"*. It is `exists_waitShape_of_not_hiddenOffline`, stated from
Definition 3.9's own hypothesis, and it comes out of four ingredients.

* **The shape Lemma 3.9 builds.** `AttackerShape` records it: a chain of `ū⟨v⟩`, `u(x)` and `wait`
  prefixes ending in `0`, in a test, or in the broadcast `new y. ū⟨y⟩` of a fresh name — one base
  case per divergence rule of Table 3.5, one prefix per transition rule. Lemma 3.9(2) is stated so
  that the shape is *not* fixed: `locSound_step` says the new attacker is the old one or the old
  one under one prefix (`Prefixes`), and which prefix depends only on the rule, so a caller can
  carry whatever shape it likes through it. `attacksData_wait` is the one case that matters
  separately — the rule (next), which hands the attacker back behind a `wait`.

* **Why there is a `wait`, and only one.** A value is *diagonal* when its components are all the
  same term, which is what a `diff`-free process has; two diagonal values never disagree
  (`not_div_of_diag`), so a configuration whose running processes are diagonal cannot diverge
  (`not_diverges_of_diag`, `not_openDiverges_of_diag`), and diagonality is preserved by every rule
  *but* (next) (`Transition.diag`, `OpenTransition.diag`). `Proc.Diag` deliberately does not look
  under a `wait`, which is what makes it hold of `P* = C[Q | wait. new x. c̄⟨diff[t,x]⟩]`, whose
  only `diff` sits there. So the run splits at its *first* phase change
  (`Transition.waiting_le_or_next` is what identifies it), before which the attacker only collects
  prefixes.

* **What the phase change promotes.** Since `C[Q]` has no `wait` — Definition 3.9's hypothesis,
  `Ctx.NoWait` — the only thing behind `P*`'s `wait` is `new x. c̄⟨diff[t,x]⟩`, and `StarInv` says
  so of every configuration reachable before the phase change, through the substitutions that
  instantiate `t` along the run (`IsStarBody.substVar`, `WaitsStar.substVar`).

* **What is left after it.** Such a configuration can only *emit*, on the public constant `c`
  (`Proc.OnlyEmits`), and that is preserved (`OpenTransition.onlyEmits`). So (div-recv) has no
  reception to act on, (div-comm) and (div-test) neither, and (div-send)'s channel is deducible, so
  it collapses to (div-static) (`exists_static_of_onlyEmits`): the base case that fires is the
  *test*. For the same reason (recv) cannot fire, so the attacker only receives
  (`InputShape`), and the waiting multiset stays empty, so (next) never fires again. Finally
  `n ≥ 1`, because with no reception the attacker would be testing what it knew before the phase
  change, and that is diagonal (`attacksIn1_of_openTransitions`).

### Proposition 3.6

By Theorem 3.4 only `≈may ⊆ ≈diff` is at issue, and it is proved by contraposition. The thesis
proves it in §3.2 from Lemma 3.11, then recovers from `L | P* ⇑` a normal form of the run; the
formalisation does it in §3.3 instead, as a corollary of the local-soundness construction, which
is what Lemma 3.9 is for — so that normal form never has to be recovered. The pieces:

* *A lighter may-test than the thesis'.* Where the thesis writes `new y₁ … new yₙ` to get values it
  can be sure the protocol did not choose, the attacker can simply write down **fresh public
  constants**, which §3.1.1 entitles it to. `exists_fresh_subst_repl` builds the substitution into
  them together with the replacement that sends each back to the value it stands for. The may-test
  is then `C_L[wait. c(x₁) … c(xₙ). if u = v then (if u' = v' then 0 else d̄⟨d⟩) else 0]` with
  `(u',v') = (u,v)` with those constants for the values published since the phase change — no name
  creation at all, so no binders to fold over and no extra steps in the run.

* *That it fires on `P₁*`* — proved, `exists_barb_of_openDivergesStar`. `not_conv_subst_fresh`:
  undoing the substitution sends the inner test back to the second component of Lemma 3.11's
  divergence, where the test fails, so the inner test fails; the outer one succeeds because the
  divergence is oriented that way (`conv_true_and_not_conv_false`); and `barb_dictTest` runs the two
  tests and leaves the signal. Since the attacker creates nothing, the run in the double semantics is
  empty and everything happens in the first projection.

* *The machinery it is built on.* What the run of Lemma 3.9 ends in is a parameter (`AttacksTo`),
  so the construction that yields Theorem 3.10's diverging attacker yields the may-test and its
  run; the shape it carries is a parameter too (`ShapeSpec`); and the iterations thread an arbitrary
  invariant on the history and the configuration, which is how the emitting phase's description
  reaches the base case (`PreHist`, `EmitHist`, `emitHist_of_preHist`). The construction is stated
  as a **transport** — "any attacker for the end of the run becomes one for its start" — with the
  endpoint quantified *inside*, so that what the base case writes down may depend on the run. That
  is what lets Proposition 3.6 take its signal fresh for the prefixes (see below).

* *That it does not fire on `P₂*`* — proved, `DictRun.not_barb` and `dictPre_of_dictShW`, assembled
  in `exists_barb_and_not_barb`. The invariant of the run has two phases. `DictPreInv` says that
  every running process is either the protocol — which avoids `d` and whose every `\pwait` hides
  `new x. c̄⟨x⟩` (`SndWaits`) — or a state `DictPre` of the may-test, a chain of prefixes whose
  `\pwait` hides a state `DictPost` of the second phase. `DictPostInv` says that after the phase
  change every process publishes a name (`SndEmitting`) or is a `DictPost` state, and that nothing
  waits, so the phase cannot change twice. `DictPost` carries the only thing the argument needs of
  the guarded test — that the outer sides agreeing forces the inner ones to (`DictPost.ite_true`) —
  so the else branch that signals is never reached.

* *Four things that half made explicit and the thesis does not mention.*
  - The invariant of the second phase **cannot be stated with the bare implication alone**: a
    reception substitutes into the test, and an implication between two `=ᴱ` statements is not
    stable under substitution. The reception clause is therefore quantified over the *names* the
    protocol can supply, and the replacement justifying the implication is rebuilt at each one
    (`exists_repl_substVar`, `dictPost_of_dictState`).
  - The argument needs the copies of the publication to publish **pairwise distinct** names. Were
    the may-test given one name for two different fresh constants, the replacement relating the two
    halves of its test would not be a function and the implication would genuinely fail — the test
    would signal. `holdCount` records it: at most one process at a time holds a name created since
    the phase change, which `(new)`'s freshness gives. Nothing has to be said about the names
    already there at the phase change, which is why `SndEmitting` and `DictPostInv` are indexed by
    that name context.
  - The substitution `θ` whose fresh constants the inner test holds **must leave alone the values
    known before the phase change**, or the outer test could succeed where the inner one fails. What
    tells those values apart is that they are *diagonal* — a condition on the history, which is why
    `ShapeSpec` indexes shapes by the history and its domain and the base case takes
    `Dv.filter (Val.Diag ∘ σ)` for them.
  - **`d` has to be fresh for the may-test itself**, not just for the protocol. If `d` occurs in a
    channel of the may-test's own prefixes, the test can signal against the second projection and
    prove nothing: with `f(a, w) = w` and `f(b, w) = c` in the theory, a prefix emitting on
    `f(y, d)` is legitimate — in the run the construction follows, `y` holds `b` and the channel is
    `=ᴱ c` — but in *another* run `y` holds `a` and the channel is `=ᴱ d`, which is the signal. The
    same goes for the messages it sends. Since the prefixes' terms come from the open run's
    deducibility derivations, which may use `d` freely, the construction hands back a bound on its
    emissions *before* the signal is chosen (`ShapeSpec.out` accumulates it) and
    `attacksIn_dictTest` takes `d` fresh for it. This is the thesis' own order of proof — Lemma 3.11
    first, `d` afterwards.

* *The description of the emitting phase.* `StarEmitting` says each process after the phase change
  is the emission `new x. c̄⟨diff[s,x]⟩` of the secret, or `c̄⟨diff[s,n]⟩` once the `new` has created
  `n`, and records which secret each created name stands for; the bookkeeping stays light because
  the name is registered when the `new` fires, where the rule's own freshness condition makes it
  new. `EmitInv` bundles that with well-formedness, `emitInv_of_starInv` establishes it at the phase
  change, `OpenTransition.emitInv` carries it through, and `EmitInv.histReducible` extracts the
  hypothesis that orients the divergence.

## What §3.1 and §3.2 do not cover yet

* The thesis states Proposition 3.2 as `≈nam ⊆ ≈sel`, relating configurations that restrict
  *different* sets of names. Under the convention of §3.1.4 adopted here — a double
  configuration restricts simple names — `≈sel` relates the two projections of one such
  configuration, so what the statement expresses is that `≈sel` is preserved by renaming both
  sides, which is what "la diff-équivalence est stable par renommage" says. The general form
  would need the double names of §3.1.4 with their partial-injection condition.
* **The strictness of the inclusions of Theorem 3.4**, partly. `Specification/Examples.lean`
  proves that the chain is not vacuous and not trivial: `≈diff` is reflexive, witnessed by the
  diagonal double configuration, which never diverges (`noDiv_diag`, `diffEquiv_refl`); and
  `0 | 0 ≉bf 0`, `!0 ≉bf 0`, because a configuration with nothing running and nothing waiting is
  stuck while the left-hand sides still move (`not_strongBarbedCong_par_nil`,
  `not_strongBarbedCong_repl_nil`). By Theorem 3.4 the same two pairs separate `≈diff` as well.

  The **first inclusion is strict**, with both halves proved: `P | Q ≈bf Q | P` for arbitrary
  `P` and `Q` (`strongBarbedCong_par_comm`, the relation being equality up to one swapped
  parallel composition — after the (par) rule the two running multisets *are* equal), while
  `P | Q ≉diff Q | P` when `P` and `Q` emit on two public constants that `E` keeps apart
  (`not_diffEquiv_par_comm`): a double configuration projecting to both orders has to pair the
  two emissions the wrong way round, and a listener on the first constant then makes it
  diverge.

  The remaining two strictness claims need positive equivalence proofs that the thesis asserts
  without proof: `!0 ≈b 0` for `≈bf ⊊ ≈b`, and the `≈may`/`≈b` counterexample over the encoded
  non-deterministic choice. The first needs a weak bisimulation up to "junk" processes — a
  multiset-level version of `Transition.cons_inv` with overlapping cases for (next); the second
  needs a may-testing argument over all public contexts.
* Of the eight examples of the chapter, four are formalised: Example 3.5 (see above) and the
  three of §3.4.1 (see below). What is left is the modelling of the Handshake protocol in
  Examples 3.1–3.2 — the signature and the theory *are* formalised, in
  `Specification/Handshake.lean`, but not the processes `P_A`, `P_B`, `P` — the simple-secrecy
  variant `P₀*` of Example 3.3, whose claim that simple secrecy *holds* is the chapter's only
  positive protocol statement and is attributed to ProVerif, the authentication variant of
  Example 3.4, which depends on Definition 3.8, and the primitive tables of §3.1.3.
* **Definition 3.8** (authentication). It quantifies over monitor processes `T_inj` and
  `T_non-inj` that the thesis specifies in prose and only sketches as an encoding.

## Next steps

**Proposition 3.6 is proved** (`hiddenOffline_iff`): on Definition 3.9's configurations the four
equivalences of §3.1.3 coincide. Three implications are `equiv_incl`; the fourth is
`hiddenOffline_diffEquiv_of_mayEquiv`, which turns a failure of the diff-equivalence into a
may-test that separates the two projections (`exists_barb_and_not_barb`).

**The write-up is done** (`these/specification.tex`, rebuilt with `make` in `these/`). Proposition
3.6's proof in §3.2 is now three lines — it cites the may-test — and the construction of that
may-test has moved to §3.3, where it is the second item of Lemma 3.11, sharing its induction. Both
normal-form displays of the old sketch are gone, and with them the `new y₁ … new yₙ`: fresh public
constants do its work. The signal's two conditions are stated and justified where the constant is
chosen — its sort is the sort of the test, and it is fresh for `C_L` and the constants `e_z` as well
as for `P`, with the counterexample that shows why — as are the two points the negative half rests
on, the pairwise distinctness of the published names and the restriction of `θ` to the values
published since the phase change. Nothing downstream renumbers: Lemma 3.11 is still 3.11.

## The symbolic semantics (§3.4)

**§3.4.1 is done** (`Specification/Constraints.lean`). An intruder constraint system
(Definition 3.12) is the chronological list of its items — `pub w t` for `w ▷ t`, `ded x` for
`X ▷? x`, `eq`/`neq` for the two kinds of test. (Throughout, `▷` is the thesis' `\ded`, a fact
of the frame; `▷?` is `\cded`, a constraint; `⋈` is `\qded`, an equation between recipes; and `≐`
is `\eqq`, an equation of `E`.) That list *is* the thesis' regularity conditions:
a variable's arity is the number of messages published before it, so nothing has to record an
arity, and `SysWF` only adds that each item binds a new variable and mentions variables bound
earlier. Parameters are ordinary variables of `α` rather than a separate set `𝒲`: no `=_E`
comparison in this chapter ever sees a parameter, a recipe being applied to the frame first, so a
*recipe* is just a public term over the parameters published so far (`Recipe`) and applying one is
the `dsubst` of §3.3 — which is what identifies recipes with deducibility (`deducible_frameKnows_iff`).

`Runs E θ Γ ρ` is the thesis' "θ is a solution, λ being the associated first-order solution": the
items are run in order, `ded` demanding a recipe and `eq`/`neq` their constraint. `fo θ Γ` computes
that λ, so it is unique (`Runs.unique`) and commutes with the projections (`fo_map`); hence
`Sol E Γ θ ↔ ∀ i, Sol E (csProj i Γ) θ` (`Sol_iff_forall_proj`), which is what lets a double system
be handled through its two projections, as §3.4.2 needs.

**Proposition 3.12** is proved, all four items: S-equivalent systems are equivalent
(`SEquiv.cEquiv`, which needs a public constant, so `FreeConstsInfinite E`); `Σ` is universal iff
it is equivalent — iff S-equivalent — to `⊤(Σ)` (`universal_iff_cEquiv_csTop`,
`universal_iff_sEquiv_csTop`); `Σ` is satisfiable iff it is *not* equivalent, and not S-equivalent,
to `⊥(Σ)` (`satisfiable_iff_not_cEquiv_csBot`, `satisfiable_iff_not_sEquiv_csBot`); and, when one
non-degenerate sort receives every other by a free public symbol (`Collapsing`), S-equivalence is
decided at that sort alone (`sEquiv_iff_sort`), by Corollary 2.3 on free symbols.

`sEquivAt_iff` is worth singling out: S-equivalence at a sort, with the two added constraints
unfolded, says that for all recipes `M`, `N` of that sort over the frame, `θ` solves one system
with `Mλ =_E Nλ` exactly when it solves the other with the same. In particular the relation does
not depend on the variables chosen for the test — the thesis' parenthetical remark, here a
theorem — and `SEquiv` is that, at every sort.

**§3.4.2 is done** (`Specification/Symbolic.lean`): symbolic configurations, the transitions of
Table 3.9 (`SymbTransition`, which takes no `Rules S α` — a symbolic test is recorded, not
performed), the rule (div-Σ) of Table 3.10 (`SymbDiverges`), and the instantiation relation `≼`
(`Inst`). Arities being positions in the list, the *order* in which (send) appends its items is the
thesis' condition `ar(Z) = |Φ|`: the `ded` for the channel comes before the published message.

**Lemma 3.13 is proved** (`Specification/SymbComplete.lean`), both halves. Two tools carry it.
The instantiated frame is exactly what the attacker knows, so recipes and deducibility coincide
(`deducible_frameKnows_iff`) — this is `exists_dsubst_of_deducible` of §3.3 read through the
frame. And a constraint the two components disagree on makes the two projections have *different
solutions*, hence not S-equivalent by Proposition 3.12(1), so that (div-Σ) applies
(`not_cEquiv_append_eq`, `symbDiverges_of_not_cEquiv`); when the disagreement is between two
recipes, (div-Σ) applies at once (`symbDiverges_of_recipe_div`), which is the (div-static) case.
`symbComplete_diverges` is part (1) and `symbComplete_step` part (2), rule by rule.

**Lemma 3.14 is proved** (`Specification/SymbSound.lean`), both halves. Part (1)
(`symbSound_diverges`): on a coherent system the failure of S-equivalence yields a solution and
two recipes the components disagree on (`exists_recipe_div_of_symbDiverges`), and the instance
they define diverges by (div-static). Part (2) (`symbSound_step`) is the thesis' alternative: a
step from a coherent configuration either leaves an incoherent system, and then the four
`div_of_not_coherent_*` lemmas turn that incoherence into an open divergence of an instance of
the *source*, or leaves a coherent one, and then every instance of the target is reached from an
instance of the source by the open rule of the same name.

**Theorem 3.15 is proved** (`divergesStar_iff_symbDivergesStar`): a public configuration makes
`𝒦` diverge exactly when `ℐ(𝒦) ⇑o`, and exactly when `𝒥(𝒦) ⇑s`. The first equivalence is
Theorem 3.10; the second is `openDivergesStar_iff_symbDivergesStar`, by induction along the run
in both directions, with `SymbConfig.WF` carried along by `SymbTransition.wf`. The hypotheses are
those of Theorem 3.10 plus the closedness of `𝒦`, which is what makes `𝒥(𝒦)` well formed: its
system is empty, so no process may have a free variable.

**Where the formalisation departs from the thesis' convention.** §3.1.1 takes processes up to
renaming of bound variables and applies substitutions in a capture-avoiding way, so the thesis'
rule (recv), which substitutes a *fresh variable* for the received message, is correct as it
stands. This development makes the opposite choice (Processes.lean): substitution is the naive
one, which §3.1 justifies by the fact that the semantics only ever substitutes *closed* values —
and that justification is exactly what (recv) breaks. The freshness the convention would supply
is therefore made explicit here: the rules (recv) and (send) take their new variables outside the
configuration's binders as well as outside the system, and `SymbConfig.WF` carries the invariant
that no process binds a variable the system binds. Both are needed, for two different reasons:
without the first the substituted variable can be captured, without the second the first-order
solution reaches inside a binder. With them, instantiation commutes with the substitution the
rule performs (`Proc.inst_substVar`), which is what the (recv) case of both local lemmas turns on.

**Six slips in §3.4 of the write-up**, found by formalising it and now fixed: the spurious index
in Definition 3.12's conditions (ii)–(iii) (`s_j λ` for `s λ`); `⊤(Σ) et λ` for `⊤(Σ) et Σ` in
Proposition 3.12(2), with the sentence it broke; the arity `maxar(𝒞)` for `|Φ|` in Lemma 3.14(1);
the restriction `λ'|var²(𝒞)` for `λ'|var¹(𝒞)` in Lemma 3.14(2), `λ` being first-order; `𝒥(𝒦) =
∅; {𝒦}; ∅; ∅; ∅` for `𝒦; ∅; ∅` in Theorem 3.15; and a doubled *alors* in Lemma 3.14's statement.
None of them affects a proof.

**§3.4 is complete**: Definitions 3.12 and 3.13, Proposition 3.12, Tables 3.9 and 3.10,
Lemmas 3.13 and 3.14, Theorem 3.15.

# Chapter 3, §3.5: decidability

**What is out of reach here.** The headline results of §3.5 are *complexity* statements —
Theorems 3.17 and 3.18 read "résoluble en temps polynomial non-déterministe avec oracle pour la
S-équivalence", and Propositions 3.19 and 3.21 are polynomial-time reductions. This development
has no model of computation, so the words "temps polynomial non-déterministe" are not formalised.
Everything they rest on is: Lemma 3.16 for variables and for names, the finiteness of the search
and the reduction of divergence to finitely many S-equivalence problems, the bounds on the length
of a run and on the size of the systems it builds, the statement (*) inside Theorem 3.17(2), the
characterisation inside Theorem 3.18, and the three reductions of Propositions 3.19, 3.20 and 3.21
with the size of what they build.

**Two errors in the proof of Theorem 3.17(2)**, found by trying to formalise it, and now
corrected in `these/specification.tex`. The thesis argues (*) — a positive configuration that
diverges does so without (test-2) — by a simulation `≼` that defers the test. Its first step,
"`𝒥₁ ↑s` implies `𝒥₂ ↑s`", is false: with `Γ = [ded x]` and the constraint
`x ≠ᴱ? diff[c₀,c₁]`, the two projections of `Γ` have the *same* solutions, while adding the
disequality makes them differ, so `𝒥₁` diverges and `𝒥₂` does not. And the simulation is not
preserved by (next), which discards every running process: the pending test is lost while the
disequality stays in `𝒥₁`'s system for ever. The repair, now in the write-up, fixes the
divergence witness `θ` first and then rewrites the run: each (test-2) step becomes either
nothing — the test stays pending — or (test-1) on the same test, and `θ` decides which.

**Three further imprecisions of §3.5, also corrected in `these/specification.tex`.** The
opening of §3.5.1 justifies strong termination by "chaque transition consomme au moins une
instruction", which (next) does not: it consumes the phase change a (wait) prepared, and the
measure that decreases is the one `SymbConfig.measure` formalises. The proof of Theorem 3.17(1)
bounds the size of a reachable configuration by "une telle transition introduit au plus 4
nouveaux sous-termes", which (comm) refutes — it substitutes an arbitrary emitted value, so the
new nodes are as many as the receiving process has; the write-up now carries the
accumulated-substitution argument that is formalised here, with the factor `card ι` it entails.
And the proof of Proposition 3.19 says the run of `P(Σ)` rebuilds `Σ`, where it rebuilds it
renamed and interleaved with a channel constraint per input and per output; the write-up now says
so, and why that leaves satisfiability alone.

**A third error, in the proof of Theorem 3.18.** The thesis characterises the divergent
symbolic configurations of a reachability problem by: `diff[c₀,c₁]` appears *in the frame `Φ`*
and `fst(Φ;𝒞)` is satisfiable. The first condition is not necessary — and in the encoding of
Lemma 3.11 it never holds, so the criterion as stated would make the encoding never diverge.
In that encoding `bad` is an output *channel*, so by the rules (send) and (comm) the double
value never enters the frame: it only ever appears in the equation the channel has to satisfy.
`not_sEquiv_sendSystem` is the witness, machine-checked: for the system `[X ▷? z,
z =ᴱ? diff[c₀,c₁]]` that (send) produces from `out(bad)`, the frame is empty, the first
projection is satisfied by the recipe `c₀` for the channel, the second one asks that same
recipe to be `c₁`, and the two projections are not even equivalent. The characterisation the
formalisation proves (`not_sEquiv_iff_of_accShape`) therefore reads: **one of the projections is
satisfiable and `diff[c₀,c₁]` occurs — in the frame or in an equation**.

The shape is a predicate on the system alone (`AccShape`): every item is simple unless it
publishes `diff[c₀,c₁]` or asks a simple value to be `diff[c₀,c₁]`. That the configurations
reachable from `𝒥(𝒦{bad ↦ diff[c₀,c₁]})` have it is the thesis' "par analyse des règles", and it
**is** proved: `Proc.AccOk` says that every value of a process is simple except that an output may
have `diff[c₀,c₁]` for channel, `SymbTransition.accOk` is the invariant, rule by rule — the rules
that substitute substitute a *simple* value, and the two constants being closed, a channel
`diff[c₀,c₁]` survives a substitution unchanged — and `Split.accOk_symbConfig` checks it of the
configuration the encoding of Lemma 3.7 starts from, so `not_sEquiv_iff_of_reachable` states the
characterisation for any configuration a run reaches.

That last step is what made condition (*) of Lemma 3.7 precise. `Split.SignalOnly` now says what
the thesis' (*) says — `bad` occurs only as the **channel** of the signal, whose payload is
`bad`-free — where it used to allow the signal `bad⟨bad⟩` as well. The weaker version is not
enough: with `diff[c₀,c₁]` as a payload, a communication substitutes it into the receiving
process, where it can end up nested inside a term, and an item like `enc(diff[c₀,c₁],k) =ᴱ? u`
has none of the three shapes. The signal the properties of §3.2 insert therefore carries the
public channel constant (`signalProcOn`), which (*) accepts and the barb ignores — `Emits` looks
at the channel only.

The thesis states the criterion for the *first* projection alone, with the parenthetical remark
that `fst(Σ)` is satisfiable exactly when `snd(Σ) = fst(Σ){c₀ ↦ c₁}` is, "les deux constantes
étant libres et publiques". That remark is proved: `TwoConsts` bundles two free public constants
of the same sort, `TwoConsts.swap` is the replacement exchanging them — chapter 2's replacement of
free constants, so `=ᴱ` survives it (`conv_swap`, from `Preliminaires.conv_replaceConsts`) — and
`sol_swapSys` carries a solution of a system to a solution of the exchanged system by exchanging
them in its recipes too, the exchange commuting with the first-order solution (`fo_swapSys`).
For a system whose items swap to their own second projection (`SwapsTo`, which
`swapsTo_of_fixed`, `swapsTo_pub_diff` and `swapsTo_eq_diff` establish for the three shapes, the
first asking of the non-`diff` values what the thesis does — that they mention neither constant)
the two projections are therefore satisfiable together (`satisfiable_csFst_iff_csSnd`), and
`not_sEquiv_iff_of_accShape_fst` is the criterion in the thesis' form.

What is *not* done is carrying `SwapsTo` along a run: the shape invariant above is parameterised
by the two *terms* `c₀`, `c₁`, and to add "no other value mentions either constant" to it one has
to parameterise it by the two *symbols* and re-run the eleven cases — the substitution cases go
through, a substituted value mentioning neither constant, but the refactor is not made here. So
the `fst`-only criterion applies to a system whose shape one checks, and the reachability version
(`not_sEquiv_iff_of_reachable`) is the one with the disjunction.

The two halves of the proof are the two ways the projections can be told apart
(`Specification/Access.lean`): a publication of `diff[c₀,c₁]` is separated by the *static test*
"is this parameter `c₀`?" (`not_sEquiv_of_pub_diffVal`), while an equation `u =ᴱ? diff[c₀,c₁]`
with a simple `u` makes the *double* system unsolvable (`not_sol_of_eq_diffVal`), so the two
projections cannot share a solution and Proposition 3.12(1) applies. The second half needs that
the first-order solution of a system with a simple frame is itself simple (`simpleVals_fo`),
which is where "the frame is simple" is used.

**Proposition 3.20 is proved** (`satisfiable_unifSystem_iff`): an `E`-unification problem
`u =ᴱ? v` between public terms is solvable by a public substitution exactly when the system
`{Xᵢ ▷? xᵢ}; {u =ᴱ? v}` is satisfiable. The forward direction reads the recipes off the
solution — with an empty frame they are closed public terms — and the converse closes a public
unifier by substituting free public constants for the variables it leaves, which is the
"par renommage" of the thesis' proof.

**Lemma 3.16 is proved for variables** (`Specification/SymbRename.lean`). A renaming is a
bijection of the variables of each sort; it acts on terms, values, items, systems, processes —
their binders included — and on solutions, a recipe being renamed along with the parameters it
is written over. Renaming preserves solutions (`Sol_csVren`), satisfiability, S-equivalence
(`sEquiv_csVren`), divergence (`symbDiverges_vren`) and every rule of Table 3.9
(`SymbTransition.vren`); the renaming being bijective, the renamed configuration makes the very
same step, which is the thesis' `∃ 𝒥₂'` in the sharpest form.

**And for names** (`Specification/SymbNames.lean`). A renaming of *names* — the permutation of
symbols of §3.1.1, whose action on terms is chapter 2's replacement of free constants — acts on
items, systems and symbolic configurations (`csRename`, `SymbConfig.rename`) and preserves the
first-order solution (`fo_csRename`), solutions (`Sol_csRename`), satisfiability, equivalence and
S-equivalence (`sEquiv_csRename`), divergence (`symbDiverges_rename`) and every rule of Table 3.9
(`SymbTransition.rename`), in the `iff` form as for variables. Names are easier than variables
here: a recipe is a *public* term and names are not public, so a renaming leaves the recipes of a
solution alone, and the side conditions of (recv) and (send) are about variables, so nothing has
to be transported but the freshness condition of (new) — exactly as in Lemma 3.3, which
`Specification/Renaming.lean` proves for the ordinary semantics.

**The name (new) chooses is immaterial.** `SymbConfig.NamesIn` is Definition 3.1's name invariant
extended to the constraint system the run has built, and `SymbTransition.namesIn` shows the
symbolic semantics keeps it: (comm) and the two tests record values taken from the processes,
(recv) and (send) add variables and a message the processes emit, and (new) adds its own name to
the recorded ones. Under that invariant a name fresh for the recorded ones is fresh for
everything, so the transposition of two such names fixes the configuration
(`csRename_eq_self_of_namesIn`) and carries one choice to the other: two (new) steps on the same
process reach configurations that differ by a renaming (`exists_rename_new`), hence diverge along
the same runs (`symbDivergesStar_new_iff`). That is what lets the search fix one fresh name per
(new) instead of exploring them all.

**The search is finite** (`Specification/SymbSearch.lean`). This is the sentence §3.5.1 draws
from Lemma 3.16: "la sémantique symbolique devient à branchement fini. Par le lemme de König et le
théorème 3.15, la décision de la diff-équivalence se ramène donc à un nombre fini de problèmes de
S-équivalence." Instead of quotienting by `≅nam`, the formalisation exhibits representatives.
`succs J` is a finite list: the rule (next) when a process waits, then, for each way of singling
out one running process — `picks`, which avoids asking for decidable equality of processes — the
successors that rule gives, and for each ordered pair the successor (comm) gives; the fresh
symbols are the canonical ones (`freshName`, `canonVar₁`, `canonVar₂`, chosen from the infinite
supplies of §3.1.1, which is why the list is noncomputable). Every member is a successor
(`mem_succs_transition`) and, conversely, **every successor of a well-formed configuration whose
names are recorded is `≅nam` to a member** (`exists_mem_succs`) — the finite branching, and the
place where the immateriality of every rule's fresh symbol is used. Since `≅nam` preserves
divergence (`symbDivergesStar_congNam`, Lemma 3.16's two halves together) and every rule drops the
measure, iterating `succs` with a budget of `J.measure` steps collects a finite list of constraint
systems of which one fails S-equivalence exactly when `J` diverges
(`symbDivergesStar_iff_exists_mem_sysList`); composed with Theorem 3.15 that is
`divergesStar_iff_exists_mem_sysList`, the thesis' sentence end to end. König's lemma is not
needed: the measure bounds the depth of the search uniformly, so an induction on it suffices.

**And it is bounded, not merely finite.** The decidability sentence needs only finiteness, but the
NP argument of Theorem 3.17(1) needs a polynomial bound on the branching — "le nombre de
transitions possibles à partir d'une configuration symbolique est borné polynomialement par sa
taille: choisir une transition, c'est choisir la règle et le (ou les deux) processus concernés".
Counting the three parts of `succs` gives it: with `k` running processes there are at most `1 + 2k
+ k²` successors (`length_succs_le` — one (next) step, two per process for the one rule that
branches, one per ordered pair for (comm)), and `k` is at most the measure since every process
costs an instruction (`card_running_le_instr`), whence `length_succs_le_measure`. The *collected*
list is exponential in the measure, as it must be: that is why the NP argument guesses one branch
of the search tree instead of enumerating it.

**The statement (*) is proved** (`symbDivergesStarPos_of_symbDivergesStar`,
`Specification/Replay.lean`): a positive symbolic configuration that diverges does so by a
reduction that never uses (test-2). Three pieces carry it.

*The choice* (`exists_csFlip_not_sEquiv`, `Specification/Positive.lean`): given a divergence
witness for a system, there is a choice — for each disequality, keep it as an equality or drop
it — under which the rewritten system `csFlip p` still has non-S-equivalent projections. That
is the case analysis of the corrected proof, and it is the half of (*) about constraint systems.

*The refreshing* (`exists_fresh_steps`): the rewritten run keeps the tests that (test-2)
consumed, so its configurations bind more variables than the original's, and the variables the
original run chose need not be available — the rules (recv) and (send) take their fresh
variables outside the configuration's binders, which is the convention difference recorded in
§3.4 above. By Lemma 3.16 the run can be renamed so that it only introduces variables outside a
finite set fixed in advance, and the set to avoid is the one the initial configuration binds:
bound variables only ever disappear along a run (`SymbTransition.boundVars_subset`), so that set
covers every process the rewritten run can be carrying. After the refreshing the replay needs no
renaming of its own.

*The replay* (`replay`): an induction along the refreshed run. The two runs keep the same names,
the same running processes up to *junk* — the `0`s the original's (test-2) steps leave on one
side, the pending tests and the branches (test-1) starts on the other (`RunSim`) — the same
waiting processes, and systems related by `csFlip p`. Junk never reaches the waiting multiset,
which is why (next) can always be replayed. Each (test-2) step becomes (test-1) on the same test
or no step at all, as `p` decides.

Two hypotheses are added to the thesis' statement: the configuration is well-formed in the sense
of §3.4.2 — a standing assumption there — and its system has no disequality yet, which holds of
the `𝒥(𝒦)` the semantics starts from (`symbDivergesStarPos_of_symbDivergesStar_nil`) and is what
lets the rewriting leave the initial system alone.

**Proposition 3.19 is proved** (`satisfiable_iff_reachesBad_accProc`,
`Specification/SatReduce.lean`): a constraint system `Σ` is satisfiable exactly when the process
`P(Σ)` it becomes reaches the private channel `bad`. The process runs through the items of `Σ`
in order — an input on the public channel for a deducibility constraint, an output for an entry
of the frame, a test for an equation and a test taken the other way for a disequality — and
emits on `bad` at the end (`accProc`); reaching `bad` means a symbolic run to a configuration
about to emit on it whose constraints the attacker can meet (`ReachesBad`). The last sentence of
the thesis' proof is `positive_accProc_iff`: the process is positive exactly when the system has
no disequality.

A run of `P(Σ)` rebuilds `Σ`, but not on the nose, and the two differences are what the proof
costs. The rules (recv) and (send) choose their own variable for the message the attacker sends
and for the *channel* it uses, so the system the run builds is `Σ` renamed — Lemma 3.16 again —
and interleaved with a constraint `Z ▷? z`, `z =ᴱ? c` per input and per output. Inserting such a
constraint in the middle of a system leaves satisfiability alone (`satisfiable_insert_chanPair`):
the recipe for the channel is the channel itself, and no other item can see the variable it uses,
so the first-order solution does not move. The renaming is a transposition, which also settles
the one real collision: the variable the rule picks is fresh for the *configuration*, and the
configuration does not carry the parameters of the items still to come, so it may well be one of
them — exchanging the two is exactly what repairs it. The converse direction inverts an arbitrary
run: with one running process and nothing waiting, each step is the step of that process
(`input_step_inv`, `output_step_inv`, `ite_step_inv`, `nil_step_inv`), and a test taken the wrong
way leaves `0`, from which `bad` is unreachable.

The two channels are taken of the same sort, which costs nothing and lets the barb be stated as
one equation, and the process is read in the symbolic semantics, where the thesis' `↓bad` is a
run to an emission whose constraint system is satisfiable — the sense in which Theorem 3.18 reads
accessibility with an oracle for satisfiability.

**The reduction of Proposition 3.21 is polynomial**, in the sense the thesis needs: the encoded
system has `2 + n + 5m` items (`length_sys`) and its dag — "le nombre de sous-termes distincts",
which `csSubterms`/`csSize` now define for a system as `SymbConfig.subterms` does for a
configuration — has at most `9m + n + 3` nodes (`csSize_sys_le`), every node being a link of the
tower, a link of a clause's chain, a published message, or a variable. The word "time" would need
a machine model; this is the arithmetic it rests on.

**Proposition 3.21 is proved** (`satisfiable_sys_iff`, `Specification/ThreeSat.lean`): over the
empty theory, in an untyped signature with one binary public symbol `#` and one private constant
`k`, satisfiability of intruder constraint systems encodes 3-SAT. The truth values are `c₀ =
#(k,k)` and `c₁ = #(c₀,k)`, which the frame publishes first, so that a propositional variable —
constrained before anything else is published, the thesis' arity condition on `Xⱼ` — can only
take a value the attacker builds out of them. Each clause has a private tag `kᵢ` and a *chain*
`kᵢ`, `#(kᵢ,s_{i1})`, `#(#(kᵢ,s_{i1}),s_{i2})`, `#(#(#(kᵢ,s_{i1}),s_{i2}),s_{i3})`, of which the
frame publishes the first three links ended by the propositional variable of the corresponding
literal, and the system demands the last link.

The gadget is `deduc_chain_iff`: the attacker reaches the `k`-th link exactly when one of the
first `k` literals is satisfied. Two facts make it work, and they are the thesis' "les termes
`c₀,c₁,k₁,k₂,…` se comportent comme des constantes libres privées": the private constant is not
deducible, because every published message is a `#` (`not_deduc_kst`), and neither is a tag,
because reaching one would need the constant or a message whose last component is it — which is
where "a propositional variable takes a deducible value" is used (`not_deduc_tag`). All the closed
terms of the encoding live in one tower `k`, `#(k,k)`, `#(#(k,k),k)`, …, which is what makes them
pairwise distinct (`tower_inj`) and every equation between them decidable by arithmetic.

Two lemmas about solutions had to be added to the framework
(`Specification/SymbComplete.lean`): the value a solution gives a `ded` variable is deducible
from the frame (`Sol.deducible_fo`), and an equality constraint of a well-formed system holds of
the first-order solution of the *whole* system, not just of the prefix before it
(`Sol.eqv_of_mem`). Both are the natural global forms of what `Sol_snoc` gives item by item, and
both are proved by the same induction as `SysWF.fo_pub`.

**The systems a run without (test-2) builds are positive** (`SymbTransitionsPos.positiveSys`):
every rule of `→spos` appends only publications, deducibility constraints and equalities, so an
oracle for S-equivalence *between positive systems* is all that Theorem 3.17(2) ever calls — the
sentence "sans cette règle tous les systèmes de contraintes engendrés sont positifs" of its proof.

**The three examples of §3.4.1 are proved** (`Specification/HandshakeSymb.lean`), in the concrete
signature and theory of `Specification/Handshake.lean`. Example 3.6: the main session of the
Handshake protocol, written by hand as a constraint system, is satisfiable, the solution being the
normal run (`satisfiable_sysMain`) — the thesis' arities `ar(X₁) = 1` and `ar(X₂) = 2` are the
*positions* of the two `ded` items in the chronological list, so nothing has to be said about them.
Example 3.7: publishing the true key and publishing another private constant give two systems that
are equivalent — the item they differ by is a publication, which asks nothing of a solution
(`cEquiv_sysKey`) — but not S-equivalent (`not_sEquiv_sysKey`): the test `f(dec(w₁,w₃)) =ᴱ?
dec(w₂,w₃)`, which the recipes of arity 3 allow, converts on the true key and is separated by the
group model on the other constant, its two sides being `κ · φ` and `φ · κ` — the very terms of the
dictionary attack of Example 3.5, as the thesis remarks. Example 3.8: on a *frame* — a system whose
items all publish — S-equivalence is exactly static equivalence (`sEquiv_iff_static`), stated for an
arbitrary signature since nothing of the protocol is used; closedness of the frame, which the
thesis assumes, is not needed.

**§3.5 is complete** but for the complexity statements of Theorems 3.17 and 3.18 and of
Propositions 3.19 and 3.21, which would need a machine model: what is proved here is that the
reductions are correct, that what they build is of the size the thesis claims, that the search
space a run explores is bounded and finitely branching, and that deciding divergence comes down to
finitely many S-equivalence problems.

## The complexity claims of §3.5

They are of two kinds. Theorems 3.17 and 3.18 are *relativized* upper bounds — nondeterministic
polynomial time with an oracle — and no machine model is available here; Propositions 3.19–3.21
are reductions, whose polynomial time is a statement about the size of what they build. What can
be proved without a model of computation is the arithmetic underneath. The NP argument of
Theorems 3.17 and 3.18 rests on three counting facts:

1. **runs are short** — proved (`symbSteps_le_measure`, below);
2. **the systems they build are small** — proved (`symbSteps_size_le`, below);
3. **a configuration has boundedly many successors modulo `≅nam`** — proved: the successors are
   `≅nam` to the members of an explicit list (`exists_mem_succs`, below), that list is of
   quadratic length (`length_succs_le_measure`), and deciding divergence comes down to the
   finitely many S-equivalence problems it collects (`divergesStar_iff_exists_mem_sysList`).

**Runs are short** (`symbSteps_le_measure`). A *finite* configuration is one with no replication
(`Proc.NoRepl`), and the measure is twice its instruction count plus one while a process waits
(`SymbConfig.measure`). Every rule of Table 3.9 drops it (`SymbTransition.measure_lt`): all of
them consume an instruction except (next), which consumes the waiting flag, and (wait), which
trades an instruction for that flag — whence the factor two. Only (repl) consumes nothing, and
that is what finiteness excludes. So every run has length at most the measure, which is the
search-space half of an NP argument, and the strong termination §3.5 opens with.

**The dag.** The thesis' size counts process skeletons without sharing and terms *with* sharing;
`Term.subterms` is the set of nodes of a term's dag, `SymbConfig.subterms` that of a whole
configuration, and `SymbConfig.size` the thesis' measure. `Term.ncard_subterms_subst` is the
basic estimate: substituting adds at most the dags of the values substituted in.

**Why the size claim is not a per-step count.** The thesis argues that "une telle transition
introduit au plus 4 nouveaux sous-termes dans la configuration symbolique (pour la règle (recv))",
whence a linear bound on the systems a run builds. A per-step count does not give it, for two
reasons. First, the rule that substitutes a *value* is (comm), not (recv): the new nodes are the
images of the nodes of the acting process that contain the bound variable, so there can be as many
of them as that process has nodes. Second, for a *double* configuration a node shared by the two
components has two images, one per component, so even an accounting that pays for the new nodes
with the old ones disappearing doubles.

**The accumulated substitution.** The standard argument that does give the bound is the one the
thesis' sentence hides: every term of a reachable configuration is an instance of a term of the
initial one under a *single* substitution that the run accumulates, so the nodes are counted once
however often they are shared. `Insts B D σ J` is that invariant: `D` is a finite, subterm-closed
set of nodes; every node of every component of `J` is an instance of one of them under `σ`
(`nodes`); `σ` touches only variables of `B`, has not touched the variables `J` still binds
(`unassigned`), and no value it assigns elsewhere mentions them (`avoids`). `insts_idVals` starts
a run off with `D` the dag of the initial configuration, `σ` the identity and `B` its binders.

`SymbTransition.insts` is the preservation, rule by rule: a step extends `σ` at the one variable
it consumes and adds at most **two** nodes to `D` — the fresh variables of (recv), the parameter
of (send), the name of (new), nothing at all for (comm), whose substitution is entirely absorbed
by the extension of `σ`. Two side conditions are what make it work, and they are exactly what the
thesis leaves implicit: the binders of the configuration must be *distinct*
(`boundVarsMs.Nodup`, preserved by `SymbTransition.nodup` — for finite configurations only, since
(repl) duplicates binders), so that the variable being consumed occurs in no other process and in
no item (`not_mem_vars_of_binder`); and the variables a step introduces must avoid the *initial*
binders (`AvoidsNew`), which `exists_fresh_steps` — Lemma 3.16 — always allows.

**The bound** (`symbSteps_size_le`, `symbSteps_size_le_measure`). Iterating along a run
(`SymbSteps.insts`) gives `Insts B D' σ' J'` with `|D'| ≤ |D| + 2n`; counting one instance per
component (`ncard_instances_le`, `Insts.ncard_subterms_le`) gives

> `|dag(J')| ≤ card ι · (|dag(J)| + 2n)`  and  `‖J'‖ ≤ instr(J) + card ι · (|dag(J)| + 2n)`,

and with `n ≤ measure J` a bound in the source alone. For a bi-process `card ι = 2`: this is the
thesis' linear claim, with the doubling the thesis does not mention made explicit.

# Chapter 4: the decision procedure

Begun: §4.1, §4.2 and §4.3's invariants are done. `PLAN-CH4.md` holds the plan — what the chapter
proves, what it would cost (35k–50k Lean lines, more than chapters 2 and 3 together), the seven
stages, the encoding decision, and what the
work so far has settled and found. One prerequisite of §2.2 that chapters 2 and 3 never needed is
in `Preliminaires/Unification.lean`: substitution composition, support and restriction, the two ways
a unification fails (clash and occurs check), **the existence of an idempotent most general
unifier** — by the classical algorithm, run as a lexicographic induction on the number of variables
and the size of the problem rather than as a function, and returning §4.1's convention that the
algorithm "ne crée jamais de variables" in both halves: the support *and the images* stay inside the
variables of the problem, the image half being a property of the algorithm and not of most general
unifiers in general (finding 52) — and **Lemma 4.7**, that idempotence survives
composition. A unifier can always be taken with finite support, by restriction, which is all the
records of `σ` need. The `Procedure` library (fifty-one files, ~54,200 lines) carries
§4.1.1, **all ten rules** of §4.1.2, §4.2 in full, the invariants of §4.3.1, §4.3.3 — in both its
positional and its **sharp** reading — §4.3.4, and **§4.3.5 in full**: Lemmas 4.23 and 4.24, the two
conclusions of Corollaries 4.25 to 4.27, and **Propositions 4.28 and 4.29** both rule by rule and
along a standard derivation, the arity layer §4.3.2 and §4.4 are written in,
and §4.3.2's Lemma 4.18, the tool §4.4 uses at every rule — with
which the procedure's answer is correct end to end: a derivation that reaches a resolved system
means the initial intruder constraint system **has a solution**:

| File | Thesis | Contents |
|---|---|---|
| `Preliminaires/Unification.lean` | §2.2, §4.1.2 | first-order unification, which chapters 2 and 3 never needed: substitution composition, support and restriction, the two ways a unification fails, **an idempotent most general unifier** by the classical algorithm — whose support *and images* stay inside the variables of the problem (`SuppIn`, `ImgIn`), which is §4.1's convention that the algorithm creates no variables and is a property of *that* algorithm rather than of most general unifiers, since `{x ↦ z, y ↦ z}` is one for `f(x) =? f(y)` (finding 52) — **Lemma 4.7** (idempotence survives composition), and a unifier of finite support · **And §2.2's orientation convention** — "l'algorithme substitue en priorité les variables de son second argument" — which the file now has in the form §4.5 actually spends (`exists_mgu_imgIn`): a unifiable problem each of whose equations has its left side an **instance** of its right side, the left sides being terms over `L`, has a most general unifier all of whose **images** are terms over `L`. The support form of the same claim is false at a simultaneous problem whose right sides share variables, which is finding 106. The proof is `exists_mgu_aux`'s own recursion with the variable case split so that two variables are resolved by eliminating the **right** one, and it turns on an invariant that neither "the left side is an instance of the right" nor the positional shape provides: `OrientOk` — *wherever the left side has a variable, the right side is a variable too or a term over `L`* — which the instance hypothesis implies, which decomposes, which the variable case reads, and which survives every substitution the algorithm applies · **And the thesis' own queried step, answered** (finding 89): §4.5's bound `|Σμ|¹_st ≤ |Σ|¹_st` is marked `** justification... ??` in the thesis, the reading that suggests itself (*the images of an mgu are subterms of what it unifies*) is **false** — unifying `f(x,y)` with `f(g(y),h(z))` gives `x ↦ g(h(z))`, a subterm of neither side — and what is true is that every node of an image is an **instance** of a node of the problem, `g(h(z)) = (g(y))μ`. That is `MguClosed`, now a third invariant of `exists_mgu_aux` and exposed by `exists_mgu`: *drop* and *decompose* carry it by monotonicity of the problem's nodes (`eqnSubterms_decompose_subset`, the arguments of a clash-free pair being nodes of it), and *eliminate* by reading `subterms_subst` twice (`mguClosed_elim`) — once at `σ x = uσ'`, where a node is an instance of a node of `u` or sits in an image of `σ'`, and once to pull the eliminated problem's nodes back (`eqnSubterms_map_substEqn`); the occurs check `x ∉ var(u)` is exactly what makes a node of `u` immune to the elimination, so that reading it through `σ'` and through the composite agree. Like `ImgIn` it is conditional on the support, unconditionally it fails at the identity — a problem with no variables has no variable among its nodes. One thing moved to make room: `Term.subterms` and its basic API, which lived downstream in `Specification/Bounds.lean`, are now in `Preliminaires/Subterms.lean`, upstream of all three places that read the dag · **And it is not special to the algorithm**: *every* most general unifier is closed (`MguClosed.of_mgu`), which narrows finding 52 — `SuppIn` and `ImgIn` are choices the algorithm makes, §4.5's reading is forced. Two mgus factor through each other (`Mgu.general` read both ways gives `μ = σμ` and `σ = μσ`), and the factorisation is a *renaming* exactly where it matters: if `p ∉ var(eqs)` then `(μ p)σ = p`, so `μ p` is a variable whose `σ`-image is `p` and `ImgIn σ` forces it to be `p` itself; and at a variable `z` of one of `σ`'s images, `σ z = z` by idempotence, so `(μ z)σ = z` and `μ z` is a variable again. Reading `μ p = (σ p)μ` through `subterms_subst`, a node of `μ p` is a node of `σ p` substituted — an instance of a node of the problem, by the algorithm's invariant and `σμ = μ` — or the one variable `μ z`, which is `(var z)μ` |
| `Preliminaires/CommonContext.lean` | §4.1.2 | the **greatest common context** of two terms, as a term whose holes *are* the pairs of subterms they stand for — which is what makes Lemma 4.6's grouping of identical subterms happen by itself — with substitution, size and enumeration read at the holes |
| `Procedure/Values.lean` | §3.1.4 | `=ᴱ` as an equivalence and `≠ᴱ` as a congruence for it, which chapter 3 never needed |
| `Procedure/Rewriting.lean` | §4.1.1–§4.1.2 | a rewrite step survives the replacement of constants no rule mentions, whence normality under a fresh substitution; and a replacement `{t₀ ↦ r}` changes a term only up to `=_E` |
| `Procedure/Extended.lean` | §4.1.1–§4.1.2 | **Definition 4.1** (extended systems as chronological lists, no arities), **Definition 4.2** (`▷_{Φ,𝒞}`, `⋈_Ψ`), **Definitions 4.3 and 4.9** (solutions and weak solutions), substitution through a system, the stratification invariant, the four rules of Table 4.1 and the soundness of three of them. A `pub` item **declares a parameter and nothing else**: the value it publishes is an ordinary `know (var w) t` item standing beside it, so the frame is one kind of item, `XRule Γ M t` is `know M t ∈ Γ`, and `Discard` can remove a published rule without renumbering the levels after it (finding 84). `ofItem` is therefore list-valued and `ofCSystem` a `flatMap` · And **what a reordering does not change**: every set-valued reading of a system is blind to the order of its items (`xPars_perm`, `xDed_perm`, `xBound_perm`, `xIntro_perm`, `xValVars_perm`, `xCovered_perm`, `xVars_perm`, `xSolved_perm`). The order carries the arities and nothing else, which is what makes a `pub`-free block movable |
| `Procedure/Arity.lean` | §4.3.2 | **the arity layer, read on the list**: the level of a parameter (how many the frame publishes up to it), the arity `ar(X)` of a constraint (how many it publishes before it), `maxpar`, `maxar`, and **Definition 4.6**'s stratification pre-order `⪯`, with **Lemma 4.17**(1)–(4) — a pre-order, stable under application and under a substitution that keeps the parameters and gives each variable a recipe legal at its own arity (part (5) is in `Procedure/SoUnif.lean`, with the lemma that consumes it). The bridge to the positional conditions the rules state (`subset_xPars_iff_maxpar_le`, `dedLevel_eq_nPars`) is what makes the thesis' inequalities and "legal at this position" two readings of one thing · One more thing the pre-order says, which §4.5's endgame needs: **a derivation stays below the recipe it builds** (`XDed.restrict_maxpar`) — a recipe is assembled from the recipes of the facts the derivation reads, so each of those is bounded by `maxpar` of the result, and a rule whose recipe reaches a parameter past that bound is out of reach. Read at `Discard`'s own premise `N ⪯ M` this says which rules the step may use, which is half of finding 104(3) |
| `Procedure/Resolved.lean` | §4.1.1 | **Definition 4.4**, **Lemma 4.8** (pre-resolved = saturated), and **Proposition 4.5(1)**: a resolved system is satisfiable · **Pre-resolvedness as a `List.Pairwise`** (`xPreResolved_iff_pairwise`): the second field of Definition 4.4 quantifies over positions, and `List.Pairwise`'s API — `pairwise_append` above all — is what makes a rule's preservation of it short. With it, a block of constraints asking for pairwise distinct fresh variables keeps a system pre-resolved (`xPreResolved_insert`), which is what the two `Context` rules need of the system they build · And the records' own monotonicity, read item by item (`xSolvedSo_subset_of_records`, `xSolvedSo_xSubstSo`, `xSolvedSo_xRecordsFo`) — substituting the recipes moves no record, and a first-order record is none of them · And the records read **positionally** (`mem_xSolvedSo_append`, `mem_xSolvedSo_cons`): a record is read off one item, so what a rule records beyond what it was given is exactly the one item it writes |
| `Procedure/Fresh.lean` | §4.1.1 | the fresh free public constants the construction chooses exist, so Proposition 4.5(1) assumes nothing beyond §4.1's conventions · Also the converse of its three inclusions, `var(Σ)` as a finite set having the same members as `var(Σ)` as a set (`mem_xVars_of_mem_xVarFinset`): each item's variables are covered by one of the three parts — the values, the recipes, and what the item introduces — which is what lets the seventh component, read over a `Finset`, be fed the run's hypotheses, read over a set |
| `Procedure/Main.lean` | §4.1.2 | the `=ᴱ`-invariance of the weak semantics (in the items and in the assignment), **the six main rules of Table 4.2** (Narrowing, Constrain, Context-1, Context-2, Relate, Discard) with their soundness, and the records `σ` keeps for a unifier · And **`Context-1` read as a relation of its own** (`XContext₁Step`), beside `XNarrowStep` and `XContext₂Step`: a hypothesis `XMainStep R Γ Γ'` cannot be taken apart without answering for the other five rules, and the phase this one opens is the one that needs Proposition 4.28 in its excused form |
| `Procedure/Equations.lean` | §4.1.1 | the frame `[Φλ]` and the interpretation `M[Φλ]`, **Lemmas 4.2 and 4.3** on the equations, and deducibility from a frame **is** evaluation |
| `Procedure/Correct.lean` | §4.2 | the derivation relation, **Definition 4.10** and the invariant, and **Proposition 4.12 (Correction)**, for all nine rules that produce a system: along any derivation from an initial system the invariant holds and **the procedure never invents solutions** |
| `Procedure/Initial.lean` | §4.1.1, §4.2 | **the bridge to chapter 3**: for an initial system, chapter 3's solutions are exactly chapter 4's, whence **Lemma 4.11(2)** |
| `Procedure/Complete.lean` | §4.4 | **Proposition 4.30, from an initial system** (`exists_resolved_of_initial`): a solution of an initial system is a solution of a *resolved* system reachable from it by a standard derivation. The derivation opens with the priority rules, which §4.4's order puts above the main ones, and at an initial system that is a run of `Discard` alone — "étant donné un système initial (et donc pré-résolu) `Σ₀`, la seule règle prioritaire pouvant s'appliquer est `Discard`" — which is `XStdStar`'s base case here and `exists_discarded_of_preResolved` runs it (finding 84). The invariant at an initial system is a theorem but for one field: pre-resolvedness is the `covered` sets being inside the `intro` sets, which well-formedness keeps disjoint (`xPreResolved_of_covered_subset_intro`); nothing is resolved (`xValsOk_ofCSystem`); there are no equations; and the arity bound is a solution's recipes being legal where they stand (`maxpar_le_dedLevel_of_xSatBy`). The exception is §4.1's separation of the kinds of variable, which is **false** of `ofCSystem Γ₀` — chapter 3's constraint `X ▷? x` is written with one name, so `x` is both a value's variable and the variable its own constraint introduces (`Marking.lean`'s `VKind.both`, finding 53) — and is taken as a hypothesis in the one-name statement, together with §4.1's renaming convention. · **And the separation is now a theorem**, by giving the initial system the thesis' **two names** (`ofCSystemW`, `sep_ofCSystemW`): the embedding takes the second-order variables as data — a family `W` fresh for the system and injective on its constraints, which is what §4.1 provides and what `ofItem`'s one-name reading threw away — and then a value's variable is some constraint's while a parameter is none, so no value mentions what the system introduces. The solution correspondence did not have to be redone: the renaming moves only *where* a constraint's recipe is looked up, so re-indexing the assignment along `W` (`rcW`) transports `XSatBy` item by item, a `pub` item's rule being the parameter itself and not its image — the frame is literally the same set of facts. What did have to be redone is the invariant at the renamed system, and there the sharp step is pre-resolvedness: two constraints covering the same variable would carry the same second-order name, which injectivity turns into the same item and well-formedness forbids. So **Proposition 4.30 carries no condition beside the solution**: `exists_resolved_of_initial_renClosure` asks subterm-convergence of `R` (with `E` and `R` mutually convertible, no rule with a variable for its left-hand side, and a public closed constant at each sort), the two names fresh, chapter 3's well-formedness, and `θ ⊨ Σ₀`. Property (a) comes from the opening `Discard` run (finding 84), the separation of the kinds from the two names (finding 82), and the renaming convention from the renaming closure (finding 83) — and `R` may be **finite**, as §4.1.2's own tripartition says it may be. The one-name statement is kept as `exists_resolved_of_initial_of_sep`, because it records what the conflation costs |
| `Procedure/Subsume.lean` | §4.1.3, §4.4 | **`lem:comp_std`**, the step from a derivation respecting the priorities to a **standard** one. The thesis' three points are not of one kind: (1) a rule fires only on a system saturated for the rules above it and (3) `Discard` goes to the most recently added environment rules are conditions on a *step*, so they belong in the step relation — "respecte les priorités entre règles" is exactly those two — while (2), the **stopping condition** `∀ 1 ≤ i < j ≤ n, Σᵢ ≱ Σⱼ`, is the only one that is not, and the only one this lemma is about. So a derivation is read as the **list of systems it passes through** (`List.IsChain`, with `head?` and `getLast?` pinning its ends and `length - 1` its steps), the stopping condition is read on that list in the idiom `XPreResolved.disj` uses (`NoLoop`), and `exists_chain_of_transStar`/`transStar_of_chain` are the bridge to `XTransStar`, which as a reflexive-transitive closure forgets exactly what this argument needs. The induction is the thesis' own, on the length: a derivation that loops reads `Σ₀ ⟹* Σ₁ ⟹⁺ Σ₂ ⟹* Σ` with `Σ₁ ≥ Σ₂`, the tail is replayed from `Σ₁` (`exists_replay`), and what comes out is strictly shorter because the skipped run has at least one step. It asks **two** things of the subsumption order and nothing of the rules, so it is proved abstractly: that the order transport backwards what the conclusion claims of the end — `prop:syst_equiv_sub` (4) and (5) — and that a step taken by a subsumed system be replayed by the system subsuming it (`XReplays`, which is (6)). Worth noting about the text: **(6) had its inequality reversed** (`Σ₁' ≥ Σ₁` where it must be `Σ₁ ≥ Σ₁'`), the thesis' own proof of `lem:comp_std` already using the corrected form; `procedure.tex` is now fixed (finding 85) · And two gains come free: the stopping condition comes out at **every** pair of positions, where the thesis asks it only from `Σ₁` on, and it comes out of *any* derivation keeping the solution, which is the form the remark at §4.1.3 states (`exists_noLoop_of_transStar`) |
| `Procedure/Rename.lean` | §4.1.3 | **a renaming of a whole system, binders included** (`xRen`), and §4.1.3's **subsumption order** over it (`XSubsumes`). The development had never needed the first: every substitution it applies to a system so far substitutes *into* it — `xSubstFo` at the values, `xSubstSo` at the recipes — and leaves the binders alone, because that is what a rule of the procedure does. A renaming is the other thing, and it is only definable at the sharper type `∀ τ, α τ → α τ` rather than as a `Subst`, because `pub w` holds a **variable** and not a term; the thesis can write its `ρ` as a substitution precisely because its `Φ` is a set of rules with no declarations in it. The order reads "the four components agree and `𝒩ρ ⊆ 𝒩'`" as: the two systems agree once their normality conditions are dropped (`xDropNorm`), *in order*, and `Γ'`'s normality conditions include the renamed ones. Keeping the order is how this encoding says what the thesis says with its separate `ar` — a `pub` item is never a normality condition, so the order of the parameters is part of the agreement — and the thesis' "renommage **bien formé**" then comes out as a **theorem** rather than a clause: `parLevel_subsumes` and `dedLevel_subsumes`, resting on `nPars_xRen`, `parLevel_xRen` and `dedLevel_xRen` (which need only injectivity) together with the fact that the levels do not see the normality conditions at all (`parLevel_xDropNorm`). The thesis leaves the clause to those two words because `ar` is data it carries beside the system; its own proof confirms the reading, the alternative branch where it builds a subsumption being "sinon, il existe `Y ∈ var*(Σ)` tel que `ar(Yρ) < ar(Y)`" (finding 85) · One remark of the file's header is also a **theorem** rather than a reading: the thesis asks invertibility only on the finite set `var*(Σ)` where `XSubsumes` asks for a globally invertible `Ren`, and the two are the same thing on an infinite supply of variables — an injection on a finite set extends to a bijection, because the complement of a finite set in an infinite type has the cardinality of the type (`exists_renInv_of_injOn`). **And a sharper extension, which the sixth component needs**: the same injection extends to an invertible renaming that is the **identity off the set and its image** (`exists_renInv_of_injOn_fix`, through `exists_perm_extend`). The first version goes through `Cardinal.extend_function_of_lt` and says nothing about the rest of the supply, while finding 103's two reservations — that the renaming fix the rules' variables and the names the binders are drawn from — are conditions *outside* `var*(Σ)`, so they can only be discharged from freshness if the extension is pinned there. The sharper version also needs **no** infinite supply: what closes the permutation off is a bijection between two complements of equal size inside one finite set, not a choice of fresh names · **`Discard` also replays as a phase step** (`xDiscardStep_ren`), and read back through the inverse that says a renaming **creates no discardable rule** (`exists_xDiscardStep_of_ren`) — the half of finding 104(3) that the endgame's `Discard` phase needs: the rules of `Φρ` it could remove with a derivation avoiding the rule `Context-1` added are rules `Σ`'s own saturation has already ruled out · **And the bridge from a record to a renaming**: the record's image of a rule, a constraint or an equation is the corresponding item of the *renamed* system (`mem_xRen_know_of_agree`, `mem_xRen_ded_of_agree`, `mem_xRen_eqn_of_agree`) as soon as the renaming agrees with the record on the recipes' variables, is the identity on the values' (`Val.isubst_ren_eq_self`) and fixes an equation's binders — the three readings §4.5's endgame must line up before it can compare the system a phase reaches with `Σρ`, and the last of them is finding 103's reservation of `𝒴` read at the item · **And the order is now the one the thesis' prose defines, not the one its display does** (finding 109): `XItem.isSlack` is a normality condition **or a record, of either order**, and `≥` asks the two systems to agree in order once both are dropped. The records belong in the slack because `σ'` is `σρ` "augmentée d'une substitution portant sur des variables n'apparaissant pas dans `var*(Σ)`", and because `var*` — whose renaming this side condition is about — already ignores them. Without it the endgame's `Context` case could not build the subsumption it closes with. All five clauses proved of the order went through unchanged · The second-order records are in it for the same reason read one level up: `𝒴` is a *finite family fixed with the structure*, so a record at a variable the problem never asked for is invisible to `var*` whatever its order — and the `solSo Yⱼ Mⱼ` the phase writes for a `Context` step's own fresh variables are, in the thesis, part of the record `ρ`, exactly where `ρ` is not a renaming · And the **equations** join it as well (finding 110): the thesis writes `Ψ ∪ {N ⋈ M}`, set union, so an equation the system already has is invisible — which is what the endgame's display `Σ₂' = Φ₂'; Ψρ; 𝒞ρ; 𝒩ρ; σρ` rests on, and what a list cannot say. What the order compares is then exactly what the rules **read** — the parameters, `Φ`, `𝒞` and the equality and disequality constraints — with slack on everything they only **write**: `Ψ`, `𝒩`, `σ`. That is also why the ten per-rule replays keep their proofs · What is **not** settled is the reading of the remaining components (finding 111): `Coalesce` keeps the constraint that comes first, so a `Context` block whose constraint duplicates one of `𝒞` at the same arity leaves the survivor at the *block's* position — the run permutes `𝒞`, which the thesis' set does not see and an item-by-item list equality does. The repair is positional and cheap — have the `Context` rules insert their block at the **end** of its arity zone, which the thesis' set-valued `𝒞` leaves free, and `Coalesce` then always keeps the older constraint; reading the components as multisets is the fallback and costs much more · And the **solution survives a par-free block's being moved** (`xSatBy_move_block`), which is finding 111's repair on the semantic side: the facts are a set and do not move (`xFacts_perm`, `xRunsFrom_congr_facts`), the items the block steps over see the same parameters (`xRunsFrom_congr_pars`), and the block's own items end up with a longer prefix (`xItemOk_mono_pars`) — a prefix being read only through its parameters, the same fact the slack rests on · And **what `≥` compares, as one list** (`xKeptList`, finding 113): `xDropSlack` with the constraints outside a tracked list dropped, with its length read off the two parts (`length_xKeptList`) and its value at a `Context` rule's block read off the block (`xKeptList_block₂` is empty, `xKeptList_block₁` is the rule the step derives and nothing else) |
| `Procedure/Replay.lean` | §4.1.3 | **`prop:syst_equiv_sub` (6)**, and with it `lem:comp_std` with nothing left open. Subsumption is two things at once — a renaming, and `𝒩ρ ⊆ 𝒩'` — so the replay is proved in two halves that compose. `Procedure/Rename.lean` does the renaming half, ten rules of it; this file does the other, which is that a step replays at a system with **fewer normality conditions** (`XSubN`). That is not a formality in a list encoding: `𝒩` is a *set* in the thesis and a stretch of the list here, the extra conditions sit anywhere, so each rule's split `Γ₁ ++ it :: Γ₂` has to be transported (`exists_split_cons_of_dropNorm`) and the output's own conditions matched back up. What makes it go through is that the extra conditions are invisible to every premise, for two different reasons: a normality condition contributes to no *positional* reading — `xPars`, `xSolved`, `xCovered`, `xIntro`, the facts, the levels — so all of those are read off `xDropNorm Σ` and are equal on the two systems; and every item of the poorer system is an item of the richer one, so the readings that *do* see them, `var(Σ)` through the values, only grow, and every premise reading `var(Σ)` is a **freshness** premise. `Narrowing` needed two things of its own: `Narrows` is total and **functional**, so the poorer system can be narrowed too and what comes out is forced (`forall₂_narrows_unique`); and its side condition on `𝒩` reads the conditions **negatively** — the redex may not be a subterm of one — so fewer of them is weaker. One premise did not survive the reading and had to be corrected (finding 88): `Narrowing`'s redex condition read `var*(Σ)`, where the thesis asks `t₀ ∈ st¹(Φ,𝒞)`, and (6) is **false** at the weaker reading. With both halves, `XReplays (XTrans R) XSubsumes` is a theorem over `renClosure R` (`xReplays_xSubsumes`), and `lem:comp_std`'s two hypotheses are both discharged (`exists_noLoop_xSubsumes`) · The same widening on this side, and the file's own header had already said why it would go through: a record is seen by exactly two readings, `supp(σ)` and `intro(Σ)`, and both are read negatively, so `xSolved_congr`/`xIntro_congr`/`foOk_congr` became `xSolved_mono`/`xIntro_mono`/`foOk_mono` and the ten per-rule replays kept their proofs. Every other reading stayed an equality — a record publishes no parameter, introduces no constraint, covers nothing, is no fact |
| `Procedure/TermStep.lean` | §4.5 | **what the rules do to §4.5's measure**: the other half of §4.5, `Procedure/TermMeasure.lean` having built the seven components. `lem:subst_phiN` (procedure.tex:6276–6310) is the first of the thesis' lemmas about them — a unifier cannot *create* a narrowable term — and it comes in **two** forms here, not one: the thesis' hypothesis `supp(μ)μ ⊆ st(𝒩₁)` holds of `Narrowing` and `Constrain`, which mark the unifier's support normal as they go, and fails of `Project`, which adds no normality condition at all, where what carries the inclusion is §4.1's other convention on the unifiers (finding 89). `lem:nres_idempot` is the fifth component's: an idempotent unifier that creates no variables either resolves one or **is the identity**, which is what makes `Project` either progress or change nothing — and read at one variable (`fix_of_mem_xNresSet_of_xNres_eq`) it is the half of finding 106's case split the endgame needs, `nres` not being able to stay equal while a variable of `Nres(Σ)` moves. `lem:comp_ell` is the third's, the levels of the secrets, and it needed one reading: `k₀` is a *global constant* in the thesis and a reading of the list here (`nPars`), so the hypothesis is that the step publishes no new parameter — which none of the ten rules does. Then the four components that are read off the system's own terms — `|Σ|¹_st`, `narr`, `c`, `nres` — are bundled as `XTermPre` and proved for **`Coalesce`, `Imitate`, `Project`** (`lem:term_preres`' unconditional half), for **`Discard`** (`lem:term_discard`) and for **`Relate`**, with `Constrain` dropping the second outright. The one thing §4.5 takes from the unification algorithm rather than from the system is `XMguClosed`, and finding 89 records why: the thesis' `|Σμ|¹_st ≤ |Σ|¹_st` is marked with a query of its own, the reading that suggests itself (*the images of an mgu are subterms of what it unifies*) is **false**, and what is true is that they are *instances* of subterms — which the unification layer now **proves**, and of *every* most general unifier, not just the algorithm's (`MguClosed`, `MguClosed.of_mgu`), so the system-level reading is a bridge away: a node of a pair of the system's own terms is a term of the system, `xSt` being subterm-closed (`xMguClosed_of_mgu`). **And at three of the five main rules that system-level reading is the wrong one, and false** (finding 123): `Narrowing` and the two `Context` rules unify against a *fresh* rewrite rule, so the unifier's images mention variables the system never had — narrow `f(x)` with `f(g(y)) → y` and the node `g(y)` of the image is an instance of no term of the narrowed system, so `XMguClosed` was unsatisfiable there and the third conclusion vacuous. What is true is `MguClosed` at the step's own problem: a node of an image is an instance of a node of the **redex** or of the **rule**, and both are paid for — the redex's nodes are the system's own and the rule's are `st(ℛ)`, which is exactly what the `+ |ℛ|_st` buys. The redex itself is the one node the narrowing removes, and `t₀μ = lμ` absorbs it; every other node of it is a strict subterm, which the redex cannot occur in, so the narrowing leaves it alone. So `xSt_substFo_subset_image_of_mem` and `ncard_xSt_le_of_block` now take the set the images are read against as a parameter, and the bound stays at `|Σ|¹_st + |ℛ|_st`. What is still owed is the rules recording that their unifier is most general at all — the completeness side constructs one (`exists_unifier_of_isubst_eq` returns `Mgu μ`), so this is finding 121's debt and nothing more. **And the first component is settled for all ten rules**: it never rises, and at `Narrowing` it **strictly drops** (`xNarr_lt_of_narrowing`), which is `lem:term_princ`'s leading case and the reason `narr` comes first in `𝔪_t`: the narrowable terms of what the step leaves are among the *narrowed* narrowable terms of what it left, and the redex itself — which was narrowable — is not in the image, its narrowing being `rμ`, which the step has just marked normal. Two facts about §2.5's replacement went into it that its own layer did not have: the subterms of a replaced term are the replacements of subterms together with the subterms of what was put in, and a term the redex does not reach is left alone. **And `lem:secrets`, the hardest lemma of the chapter, is proved** (`xSecrSet_subset_image_subst`): a well-founded induction on recipes under the pre-order `≺` (`wellFounded_xPrecS`), whose property (P) rests on a decomposition that in this encoding **is** the derivation — `XDed`'s `app` builds the thesis' public context and its `fact` sits at the leaves — so the thesis' case analysis on the context is an induction on the derivation, and each branch hands back a recipe that is a **node** of the one it started from, which travels between the two systems for free because node-hood does not mention the system. Its two variants (P) and (P′) are one relation apart: (P′)'s "`M₁σ'` `(≺ ∪ =)` `st(M₀σ')`" is exactly the reflexive closure of `≺`, and that strictness is what the endgame spends against the minimality of `M₁σ'`. The one branch that uses the induction hypothesis is the **transport along the substitution**, and it is the one that uses stratification — strictly, which is what stratification's first clause buys (`xPrecS_of_xRuleOk`, `xPrecS_of_xPrec_ded`). Composed with `lem:comp_ell` this gives `ℓ(Σ') ≤ ℓ(Σ)` at `Σ' = Σμ` with everything discharged but the visibility replay (`xLevelSum_le_substFo_of_xNarr_eq`) — hypothesis (4), "every rule of `Φ'^𝒩'` is a substituted rule of `Φ^𝒩`", coming from `lem:subst_phiN`'s second half (`exists_xRule_of_substFo_of_xNarr_eq`), which also settles the **fourth** component there (`xNmatch_le_substFo_of_xNarr_eq`). The lemma takes `σ'` apart into its action on **recipes** and its action on **values**, because the two halves do different work — one moves the node, the other moves the order — and the order's transport is the one thing it has to assume, which is the thesis' "`σ'` est bien formée" written out (finding 92) — and that turns out to be **Lemma 4.17(3)'s own pair**, `XLevelsOk` and `XRecordOk`, which every pre-resolution step is already proved to satisfy, so the transport is discharged from §4.3 rather than from anything new (`xSecrSet_subset_image_subst_of_record`). What *is* new is a side condition the thesis never needs: the recipes `≺` compares must be legal in the system, which `Imitate` shows is not optional — its record introduces fresh constraints carrying the resolved variable's arity. With that in place the third and fourth components are **discharged at all three pre-resolution rules** (`xLevelSum_le_{coalesce,imitate,project}`, `xNmatch_le_{coalesce,imitate,project}`), which is `lem:term_preres`' one non-obvious conclusion for them; the replay they need is `lem:inv_deduc_local`(1) for `Φ^𝒩`, added here as `xDedNorm_resolve` — **one check at the constraint the rule resolves**, since all three resolve exactly one — against the weaker `XCarriesNorm` that Lemma 4.21 needs and `Discard` gives, which is now derived from it rather than proved twice. `Project` is the one case that needs `Σ` accessible, Proposition 4.16 putting the resolved value inside `st(𝒩)` so the rule the step uses lands in `Φ'^𝒩'`. With those in hand **`lem:term_preres` is proved** — all six conclusions, for one step (`xTermPreStep_of_xStep`) and for a whole run (`xTermPreStep_of_preStar`), the conditional pair composing because the first component never rises, so equality at the ends forces equality at every step. **`lem:secrets`' other case is proved too** (`xSecrSet_subset_of_replay`): hypothesis (3b), where the system substitutes nothing but the replay **lowers** the recipe. There the transport branch vanishes — the substitution being the identity, a node of `t₁` is a node of `t₁` — so (P) needs no recursion, and the endgame needs no minimality; what is weaker is its clause (a), read at `N₀ ⪯ M₀`, which is (P) and not (P′). With it **`lem:term_discard` is proved** — all nine conclusions, unconditional, bundled as `xTermDiscard_of_discard` — and two of them came out as general facts about the last two components: `sar` is read over the **constraint variables alone** (a first-order variable has arity `0`, so it contributes nothing, and any step that moves no arity keeps `sar`), and `Qadd` is **monotone in the system but for the one thing that is not** (an equation *of* the system is not addable to it), which is where the thesis' strict drop for `Discard` comes from; finding 92 records what the second-order case would additionally assume, and finding 93 a slip in the lemma's statement. One step of its `Context` cases that the thesis marks as wanting detail — "`d'où Secr(Σ₁) ⊆ Secr(Σ₁') ⊆ Secr(Σ)`. `% ** détailler...`" — is **proved**, and generally: a rule whose value is already a **node of the value of a rule the system has**, by a recipe `⪯` that one's, adds no secret, a strict node of the smaller value being a strict node of the larger and a secret's negative conditions holding a fortiori at the smaller recipe (`xSecrSet_subset_of_rule_sub`) — and so is the branch the chapter leaves out, where the value is instead a closed reduced term, which turned out to need a **correction to the definition of `Secr`** (finding 99): the lemma now carries the thesis' own dichotomy `rμ ∈ st(t₁μ,…,tₙμ) ∪ 𝒥[∅]↓` with both branches proved. Finding 94 maps the six places the chapter flags its own proofs this way: three of the five live ones are finding 89's mgu conventions. **And `lem:term_princ`'s skeleton is in place**: the tail bound (the priority rules raise no component, along a whole run — `xTermPreStep_of_prioStar`), the lexicographic reading of the measure at each of its seven components, and the two case shapes `measT_lt_of_narr_drop` and `measT_lt_of_c_drop`, so the `Narrowing` and `Constrain` cases close on drops already proved. What is left of §4.5 is the rest of `lem:term_princ`: its `Context` cases, and the endgame where the five components are all equal, which is where the **subsumption order** finally earns its place (the stopping condition makes `Σ ≥ Σ₂` impossible, so some arity must have dropped and `sar` with it). Two links of the `Context` cases are in: the **second** component is unmoved (`cCount_context₁`/`₂` — a `Context` block holds constraints, normality conditions, an equation and at most one environment rule, and no equality constraint, which is the line the thesis opens those cases with), and the **third** does not rise at the rule `Context-1` adds (`xLevelSum_le_of_rule_node`), which is the thesis' `Secr(Σ₁) ⊆ Secr(Σ₁')` together with the levels: an inserted environment rule publishes no parameter and binds no constraint, so neither arity moves and `⪯` is the same relation, and it only *adds* a derivation, so nothing becomes less visible. That reduces `Context-1`'s `ℓ` discussion to `Context-2`'s, which is exactly how the thesis puts it ("le cas de Context-2 est similaire à celui de Context-1, la discussion sur `ℓ(Σ')` en moins"), and that reduction is now **done**: a rule that inserts a **rule-free** block and unifies does not raise `ℓ` (`xLevelSum_le_of_block`), because every rule of what it leaves is an old rule substituted — `lem:subst_phiN`'s hypothesis (4), available once `narr` has not moved — while the block's own items only *add* facts and normality conditions, so `lem:secrets` applies on the nose with the record the identity; and a block with **one** environment rule in it reduces to that case (`xLevelSum_le_of_block_rule`), which is the thesis' detour through `Σ₁'` written as list surgery. **`Context-2`'s `ℓ` clause is therefore closed** (`xLevelSum_le_context₂`): its block publishes nothing, its constraints are the fresh `Ys`, and it holds no environment rule, which are the three things the rule-free bound asks for. Factoring that out also turned the first component's four `Context` lemmas inside out — the **inclusion** `Narr(Σ') ⊆ Narr(Σ)μ` is now the statement (`xNarrSet_subset_of_block`, `_of_insert`, `_of_context₁`, `_of_context₂`) and the counting bound a one-line corollary of it, which is the right way round: `lem:secrets` needs the inclusion, not the cardinal. **And `Context-1`'s `ℓ` clause is closed too** (`xLevelSum_le_context₁`): the block cut at the rule it adds (`block₁_cut`) is definitionally the rule-free shape, and the node data the rule needs is read off the rule's own premises (`xContext₁_node`) — the thesis' dichotomy `rμ ∈ st(t₁μ,…,tₙμ) ∪ 𝒥[∅]↓`, where the first branch has the rule `Mᵢ ▷ tᵢμ` present (its value is one of the step's own normality conditions, by the unifier) and `Mᵢ ⪯ M'` because `Mᵢ` is what the context puts at a hole, hence a subterm of `M'`; and the second is finding 99's. Five lemmas about the two blocks collapsed into one apiece in the process, the rule-free part being the shape they share (`mem_flatMap_measVals_blockFree`, `xNarrSet_subset_of_blockFree`, `par_eq_none_of_mem_blockFree`, `dedVar_of_mem_blockFree`, `not_know_mem_blockFree`, with the `block₂` versions one line off each). **Components four and five follow**: hypothesis (4) of `lem:subst_phiN` at a rule-free block step is now stated once (`exists_xRule_of_block`) and both the third and the fourth read it, so `nmatch` does not rise either (`xNmatch_le_of_block`, `_of_blockFree`, `xNmatch_le_context₂`) — and there the asymmetry with `ℓ` shows: the rule `Context-1` adds leaves `ℓ` alone but *does* add a pair to `Nmatch`, which is why the thesis reads `nmatch` only after the `Discard` (finding 98). The fifth is bounded at **both** rules (`xNres_le_context₁`/`₂`): the holes' terms `yⱼμ` and the right-hand side `rμ` all land inside `lᵢμ = tᵢμ`, and the `tᵢ` are values of rules the system already has — with `lem:nres_idempot`'s `himg` left as a hypothesis, because the rule's own premises put the unifier's images inside `var(tᵢ) ∪ var(lᵢ)` and the `var(lᵢ)` are fresh, which is precisely why the thesis derives the bound in the branch where the convention gives `supp(μ) ⊆ var(l₁,…,lₙ)` — and **`himg` is no longer asked for anywhere**: its second clause, that the unifier fixes its own images' variables, follows from the support being inside `xs` together with the images' variables avoiding `xs` (`fix_of_mem_varFinset_of_supp`, which is also all `fix_of_mem_vars_isubst` ever needed), and its first follows from the thesis' convention itself (`himg_of_supp_lsVars`): if the support lies in `var(l₁,…,lₙ)` then, those variables being fresh for the system, the unifier fixes **every** variable the system has, so `tᵢμ = tᵢ` and `lᵢμ = tᵢμ` puts each image's variables inside `var(tᵢ)` — the value of a rule the system already has, which is what the component counts. **And the sixth component is settled under a renaming** (`xQadd_le_of_ren`): all three clauses of `Qadd` come back along the inverse renaming — `Discard`'s by itself (`xQaddDiscardSet_ren`), the two `Context` ones through the premise they share (`XQaddCtxOk.ren`, the mirror of `XQaddCtxOk.mono`) together with the replay of the derivation of `rμ` and of the facts the binders carry. The transport keeps the rule and the decomposition and moves only the recipes, because finding 86's family names the binders by the **hole**: renaming the decomposition would move the holes and so change the equation's own binder list, and an item of `Qadd(Σρ)` would be the renaming of nothing. That is what makes it ask the two reservations of finding 103 — the renaming fixes the rules' variables and the names the binders are drawn from, which §4.1's freshness convention and `supp(ρ) ⊆ var*(Σ)` supply where `lem:term_princ` uses them. What the premise does not give, that the renaming fix `rμ`, is read off the decomposition: a variable of `l` sits at a hole, and there the premise says where `μ` sends it — into the values' variables at an `lᵢ` or a `yⱼ`, nowhere at all at a `z_k` (`fix_imgVars_of_qaddCtx`, `subst_fix_of_qaddCtx`). The endgame does not meet `Σρ` on the nose — the thesis' `Σ₂'` has fewer rules, more equations and more normality conditions, of which it says only that inequalities on the components will be used — so the transport is packaged with the monotonicity as `xQadd_le_of_ren_mono`, whose four hypotheses are exactly what the remaining bookkeeping has to produce. **And one step of the endgame's `Discard` phase**: inserting a rule moves no `maxpar` (`maxpar_insert_know`) and adds one fact only (`mem_xFactsSyn_insert_know`), so a derivation bounded below the inserted rule's recipe is a derivation of the system without it (`xDed_drop_know_of_maxpar_lt`) — which, for every rule below `Context-1`'s insertion point, says a `Discard` there cannot reach the rule the step added (finding 104(3)) · **And the replay that phase lives on**: a derivation that uses a rule a smaller recipe makes redundant replays without it, lowering the recipe (`exists_xDed_lower_of_insert_know`), along a step and along a whole phase (`exists_xDed_lower_of_discardStar`), the pre-order itself being unmoved by a `Discard` (`xPrec_of_discardStar`). That is the thesis' "elle le reste tant qu'elle est présente" — the rule a `Context-1` step adds stays redundant while it is there, so the first system without it exists — and finding 104(3) records what it does **not** give: the mutual case, where the added rule's own witness uses the very rule one wants to protect · And the two things a `Discard` phase does **not** move, which the seventh component reads at the end of the run: no arity (`dedLevel_of_discardStar`) and no constraint (`xDed_of_discardStar`) — the step puts an equation where a rule was, and neither publishes a parameter nor introduces a variable · And **the `Discard` phase leaves the constraints in order** (`xDedList_of_discardStep`, `xDedList_of_discardStar`): the item the rule takes away is a rule of `Φ` and the item it puts there an equation, so the list of constraints is untouched — positions and all, which is what the endgame's list equality reads · And **`Relate`'s third and fourth components** (`xLevelSum_le_relate`, `xNmatch_le_relate`, finding 115): the rule appends a constraint, an equation and a normality condition and applies no unifier, so it **is** a rule-free block step at `μ = id` (`relate_eq_block`) and the two bounds are the block lemmas read there. The thesis' own display drops the normality condition, and with it two of the case's five claims are false — the rule the step reads may **enter** `Φ^𝒩`, and `Nmatch` and the secrets grow with it; what rules that out is the hypothesis both bounds already carry, that the first component has not moved, since a value entering `Φ^𝒩` enters `st(𝒩)` and leaves `Narr` as it does · And **the other two cases of `lem:term_princ`** (`measT_lt_narrowing`, `measT_lt_constrain`): `Narrowing` consumes a narrowable term so the first component drops, `Constrain` solves an equality constraint so the second does with the first unmoved (and `xSysWF_block_cut`, `xNarrSet_block_cut`, `xNarr_blockFree_of_context₁`, which cut a block at its rule: the system stays well formed, a `know` item introducing, covering and offering nothing, and the narrowable terms are the same, its value carrying none — the thesis' `Σ₁'`, where `Context-1`'s third component is read) · And **the unifier's images are marked normal by the step** (`xStNorm_image_of_block`), the support reading the first, third and fourth components all take as a hypothesis: the step's premises put the support inside the variables of the `tᵢ` and the `lᵢ`, and the unifier identifies `tᵢμ` with `lᵢμ`, which the block asks to be normal. Generic in the block, so it serves both `Context` rules and the block cut at its rule, and the priority tail raises neither — so with the three endgame-bearing cases in `Procedure/NoUnif.lean` all **five** cases of the lemma are proved | · And the bundle of invariants §4.5 reads the measure under (`XSysOk`): the four conditions of `XPhaseOkBut` that are about the *system alone*. The two left out are about the pair of the system and an assignment of recipes — which §4.5 never reads, and which are exactly the ones that stop the bundle from travelling, `XPhaseOkBut.step` asking at every step for the **new** assignment's arity bound and avoidance, which only the phase's own construction knows. Without them a step carries the bundle with nothing to discharge — the pre-resolution rules and `Discard` (`XSysOk.step`, `XSysOk.discardStep`) and the five main ones (`XSysOk.relate`, `XSysOk.constrain`, `XSysOk.narrowing`, `XSysOk.context₂`, `XSysOk.context₁`) — and so does a whole phase (`XSysOk.preStar`, `XSysOk.discardStar`, `XSysOk.prioStar`)
| `Procedure/NoUnif.lean` | §4.5 | **a pre-resolution run that applies no unifier**, which is what `lem:term_princ`'s endgame runs on and what `lem:preres_nounif` is about. `Coalesce` and `Imitate` carry no unifier at all, and `Project`'s output at `μ = id` is its second-order record alone, up to the trivial records `x ↦ x` the step still appends — so such a run applies a single second-order `ρ`, the composite of the steps' own records, and the relation carries `ρ` as an **index** rather than an existential, because the lemma's five conclusions are all statements about it and a run composes with `compSo`. The hypothesis the endgame supplies is `lem:nres_idempot`'s second half (`substFo_eq_id_of_xNres_eq`): a step that does not drop the fifth component had the identity for its unifier. `PLAN-CH4.md`'s §4d records how the thesis' `𝒳²`, `var²(𝒞₁)` and `var¹(𝒞')` read here — roles rather than types, in an encoding with one supply of variables per sort (finding 53), already separated by an invariant. **Two of the five conclusions are proved.** (ii), the support: the record of one step moves exactly the constraint that step resolves, so along a run the composite moves only a constraint the run started with or a variable no value of it mentions (`supp_of_noUnifStar`) — the thesis' `supp(ρ) ⊆ 𝒳²` in the sharper form its own commented-out version has, which is what `Imitate`'s fresh variables force. (v), the constraints' first-order variables: no step adds one (`xCovered_subset_of_noUnifStar`), a second-order substitution asking for nothing new. Both compose through one fact worth its own name — **the values keep every variable they had** (`xValVars_subset_of_noUnifStep`) — and that is where `Project` needs the step's `hunif` read at `μ = id`: the rule's value *is* the constraint's, so the constraint's variables survive the step dropping it. That premise is a field of the `project` constructor rather than something recovered from the step. **And the induction is set up.** The five conclusions are one structure `XNoUnifOk` — (iv) taken apart into three fields, plus the two that make the induction go: that the record's image on the protected variables lands in the system the run has reached, and that every non-constraint item of the start reappears substituted, which is what `Σ' = Σρ` says away from `𝒞`. Its base case is `XNoUnifOk.refl`, whose only hypotheses are Definition 4.4's two halves at `𝒞₀`. Three shared pieces of the step cases are proved: the composite *agrees* with the record the run had, as soon as the variable the step resolves is one `𝒞₁'` already holds (`compSo_eq` — the thesis' "comme ci-dessus", taken three times); a constraint asking for an application is in `𝒞₁'` (`mem_of_app`, which is why `Project` and `Imitate` never move a protected variable); and of two constraints asking for the same value at least one is (`mem_of_two`, which is `Coalesce`'s case and the one place the record is not injective). With those, the whole step case where the resolved variable is already in `𝒞₁'` is one lemma (`stepOfMem`), its `supp` and `cov` fields coming free from the run. **And `lem:preres_nounif` is proved** (`exists_noUnifOk`): the four instantiations and the induction that iterates them. `Project`, `Imitate` and `Coalesce`-when-the-resolved-variable -is-excused are each a few lines of `stepOfMem` plus the rule's own bookkeeping; the fourth — `Coalesce` when it is **not**, so that the one it resolves *to* is — is the case with content, and it is the only one where the record genuinely sends a protected variable to a protected one. There the clause that survives is the thesis': the target leaves `𝒞₁''`, which is `𝒞₁' − {X₁ ▷? t}`, and the two halves of Definition 4.4 at the smaller set are recovered from well-formedness — `X₁`'s constraint asks for the value `X₂`'s did, which is a variable because `X₂` was not excused, and `X₂`'s own constraint is gone from what the step leaves (`not_mem_ded_coalesce`), a well-formed system binding each variable once. Injectivity is kept because the target is in `𝒞₁'` while nothing else in the image is. Well-formedness along the run comes from `xSysWF_of_preStar` through `XNoUnifStar.toPreStar`, so the lemma asks for it only at the start. **And the record does not raise an arity** (`ar(Yρ) ≤ ar(Y)`, the `lev` field), which is the inequality finding 85's dichotomy is read off — either every arity is kept, and `ρ` is an invertible well-formed renaming, so `XSubsumes` holds and the derivation's stopping condition is contradicted, or one strictly drops and `sar` with it. That one came out **generic**: a step's own record satisfies Lemma 4.17(3)'s second condition (`XNoUnifStep.recordOk`, collecting the three per-rule lemmas), which bounds the arity of what it puts at a constraint by that constraint's; at anything else the record is the identity, so the only question is whether the step *introduces* the variable, and it does that only for `Imitate`'s fresh ones, which are outside the system altogether (`levStep_of_recordOk`). So the four step cases needed no case analysis for it · And the first of the two clauses the `Qadd` transport needs is **free** (`fix_xValVars_of_noUnifOk`, finding 101): the record fixes every variable the values mention, by conclusion (ii) together with §4.1's separation of the kinds of variable. Where the thesis gets that from `supp(ρ) ⊆ 𝒳²` by typing, this encoding gets it from an invariant it carries anyway — which is finding 53's conflation *paying* for once. The second clause does not follow, and is the thesis' reservation of `𝒴` — the binder family sits in no system, so nothing stops `Imitate` inventing one of its names — but it **reduces to one side condition on the system the run reaches**: the record moves only variables that system mentions (`supp_subset_xVars_of_noUnifStar`), so anything outside `var(Δ)` is fixed (`fix_of_not_mem_xVars`), and the clause is just `⟨q.1, Z q⟩ ∉ var(Δ)`. The intermediate systems come free from `var(Γ) ⊆ var(Δ)`, and `Imitate`'s premise is left alone — strengthening it would have weakened the completeness theorem · **And what the phase hands the two `Context` clauses**: a run replays every derivation of `Φ^𝒩` through its own record (`xDedNorm_of_noUnifStep`, `xDedNorm_of_noUnifStar` — `lem:inv_deduc_local`(1) at the three rules, with the record given rather than existential and the values untouched, no unifier being applied), so every **constraint** of the system the run starts from is derivable in the system it reaches, by the image of its own variable (`xDedNorm_ded_of_noUnifStar`). That is the derivation clause (b) of `Qadd` asks for at the `yⱼ`: the `Context` rule puts the fresh `Yⱼ` there and adds `Yⱼ ▷? yⱼμ`, which derives nothing at the system itself — only after the phase has resolved it is the equation addable, which is where finding 104 puts `Qadd` · **And what the phase does not create**, which is three of the four premises the endgame's comparison with `Σρ` needs: the three rules add only constraints and records, every one of which **binds** a variable, so an item of the system reached that binds none is the record's image of one at the start (`exists_mem_of_noUnifStar`) — no rule of `Φ` (`exists_know_of_noUnifStar`), no equation of `Ψ` (`exists_eqn_of_noUnifStar`), and the values' variables unchanged at both ends (`xValVars_eq_of_noUnifStar`). `Project`'s step carries one premise for this, that its unifier's support lies in the value it unified — §4.1's convention, which the rule has and which the records would otherwise smuggle variables past · The fourth premise is the one that needs `𝒞₂ = 𝒞ρ`, and **its counting step is here**: in a pre-resolved system the constraints are as many as the variables they cover (`ncard_xDed_eq_xCovered`) — each asks for a variable, two asking for the same one are the same constraint, and a well-formed system asks for one value per variable, so the covered variable *determines* the constraint. That is the thesis' `card(𝒞₂) = card(𝒞₀')`. **And `lem:preres_nounif` now carries the thesis' fourth conclusion in full**: not only that `𝒞₀ρ` stays pre-resolved but that its constraints **survive** — each reappears at the image of its variable asking for the same value (`XNoUnifOk.dedImg`, the thesis' `𝒞₀ρ ⊆ 𝒞₂`). Nothing else in the bundle gave it: `img` places the image variable in the system reached, not the constraint. `Coalesce` is the case with content — its record sends the resolved constraint's variable to one asking for the very same value — and what the other rules needed was that a step keep every constraint but the one it resolves (finding 105) · **With it the thesis' `𝒞₂ = 𝒞₀ρ` is proved** (`exists_ded_of_noUnifOk`): every constraint of the target is the record's image of one of `𝒞₀`, asking for the same value. The counting chain is `card(𝒞₂) = card(var¹(𝒞₂)) ≤ card(𝒞₀) = card(𝒞₀ρ) ≤ card(𝒞₂)`, whose `𝒞₀` end needs a second counting lemma because the system is pre-resolved only *away from* `𝒞₁` (`ncard_le_ncard_xDed_sdiff`, the surjection half alone). **So the fourth premise follows** (`exists_fact_of_noUnifOk`): every fact of the system the run leaves is the record's image of a fact of the system it started from, its value unchanged — a fact being a rule of the frame or a constraint (`ded_or_know_of_mem_xFactsSyn`, with `mem_xFactsSyn_of_ded` and `_of_know` the two ways in) · **And the record is a renaming, globally** (`exists_ren_of_noUnifOk`): a variable map on the variables outside `𝒞₁` and injective there, so it extends to an invertible `Ren` agreeing with it — and the extension fixes everything the run never reaches, which is the form finding 103's two reservations were reduced to, the record's images landing in `var*(Σ₂)` · **And one of those reservations turns out to be derivable**: the record fixes an equation's binders (`fix_binders_of_noUnifStar`), a binder being introduced by its own equation and a well-formed system introducing each variable once, so a binder is not a constraint's variable — which needed conclusion (ii) read at `var*(Σ)` rather than at its values (`supp_of_noUnifStar'`, `mem_xDed_or_fresh_of_noUnifStar'`, `fix_of_not_mem_xDed`). So the reservation is needed only for the family `Qadd`'s `Context` clauses draw *their* binders from, which sits in no system · **And with all of it the sixth component of `lem:term_princ`'s endgame is assembled** (`xQadd_le_of_run`): `qadd(Σ₂') ≤ qadd(Σ)` across a step, the pre-resolution phase that follows it and the `Discard`s that close it. The system compared with is the one the **step** started from, not the step's target — the equation a `Context` step inserts carries its fresh constraint variables, which the record sends to recipes, so renaming and record part company there — and what is left as hypotheses is the step's own bookkeeping, five readings of "the step added nothing that survives" · **And at `Context-2` those five are discharged** (`xQadd_le_context₂`): in the branch where the fifth component has not dropped the unifier's support meets the system only at the values of the rules the step reuses — which `nres` pins — the rest being the rewrite rule's own variables, which are fresh, so it **fixes every variable the system has** (`context₂_insert_data`); the step is then a pure insertion, the block's normality conditions are the reused rules' values on the nose (`lᵢμ = tᵢ`), its constraints carry the variables the clause excludes and its records carry nothing new (`context₂_readings`). **`Context-1` is closed to the same point** (`xQadd_le_context₁`): four readings are unchanged and the fifth — the value of the rule the step adds — is free too, the step's premise putting `r` inside the `lᵢ`, so `rμ` is a system term like the rest of the block; the one reading that is not free is stated as a hypothesis, that the added rule is gone from the system compared with `Σρ`, which is the thesis' two pages and finding 104(3). The `hcov` input is discharged too (`hcov_of_readings`): the readings carry one clause more — a block constraint asks for a variable of one of the `lᵢ`, hence of the value of a rule the step reuses — and stratification covers that value's variables already, which is the thesis' "par stratification de `Σ`" spent where the endgame needs it. So **both `Context` cases rest on exactly one hypothesis**, vacuous for `Context-2` · **And `Relate`'s sixth component is closed outright** (`xQadd_le_relate`), with nothing assumed: it appends a constraint, its equation and its normality condition, all three carrying the value of a rule the system already has, and it applies no unifier at all, so the readings are immediate (`relate_readings`) and it adds no environment rule to have to discard · **And the seventh component at the endgame** (`arity_eq_or_xSar_lt_of_run`): either the record keeps the arity of every variable `var*(Σ)` reads, and is the invertible well-formed renaming that contradicts the stopping condition, or `sar` strictly drops. The premise finding 107 replaces the thesis' set equality by is discharged by `𝒞₂ = 𝒞₀ρ` itself: a variable of `var*(Σ₂')` that is not an image is no constraint of `Σ₂'`, so its arity is `0`. The welcome consequence is that this component does **not** wait on finding 104(3) — that gap is about the rules, and `sar` reads the constraints · **And the seventh component is closed at all three rules** — `Context-2`, `Context-1` and `Relate` (`arity_eq_or_xSar_lt_context₂/₁/relate`), the last two **outright**. Closing `Context-1` without finding 104(3)'s hypothesis needed `context₁_readings` split: the four readings that ask nothing of the rule the step adds (`context₁_readings_free`) are what `sar` reads, the two that do are what `qadd` waits on. Two pieces of the earlier proofs came out as lemmas on the way — that an item of what a `Context` step reaches is an old item, a block item or a record (`mem_or_block_of_mem_insert`, shared by both rules), and `Relate`'s use of stratification (`hcov_of_relate_readings`, shared by its two components) · And the one hypothesis `Context-1`'s sixth component still carries is now placed: `hadded` is **clause (3) of §4.3.5's definition of standard derivations**, localised to the one rule the endgame reads it at (finding 108) — `Discard` goes to the most recently added rules first, which the thesis states, calls "techniquement nécessaire à la terminaison", and then leaves implicit. The encoding never carried it, and could not read it off the list, `Context-1` inserting its rule by arity rather than at the end. It is a side condition on derivations, like §4.1's conventions, and the sentence the thesis uses in its place — that the added rule stays discardable while present — is false · **And three of the four parts of the endgame's list equality are proved** (`xFrameList_of_noUnifStar`, finding 112): away from the constraints, the system a no-unification run reaches is the one it started from with its recipes substituted, *in order*. Each phase rule inserts and deletes only constraints and records, so the step case is three calculations and the run case is the record's own composition. What is left is the constraints, in order · **And the fourth part's first invariant** (`dedList_sublist_of_noUnifStar`): the constraints a run records nowhere keep their positions, so they stay a sublist of what the run reaches. What made it need no decoration of the run is where the condition is read — not "the record fixes them", which does not compose, but "they are recorded nowhere at the end", which does, because records only accumulate (`xSolvedSo_of_noUnifStar`: the item each rule replaces is a constraint, and a constraint records nothing) · **And its second** (`XDedAfter`, `xDedAfter_of_noUnifStar`): the constraints a run creates come last in their arity zone, carried in the same shape — "`p` before `q`" is `[p, q] <+ xDedList Γ` — so the surgery is the same two list lemmas. `Imitate`'s case is the one with content: its block inherits the resolved constraint's arity, so whatever stood before that constraint stands before the block · **And the exclusions, which close the fourth part** (`XNoUnifOk.dedTrack`): a list of constraints outside `𝒞₁` that the system records nowhere, that comes last in its arity zone, and whose arities the run keeps, is a list the run never records — so the record is the identity on it and its constraints are still constraints, **in their order**, of what the run leaves. Carried as a further field of `XNoUnifOk` rather than as an induction of its own, which is what spares the four pullbacks a standalone induction would need (finding 112). The five cases of the analysis collapse to **one**: four of them are the case where the constraint the step resolves is already in `𝒞₁'`, and the field `v'start` excludes that outright — a tracked constraint is one the start had and `𝒞₁` did not — so `ren`, `inj` and `dedImg` are not needed at all. Only `Coalesce`'s other branch has content, and there the rule's own preference for the constraint that comes **first** is what the order invariant contradicts: no arity separates the two, the step moving none and the one it keeps standing first, so `XDedAfter` would put the tracked one before it · **And the four parts combine** (`xDedList_eq_of_noUnifOk`): at a run whose start is pre-resolved, whose target is, and whose record keeps the arities, the constraints of the target **are** the constraints of the start, in the same order, asking for the same values. Three parts say where the constraints the run keeps can be and the counting says the target has no others, so the sublist has the length of the list it sits in (`List.Nodup.length_le_of_subset`, `List.Sublist.eq_of_length`). The arity hypothesis is the endgame's dichotomy, whose other branch closes `lem:term_princ` by the measure and has no comparison with `Σρ` to make · **And the parts reassemble into what `≥` actually compares** (`xDropSlack_eq_of_noUnifOk`, finding 113): `xDropSlack` is one list, interleaving the rules of `Φ` with the constraints, so the two part-equalities do not compose into it — two systems can agree on each list separately and interleave them differently. What composes is one sublist plus two counts: the run leaves `xKeptList K` — `xDropSlack` with the constraints outside `K` dropped — where it was up to a sublist (`keptList_sublist_of_noUnifStar`, `Imitate`'s block the one gap), and `length_xKeptList` adds the frame count to the constraint count, so the sublist has the length of the list it sits in and is that list. In the thesis the step does not exist, its systems being five components written side by side; it is the price of the one-list encoding, which is what gives the arities and the order for free · **And in that branch the renaming is the identity on `var(Σ)`** (`fix_of_noUnifOk_of_mem_xVars`, finding 114): a variable of `Σ` is either not a constraint of the run's start, where the record moves nothing, or one of `𝒞₀`'s, where the exclusions say the run never records it. So the subsumption the endgame builds is with the **identity** renaming, and the thesis' `var*(Σ₂') = var*(Σ)ρ` is needed for the arities, not for the comparison · **And the step that opens the phase comes out of the comparison too** (`xKeptList_context₂`, `xKeptList_context₁`, `xKeptList_relate`): in that branch the unifier fixes everything the system had (`context₂_insert_data`), so each rule is a pure insertion of its block, and the block contributes nothing to what `≥` reads — its constraints are fresh, hence untracked, and its normality conditions and equation are slack. The one exception is `Context-1`'s own rule, which sits at the block's place and which the `Discard` the endgame reads takes away again · **And `Σ ≥ Σ₂'` is assembled** (`xSubsumes_of_noUnifOk`, with `xSubsumes_of_dropSlack` and `mem_of_slack_of_noUnifOk`): in that branch the subsumption the endgame closes with is the plain equality of the two non-slack lists — no renaming — together with the slack items of `Σ` reappearing **as themselves**, the structure's `items` field carrying them through the run and the record fixing them. What the caller still supplies is one equation per rule, `xKeptList K Γ = xDropSlack Σ`, which is the step lemma above · **And `lem:term_princ`'s `Relate` case is assembled** (`measT_lt_or_subsumes_relate`): either the measure drops across the step and its priority phase, or the system the phase first makes pre-resolved is subsumed by the one the step started from — which a standard derivation's stopping condition forbids. The seven components in order: the first five are the step's bundle composed with the tail's (`xTermPreStep_relate`, `xTermPreStep_of_prioStar`), the sixth is `xQadd_le_relate`, the seventh is the dichotomy, and the `Relate` case reads its phase as a standard derivation gives it — `XPreStar` to saturation then `XDiscardStar` — and derives the unification-free run, its invariant and its renaming inside the branch (`exists_noUnif_data`), so it asks for nothing the derivation does not carry — and so do `Context-2` and `Context-1`, the latter once its fourth component stopped needing the run: `lem:subst_phiN`'s second half now travels along the **whole priority phase** (`exists_xRule_of_prioStar`), conditional on the *first* component alone, which is the form the thesis uses, and the exclusion of the rule the step adds needs nothing of the unifier either (`mem_know_of_mem_block₁`, `know_of_context₁`) — finding 117; and the cascade is run once for all the cases (`XTermMain`, `measT_lt_or_eq_of_main`): the five main components of a step and of its phase compose — without the auxiliary count of terms, which the `Context` rules raise and which is not one of the seven — so either the measure drops or all six agree and the endgame starts, and `measT_lt_or_subsumes_of_main` is the whole case skeleton — the four per-rule pieces in, the thesis' alternative out · **And `Context-2`'s own piece is its subsumption** (`xSubsumes_context₂`): the block's constraints are `𝒞₁` there, so what `≥` compares comes out of the comparison through `xKeptList_eq_dropSlack_context₂` and the zone invariant (`xDedAfter_context₂`), and the arity branch transports to the run's constraints as at `Relate` · **And its case is assembled** (`measT_lt_or_subsumes_context₂`): four arguments to the shared skeleton, with the step's own readings — that the unifier fixes everything the system had, and what its block contributes — read off its premises rather than assumed · **And `Context-1`'s case too** (`measT_lt_or_subsumes_context₁`), the case the thesis spends two pages on. Two things are its own: its **fourth** component holds only across the step *and* its phase — the rule it adds puts a pair into `Nmatch` and only the `Discard` that removes the rule brings it back down (`xNmatch_le_context₁`, finding 98(b)), which needs `𝒩` to be the step's throughout a phase (`xNormVals_of_noUnifStar`, `xNormVals_of_discardStar`) so that the `Φ^𝒩` condition pulls back at the step alone; and its **subsumption** is built at that `Discard`'s target (`xSubsumes_context₁`), where the splice needs the rule's *position* and not just the item, since deleting one occurrence of the same item at two places of a list gives two different lists · The three rules' kept-list equations are in that very shape (`xKeptList_eq_dropSlack_context₂/₁/relate`) — `Context-1`'s carrying the one item the `Discard` after it removes, which is where its subsumption is built · And **where such a run comes from** (`exists_noUnifStar_of_preStar`): a phase of pre-resolution rules **is** one as soon as the fifth component has not moved — `Coalesce` and `Imitate` carry no unifier at all and `Project`'s is then the identity (`substFo_eq_id_of_project`, `lem:nres_idempot`'s second half), whose hypotheses the rule's own premises supply. This is the hypothesis every endgame case needs, and the branch of the cascade it lives in |
| `Procedure/TermPrinc.lean` | §4.5 | **`lem:term_princ` assembled**, the five cases being proved each at the interface its own argument needs. Two of §4.5's inputs are neither consequences of the rules nor premises the thesis states — they are its **conventions**, and they travel as hypotheses of the phase (`XPhaseConv`): that every unifier a step applies is most general in the only reading that makes `|Σμ|¹_st ≤ |Σ|¹_st` true (finding 89), and that the variables the sixth component is read at — a block's witnesses and the rewrite rules' own variables — are not the system's (`XResvd`), which §4.5 needs of *every* rule of `R` because `qadd` counts over all of them. With those and the bundle `XSysOk`, each case reads off what a standard derivation carries and nothing else: `measT_lt_relate` takes the invariant at the system the step fired on, the step's two premises, the phase and the stopping condition. And `XTermSide` no longer carries finding 89's `XMguClosed` at any of its five cases: each asks instead that the step's unifier be **most general at the problem the step unifies** — `Mgu μ [(t₀, l)]` at `Narrowing`, `Mgu μ [(u, v)]` at `Constrain`, the `lᵢ` against the `tᵢ` at the two `Context` rules — a property of the rule rather than a reading of the measure, and one the completeness side constructs (finding 123). All five cases are assembled: `measT_lt_relate`, `measT_lt_context₂`, `measT_lt_context₁`, and — with no subsumption to rule out and no reservation to read — `measT_lt_narrowing_of_phase` and `measT_lt_constrain_of_phase`. What the `Context` cases still ask for beyond the bundles and their step's premises is listed with them: **§4.1's convention on the unifier and nothing else** — `supp(μ) ⊆ var(l₁,…,lₙ)` *if each `tᵢ` is an instance of `lᵢ`*, a statement about the unifier and the rule with no reference to the measure, which is what `exists_mgu` supplies at a matching problem; everything the fifth component's bound used to assume follows from it, the `lᵢ`'s variables being fresh for the system so that the unifier fixes every variable the system has and `lᵢμ = tᵢ` puts an image's variables inside the value of a rule the system already had (`himg_of_supp_lsVars`), while the *idempotence* the fourth component's own reading needs is free from the rule (`fix_of_mem_varFinset_of_supp`: the support is inside `xs` and the images' variables avoid `xs`) — finding 111's position for the block, the `Discard`'s position (finding 108's clause (3)) and — for `Context-1` — that the rule the step adds is gone by the phase's end or was there already · And **`lem:term_princ`** itself (`measT_lt_of_phase`): along one phase of a standard derivation the measure drops. Its premise is not "a main rule fired" but `XTermSide`, a step *together with the readings §4.5 takes of it* — deliberately weaker than `XMainStep`, carrying nothing about legality or freshness and instead the five things the rules do not state (finding 119). The stopping condition enters as the thesis states it, at every system the phase passes through, and three of the cases spend it. The thesis' other two conclusions, the bounds on `|Σ'|¹_st`, belong with §4.6: they are about the systems' *size*, and both are proved too. The **third** (`ncard_xSt_le_of_phase`): the size rises by at most `|ℛ|_st` along the phase, the priority rules never raising it and the step adding only the block's own terms — subterms of a rule — or, at `Narrowing`, what the replacement puts in. The **second** (`ncard_xSt_le_of_phase_of_eq`): once the five first components coincide it does not rise at all — two cases are vacuous, `Relate` never raises it, and at the two `Context` rules the fifth component's equality is what makes the step a pure insertion (finding 118), so the only term it can add is the value of the rule `Context-1` derives, which is either still there at the phase's end — and then `hadded` says the system had it already — or gone, and then nothing carries it (`XStBut`, carried along the phase by `Imitate`'s splitting a value into its subterms and by a record's leaving values alone) · And the **conditioning that puts that convention where the thesis puts it**: `XTermMain.nres` now holds only once the **fourth** component is equal too (`XTermMain.trans` propagating the condition, the fourth being monotone once the first has not moved, and `XTermPreStep.toMain` discharging it with nothing — the priority rules' bound is unconditional), and `measT_lt_or_subsumes_of_main` hands its `hqadd` *and* its `hend` all five equalities, since the branch a `Context` case works in needs the fourth as well as the fifth. The second conclusion and the run relation took the same turn: `ncard_xSt_le_of_phase_of_eq` and `XTermRun.keep` read the fourth component's equality, so a run's count is over the phases that move one of **four** components · And **the premise of that convention, proved** (finding 122). The thesis justifies the branch with "étant donné la définition de `μ`, cela signifie que pour tout `i`, `tᵢ` est une instance `lᵢ`", and from the fourth component alone **that does not follow** — `Nmatch` is read over the overreduced frame `Φ^ℱ` while the two `Context` rules read their rules from plain `Φ`, so a `tᵢ` outside `st(ℱ)` contributes no pair to `Nmatch(Σ)` and the equality of cardinals says nothing about it. From the **first and fourth together** it does, and both are equal in the branch: a `tᵢ` outside `st(ℱ)` and not closed-reduced is a *narrowable* term, the step marks `lᵢμ = tᵢμ` normal so `tᵢμ` is not narrowable in the target, and `lem:subst_phiN`'s second half — the inclusion of the narrowable terms being an equality once `narr` has not moved — puts `tᵢ` in `st(ℱ)` after all (`xNormBased_of_mem_ls`). With that the thesis' counting goes through as written (`exists_matcher_of_nmatch_eq`): the pair `(tᵢ, lᵢ)` is one `Nmatch(Σ)` counts, which needs `lᵢ` to be a **strict** subterm of `l` and so the decomposition to be proper (`Decomp.isProperSubterm_of_mem_pars`), and equal cardinals make the inclusion an equality, so the pair's image would have to lie in `Nmatch(Σ')`, which it cannot. Read at `Context-2` at the step's target (`exists_matcher_context₂`) and at `Context-1` at the phase's end (`exists_matcher_context₁`, finding 98), for which `exists_xRule_context₁` now exposes its substitution as `compSo μ ν` so that the identity `tᵢμ = lᵢμ` survives being substituted again along the phase · And **`prop:terminaison`**. Its first clause: the phase relation is well founded (`wellFounded_xTermPhase`), so no standard derivation respecting the stopping condition goes on for ever, and the reachable set is finite as soon as **branching** is (`finite_reach_of_termPhase`) — the thesis' König step eliminated, a well-founded finitely branching relation reaching finitely many points by the same induction (`finite_reflTransGen_of_wf`, expected finding 2 confirmed). Its second clause: along a run the size rises by at most `|ℛ|_st` per phase that moves one of the three components the second conclusion reads (`ncard_xSt_le_of_termRun`), and at most `narr(Γ) + c(Γ)` of those move a *monotone* component (`le_of_termRun`) · What the chapter does **not** supply, and findings 120 and 121 record: a bound on the phases where only the fifth component moves — the thesis' polynomial argument bounds the five by the *current* size, which is what the count feeds back into, so it closes no loop — and the branching counted over *most general* unifiers, without which a system has infinitely many successors even up to renaming (unify `x` with `g(y)`: besides the mgu, every `{x ↦ g(c), y ↦ c}` with `c` ground meets §4.1's conventions). The notion is not what is missing — §2.2 is formalised (`Mgu`, `exists_mgu`, `exists_mgu_imgIn`) and the completeness side both reads it and hands it over (`exists_unifier_of_isubst_eq` returns `Mgu μ`) — what is missing is mgu **uniqueness up to renaming** and the quotient by `≡` |
| `Procedure/TermMeasure.lean` | §4.5 | **§4.5's seven-component syntactic measure** `𝔪_t = (narr, c, ℓ, nmatch, nres, qadd, sar)`, read lexicographically (procedure.tex:6252–6267). It is a different measure from §4.4's semantic `>_c`, and the thesis says why both exist: "nous trouvons plus instructif de prouver la propriété de complétude indépendamment de la terminaison". **`narr(Σ)`**, the narrowable terms `st¹(Φ; 𝒞) − st(𝒩) − 𝓕[∅]↓_R`, falls out of a coincidence: `Procedure/Reduce.lean`'s `xSt` **is** the thesis' `st¹(Φ; 𝒞)` and not its `st(Σ)`, because it reads the items' `measVals` — a constraint's value, a rule's value, both sides of an equality or a disequality, and *not* a normality condition's term nor a record's — which is exactly the set `Narr(Σ)` is cut out of; it needed `xSt` proved **finite**, without which `ncard` says nothing. **`c(Σ)`** is free, the thesis saying outright that it is the one `>_c` already uses (`cCount`) — a reading to record there: `cCount` counts *items* where the thesis counts elements of a set, the conservative direction. **`ℓ(Σ) = ∑_{t ∈ Secr(Σ)} ℓ(Σ,t)`** is the component that measures *progress in learning*: the secrets (a closed reduced **subterm of** a right-hand side of `R` — the thesis writes `𝒡^∅` for the right-hand sides themselves, and finding 99 shows that `Context-1`'s closed branch is false unless the set is closed under subterms, which costs nothing because the chapter's own bound on the component already counts `|𝒡^∅|_st` — or a strict subterm of a value of `Φ^𝒩` that no constraint below `M₀` asks for and no recipe below `M₀` derives), their finiteness, and the level of a term as an `sInf` over the levels it is visible at unioned with `{k₀+1}`, so the infimum is a genuine minimum. **`nmatch(Σ)`** is the one place `R` has to be **finite**, through `st(R)` — §4.4 never needed it (finding 83). **`nres(Σ)`** reads `var¹(Φ; 𝒞)` over the same `measVals`, `xValVars` being broader. **`sar(Σ)`** needed `var*(Σ) = var(Φ; Ψ; 𝒞; 𝒩; 𝒴σ)`, which is every item's variables except that a *first-order* record contributes none · **`qadd(Σ)`** needed a decision first (finding 86): read with the binders of `∀Z̄. M ⋈ N` existential, `Qadd(Σ)` is **infinite** here and `qadd(Σ)` is not a number, the thesis fixing a *finite* set `𝒴` of second-order variables where this encoding has an infinite supply per sort because freshness runs on it. The binders are therefore named by a family fixed once, which counts the equations up to their binders' names — what `∀Z̄. M ⋈ N` means — and needs no quotient; the thesis' "`Z̄` d'arité `k₀`" is dropped, arity being positional here · **And the measure is assembled** (`measT`): every component being a natural number, the order is the plain lexicographic one on `ℕ⁷` and `wellFounded_measT` **depends on no axioms at all**, where `>_c`'s well-foundedness took three lemmas. And **`Qadd(Σ)` is finite** (`xQaddSet_finite`), the thesis' own lemma, so the sixth component is a number and the measure is complete. Four things went into it, two of them facts the thesis asserts in passing and §4.1–§4.4 never needed: a rule has finitely many **decompositions** (`Procedure/DecompFinite.lean`), whose content is `ctxsOver_finite` and which finding 16 makes three lines — a decomposition's context is a term over *holes that are the terms they stand for*, tied to `l` by nothing but "reading every hole as its term gives `l` back", so the bound is `2^|pos(l)|`, and the three lists add nothing because `mem_pars` and `nodup` leave only their order free; **filling a term's holes from a finite set gives finitely many instances** (`substsFrom_finite`), stated over an arbitrary variable type so that it counts both the recipes `D[M₁,…,Mₙ]` and the instances `rμ`; **substituting carries the subterms along**, the inclusion `Bounds.subterms_subst` does not give, by which the value `μ` puts at a variable of `lᵢ` lands in `st(Σ)`; and **`var(l) ⊆ var(l̄) ∪ {z̄}`** for a decomposition, the `yⱼ` contributing nothing of their own. Clause (c) needed the binder decision a second time over, for its constants: the thesis writes `N = M{Zₖ ↦ c_{sort(Zₖ)}}` with one closed public constant fixed per sort, and a sort has in general infinitely many, so they are a parameter `C` beside `Z` — which also makes `N` a function of `M` and clause (c) the easy one. What is left of §4.5 is `lem:term_princ` and the induction over it · And the **last component under a renaming of `var*(Σ)`**: a map injective there, carrying it onto `var*(Σ')` and raising no arity leaves `sar` alone, and lowers it strictly if it lowers one arity (`xSar_le_of_ren`, `xSar_lt_of_ren`) — so finding 85's dichotomy is now a six-line consequence (`arity_eq_or_xSar_lt`): either every arity is kept, and the renaming is invertible and well formed, so `Σ ≥ Σ'` and the derivation's stopping condition is contradicted, or `sar` drops. The inequality it splits on is what `lem:preres_nounif` now carries · **The dichotomy again, for the reading this encoding actually has** (`arity_eq_or_xSar_lt_of_zero`, finding 107): the thesis' `var*(Σ) = var(Φ; Ψ; 𝒞; 𝒩; 𝒴σ)` reads the records at the reserved family only and this encoding reads them at every second-order record, so `var*(Σ₂') = var*(Σ)ρ` is false on the nose — a `Context` step's own `Yⱼ` stay in `var*`. It costs nothing, and the reason is that `sar` sums `ar`: a resolved variable has arity `0`, and a sum does not see its zero terms. So the premise is not an equality of sets but **a variable outside the image has arity zero**, which the thesis' own `Φ₂' ⊆ Φρ` satisfies vacuously — and which also shows what the thesis' `sar(Σ₂') < sar(Σ)` needed and never stated · And **the cascade the per-rule proofs run** (`measT_lt_or_eq_of_narr` … `_of_sar`): a bound on the next component given equality on all the earlier ones either is strict — and the measure drops there — or is an equality and the proof moves on, so a per-rule proof of `lem:term_princ` is the seven of them chained with the endgame at the end |
| `Procedure/Decomp.lean` | §4.1.2 | **Definition 4.5** (the decompositions of a rewrite rule), as a public context whose *holes are the terms they stand for* — so the thesis' three groups of parameters are readings of the context, not data, and their distinctness is a matter of definition; the two computations the `Context` rules rest on — the rule `Context-1` derives is redundant, and the equation both record is correct under the assignment extended at the fresh bound variables; and **Lemma 4.6**, that every public context matching a rule's left-hand side *is* a decomposition of it, whose holes' matching public parts are over the context's own variables. On top of it sits **the data the two `Context` rules run on** (`exists_decomp_of_rules_redex`): from a public context over the values of `m` environment rules whose instance is not `R`-reduced while its arguments' are, the rule the redex uses (`Preliminaires.exists_rule_of_not_normal`), the decomposition of that rule, and — at each hole holding one of the `lᵢ` — *which* rule matches it, the thesis' `t_{jᵢ}λ = lᵢμ₀`, which is what the unifier is then taken of. And **the hole data a step runs on** (`exists_hole_data`): given those rules and a closed public term of each sort, the four hole functions `rcp`, `rcp'`, `zc`, `tv` and the fresh `Ys`, with every premise the two rules read off them — the freshness tool being `exists_fresh_holes`, one fresh variable per hole, and whatever else the caller knows of the rule it supplies there travelling with it. And **what a hole becomes is a subterm of what the context becomes** (`mem_subterms_subst_of_holeIn`), strictly smaller when the context is proper (`Decomp.size_subst_lt_of_mem_pars`), which is how the matched subterms are read as reduced — while **the public part Lemma 4.6 leaves at a hole is a sub-context of the one it started from** (`allHoles_mem_subterms_fst`), which is what the occurs-check of finding 61 reads the recipes' sizes off |
| `Procedure/Measure.lean` | §4.4 | **the semantic termination measure** Proposition 4.30 is proved against, with its order theory: the thesis' preorder `→*_R ⪰_st` on first-order terms — a preorder because a reduction can be pushed below a subterm — whose strict part is well founded by reading off each term the number of reducible positions of §2.7's `μ` and then its size; the multiset extension, well founded through mathlib's Dershowitz–Manna ordering over `ℕ ×ₗ ℕ`; and the four components `t, s, r, c` with their lexicographic order. The third, the equations `Relate` still owes, is the thesis' `R*` as a set, counted by `Set.ncard`, its finiteness carried as the hypothesis `RFinite` (finding 45). On top of them, what the ten per-rule lemmas share: the lexicographic comparison read off the four components (`measLe_of_components` and the four strict forms), and how each component moves — the terms of `Σλ` item by item, unchanged by a unifier the assignment absorbs and by the records a step keeps; the equality constraints under the two substitutions; the rules that are not totally stratified, zero on a stratified system; and the missing equations, through `lem:rfun` · **And the third component's finiteness is discharged** (`rFinite_all`): `RFinite` holds of every pair `(λ, Σ)`, so the hypothesis every per-rule lemma carries costs nothing. The thesis' two counting arguments (finding 45) are the finiteness of `Φ^S` and of the pairs one of its facts offers, and the one with content — finitely many derivations compute a given value (`finite_xDed_eq`) — is a structural induction on the *instance*: a variable instance can only come from a fact, and an application's comes from a fact or from that application over derivations of the arguments' instances |
| `Procedure/RStar.lean` | §4.4 | **the technical lemmas about the missing equations**: that a second-order substitution changes no level, so `maxpar` and `maxar` may be read in either system; **`lem:ded_phi_sigma`**, that a deduction over the rules with their recipes substituted *factors* as the image of a deduction over the rules themselves — the thesis' public context being `XDed`'s `app` steps; and **`lem:rfun` for a step that records no equation**, the inclusion that carries the measure's third component through `Project`, `Imitate`, `Coalesce`, `Constrain`, `Narrowing` and `Discard`, on the two hypotheses that the assignment absorbs the step's record (`compSo`, `compFo`) and does not move; and **`lem:rfun` in general**, for `Relate` and the `Context` rules, whose two cases are the thesis' — either the equations the step records need more parameters than the two recipes, and then the assignment has not moved on anything the family mentions, or they do not, and `Ψ₀` joins the family. Three sub-lemmas the thesis leaves implicit are proved on the way: the congruence lifts from the variables to a recipe, `⋈_{Ψ₂λ}` is contained in `⋈_{Ψ₂λ' ∪ Ψ₀λ'}` once both assignments avoid the equations' bound variables, and a *totally stratified* recipe needs exactly the parameters it mentions under any well-formed assignment — so `maxpar(M₁λ,M₂λ)` is the same on both sides. `lem:phi_strat` is `TotStrat.lean`'s `xTotStrat_subst`. And the entry point of the progression lemma's first case: a value missing an equation gives one **minimal for the subterm order**, with the sets empty at every strict subterm (`exists_rSet_nonempty_min`) · **And a derivation's frame may be restricted to the rules its own recipe can reach** (`xDed_restrict_maxpar`): every fact a derivation uses has its recipe inside the derivation's, so a constraint of small arity derives its value from the rules of small `maxpar` alone — the step the thesis' `Φ₁` refinement rests on · And **`lem:rfun` in the congruence form the `Context` branch needs** (`rStar_subst_subset_of_below`): where the step's recipes move only at arity `k` and above, the quadruples are carried across at the **old** equations alone, not at the enlarged family — which is what makes them a list a phase can carry, the equation a `Context` step records not being totally stratified until the constraints it created are resolved (findings 78–79). Everything the restricted frame can reach lies strictly below the cut: a rule's own recipe by total stratification, the recipe a derivation over it builds because every variable of that recipe is a variable of one of the rules used, and an equation the side condition admits because that condition bounds its `maxpar` by the two recipes' |
| `Procedure/Reduce.lean` | §4.4 | **what each rule does to the measure's first component**, the reducible terms of `Σλ`: `Discard`, `Constrain`, `Coalesce` and `Project` lose a value and change nothing else — their unifier is absorbed by the assignment and their records carry no term — while **`Imitate` changes the component not at all**, the values it inserts being the arguments of the one it resolves, whose instance `prop:inv_calN` says is already `R`-reduced, so the filter drops both. **`Relate`** changes it not at all either, the value of the constraint it opens having an `R`-reduced instance. **`Narrowing`** is the one that *decreases* it, and its comparison is read off two families of terms over one index set (`multiLe_map_filter`, `multiLt_map_filter`): where a term did not change it counts on both sides, where it did the new one is strictly below the old, and the filter keeps the old as soon as it keeps the new — so the system split at the item the step was guessed from gives the strict decrease (`tMulti_lt_narrowing`). The two **`Context`** rules are the ones whose assignment moves, and what that does is uniform: a reduced assignment adds no term the measure reads (`multiLe_tMulti_of_lv`), while the block they insert carries only reduced instances — the variables of the matched `lᵢ`, recorded as normalisation conditions, and the rewrite rule's right-hand side, which the subterm property puts inside one of them. So **every rule with a successor system has its first component**, and **all nine comparisons are assembled**: `Discard`, `Coalesce`, `Imitate`, `Project` and `Narrowing` do not raise the measure, while `Constrain` lowers it on the fourth component (one equality constraint fewer), `Relate` on the third (it retires a quadruple the equations owed, `rFun_lt_of_subset_of_lt`), and `Narrowing` and the two `Context` rules on the first (a redex disappears). The second component is free wherever Proposition 4.28 applies (`sCount_eq_zero_of_totStratSys`), and where it does not — `Context-1` adds a rule — the lexicographic order reads the strict first component first. `Narrowing`'s comparison reads the replacement and the assignment's own reduction **together**, since the step moves both, and the strict decrease comes from the one fact the step is guessed from: the redex occurs in the value, so the reduction there is strict and the term really changes (`exists_wit_of_hasMatch`). The two inclusions the third component's comparison asks of the rules that substitute are discharged here as well: along a standard derivation the second component is zero, so `Φ^S` is `Φ` and "the new system's rules are the images of the old ones" is a membership chase (`xFactsStrat_subset_of_totStratSys`, then `xFactsStrat_coalesce`/`_imitate`/`_project`/`_constrain` and `eqn_mem_*`) · **And the same inclusions on the cut with one rule excused** (`xFactsBelow_subset_of_totStratBut`, and its `_coalesce_but`/`_imitate_but`/`_project_but` instances): `Φ^S` is by definition the *totally stratified* rules, so a rule Proposition 4.28 excuses is not in the old system’s frame at all — which is why the rule the new system offers in its place has to be kept out of the **cut**, on the one side condition that the excused recipe needs more than `k` parameters (finding 76) · And **the frame with one recipe kept out** (`xFactsAway`, `eSubst`, `xFactsAway_subset_of_totStratBut`): the phase a `Context-1` step opens reads `Rfun*` over the cut *minus the rule that step created*, and keeping it out of the **frame** rather than out of the cut by an arity side condition is finding 76 — this development reconstructs the frame from the system, where the thesis' `Φ₁σ′` is the image of a fixed subset of `Φ`, and the two part company exactly at a rule that is not totally stratified in the old system while its image is in the new one. `xFactsBelow` is now an abbreviation for the frame with **nothing** excused, so one definition serves all four branches, and the inclusion is shorter than the arity-conditioned one it supersedes · And three small facts §4.5's endgame rests on: a substitution that fixes a value's variables fixes the value, an item's values its item, and a system's its system (`xSubstFo_eq_self`) — which is what says a step whose unifier the system's variables escape is a pure **insertion** · And **a unifier that fixes a system's values fixes the system** (`xSubstFo_eq_self_of_fix`): in the branch of `lem:term_princ` the endgame runs in, the step's unifier moves nothing the system had, so the step is a pure insertion — item for item, not just up to the measure |
| `Procedure/Survive.lean` | §4.4 | **the other conclusion of each reduction lemma**: that the assignment survives the step. What §4.2's tools did not cover is a rule that opens a *fresh* second-order variable, since the assignment of recipes then changes; satisfaction turns out not to notice — it reads the recipes only at the variables the system mentions (`XSatBy.congr_rc`), so extending the assignment at a variable fresh for `var(Σ)` leaves every item's condition as it was. **`Relate`** is done on that basis (`XSatBy.relate`): the constraint it opens holds by the deduction the step was guessed from, the equation freely, and the normalisation condition because the value's instance is `R`-reduced. **`Imitate`** is the same with the record added (`XSatBy.imitate`): the hypothesis `λ'(X) = f(λ'(X₁),…,λ'(Xₙ))` is at once what the record asks of the assignment and what makes the fresh constraints add up to the old one. **`Coalesce`**, **`Project`** and `Imitate` share their bookkeeping — replace the constraint by the record and apply it (`XSatBy.resolve`) — and what each asks of the assignment is that it already read the record as an equation, `λ(X) = Mλ`, which is how the step was guessed. **`Project`**, **`Constrain`** and the two **`Context`** rules also unify, and there the assignment does not move either: an idempotent most general unifier divides every unifier, so `λ` absorbs `μ` (`compFo μ λ = λ`, the hypothesis the measure comparisons already carry), each record of the unifier says exactly that at one variable, and `XSatBy_substFo` reads the substituted system through `compFo` (`XSatBy.substFo_records`). So nine of the ten rules are done here; `Narrowing` is the one left, and it is the one whose `λ'` has to be *built*. And the value-side counterparts of the same family (`xFacts_congr_lv`, `XItemOk.congr_lv`, `XSatBy.congr_lv`), which is what a rule that *extends* the assignment at variables fresh for the system needs: the extension is invisible to it · And, for `Context-1`, the *other* gluing: the old items' conditions read in the system the step builds, plus the block's own two conditions, make that system satisfied (`xSatBy_block₁`/`₂`, `XSatBy.of_runs_insert`), which is the shape finding 59 forces |
| `Procedure/Witness.lean` | §4.4 | **a derivation read as a public context over the system's own recipes**, which is how the three rules that rebuild their assignment read the hypothesis `θ, λ ⊨ Σ`: the constraints become a system of second-order equations `Xᵢ =? Cᵢ[M₁,…,M_m]`, the input Lemma 4.18 asks for. The reading is made precise with the uses of **one** designated environment rule left open at a variable the system does not mention: filling the hole with the rule's own recipe gives the derivation back, filling it with any recipe that deduces the rule's value from the *other* rules gives a derivation there — and this under **any** assignment of recipes, which is what makes the new assignment's constraints hold. Two readings of a derivation come with it: what a fact of a system is (`mem_xFacts_iff`), and a syntactic derivation read under the assignment over the rules alone, each use of a constraint replaced by that constraint's own derivation (`XDed.inst_of_syn_of_cons`). And **a derivation in both readings at once** (`exists_symb_ctx_of_xDed`): the recipe it builds is a public context over the rules it uses, the value it computes is that same context over their values, the context derives again under any well-formed assignment, and the value reduces as soon as the values it is built from do — which is the per-constraint datum the first-order problem's solver runs on, and which asks of the system only that its rules' recipes be legal where they stand (`XRulesLegal`) — not its well-formedness, the system a `Context` step builds not being well formed until the unifier has run (finding 60). A public context over the system's own rules derives under *any* assignment (`xDed_pub_ctx_of_xRules`), which is what gives a step's fresh second-order variables their recipes · And **the inversion a restricted frame needs** (`xDed_away_cases`): the root of a derivation over any frame, read at a recipe that merely *instantiates* to the constraint's rather than being it — either it reads a rule of that frame, and the step is `Project` at **that** rule, or it applies a public symbol to recipes derived over it, and the step is `Imitate`, the arguments agreeing with the constraint's only under the assignment. This is what the dispatch has to take in place of `xDed_ded_cases` once a rule is excused (findings 66 and 77), and because away-frame membership carries total stratification of the recipe it needs no `XTotStratSys` — which is the hypothesis a `Context-1` phase cannot supply |
| `Procedure/Discard.lean` | §4.4 | **the assignment survives a `Discard` step** (`exists_xSatBy_discard`), the one rule whose `λ'` this development builds: the frame loses a rule, so a constraint's recipe that used it has to be rebuilt, which is Lemma 4.18 applied to the system of equations `Procedure/Witness.lean` extracts. Four things beyond that (finding 47): hypothesis (1) of Lemma 4.18 in the form the application can supply (finding 46); the **records**, whose condition the thesis' proof does not check and which survive because no recipe of a well-formed system mentions a variable the system has resolved, so the new assignment may be patched at those variables unnoticed; the replacing recipe being allowed to be a **constraint's own**, which is how the progression lemma uses `Discard` and which makes the constraints' new derivations an induction on the rank of the dependency Lemma 4.18's acyclicity gives; and the new recipes' **legality**, which is Lemma 4.18's `maxpar` conclusion read through `subset_xPars_iff_maxpar_le`. With that in hand the file assembles **the thesis' `Discard` lemma in full** (`comp_discard`): the step applies, the assignment survives it, and the measure does not rise. The third conclusion needed one thing more — the measure comparisons of `Procedure/Reduce.lean` are for an assignment that does not move, which is right for the other priority rules and wrong here — so `lem:rfun` in its general form gives `rFun_le_of_step'`, whose hypotheses are exactly Lemma 4.18's conclusions · And **the side condition the `Context` rules' recorded equation needs of the pair** (`XRcAway`, `XRcOff`, `soAvoids_of_rcOff`): a variable the system does not mention, or one its equations *bind*, is its own recipe and occurs in no other's. `RcOk` constrains the assignment at the parameters only, and the `Context` equation is the first in the development to bind anything, so the invariant's `avoids` cannot be re-established without it (finding 80); it is carried as a hypothesis of the branch rather than as a ninth condition of the pre-resolution layer, and it subsumes `XPhaseOkBut.avoids` · And what each phase rule does to the constraints **in order** (`xDedList_coalesce`, `xDedList_imitate`, `xDedList_project`): every step changes the list at exactly one position, and the support of its record is exactly the element it removes — the atoms the fourth part of the endgame's list equality is built on (finding 112). Only `Coalesce` can point a constraint at an element that sits elsewhere · And the list lemma that composes them (`sublist_of_append_cons_of_not_mem`, and its block form): a sublist missing the element a step deletes is a sublist of what the step leaves. That is the shape the fourth part's invariant is carried in — the images of `𝒞`'s constraints as a **sublist** — and it makes the combine step free, `𝒞₂ = 𝒞₀ρ` giving equal lengths and a sublist of its own length being the whole list · And the bridge between the order and the levels (`dedLevel_le_of_pair_sublist`): a constraint standing before another has no greater arity, which is *why* `Coalesce` keeps the one that comes first. Duplicate-freeness is needed and not decoration — without it the pair could be matched at a later occurrence · And **what a `Context` rule's block does to the list of constraints** (`xDedList_context₂`, `dedLevel_context₂_fresh`, `xDedAfter_context₂`): the block's own constraints get the arity of the position it is inserted at, and the constraints after that position carry a strictly greater one (finding 111's zone end) — so the block comes **last in its arity zone**, which is finding 112's second invariant read at the step that opens the phase, and the input the run's own version of it needs, for both blocks (`xDedList_context₁`, `dedLevel_context₁_fresh`, `xDedAfter_context₁`), `Context-1`'s differing only by the rule it carries, which is no constraint |
| `Procedure/Rank.lean` | §4.3.3 | **Lemma 4.20's second half**: along the dependency between the constraints — one asks for a value the derivation of another computes — the recipes get smaller, either in the parameters they need or, those being equal, as subterms. The dependency is read on the values and the conclusion on the recipes, and what bridges them is Proposition 4.19 in its sharp form: every variable an environment rule's value mentions is covered by a constraint `X ⪯ M`, so either `X` occurs in the rule's recipe — and then `Xλ` is a *proper* subterm of what the derivation builds, the recipe not being a second-order variable — or its arity is below the parameters the rule needs. This is the acyclicity §4.4's constructions for `Narrowing` and `Coalesce` run on |
| `Procedure/Coalesce.lean` | §4.4 | **the assignment survives a `Coalesce` step**, the second rule whose `λ'` this development builds: the recipe that needs more parameters is replaced by the other's and the remaining constraints follow it by Lemma 4.18, the two recipes then agreeing, which is what the record `X₂ := X₁` asks. The thesis' three cases become one construction applied twice with the constraints exchanged, and the case analysis is *complete*: `coalesce_cases` proves the trichotomy the thesis' overlapping cases stand for — either the recipes are equal, or one needs no more parameters than the other and does not hold it (finding 49). The file also carries what the *measure* asks of the step, which is the one place §4.4 feeds the third component back into the construction (finding 51): the recipe the step moves must be `⋈`-equal to the one it replaces over equations the system **already** has, and `exists_eqns_replace_recipe` reads them off the thesis' hypothesis that no quadruple is missing an equation — `exists_eqns_of_rSet_empty` (two derivations of one value have `⋈`-equal recipes, by a simultaneous induction on the two derivation trees, which is the thesis' common-context descent done by the encoding), `XEqv.cut` (the step's own equation replaced by the subset that proves it) and `eq_rc_of_mem_eqn` (the thesis' `Ψ₀λ = Ψ₀λ'`). `measLe_coalesce'` then compares the measure at the recipes the step leaves, and **the thesis' `Coalesce` lemma is assembled** (`comp_coalesce`): the step applies, the assignment survives it, and the measure does not rise. Two conclusions had to be added to the construction for that — that the new recipes read the parameters only, which its own rank induction already proved and threw away, and that they avoid the variables the equations bind, as the old ones did. And the same construction **with one right-hand side given** (`exists_soSys_override`), which is what the two `Context` rules need of it: their designated constraint's context is the one the step's premise names, abstracted at a fresh hole, and that hole is where Lemma 4.18 then substitutes · **And the three run with one rule excused** (`XTotStratBut Γ e`): the step, the solution and the measure’s first component come out unconditionally, the `Rfun*` inclusion on the cut comes out on the arity side condition, and `MeasLe` together with `rFun ≤` only when nothing is excused — which is finding 67 made precise, the measure’s third component being read over the whole of `Φ^S` · And **`comp_coalesce`'s `Rfun*` inclusion is now unconditional**, read on the away-frame (finding 76): the arity side condition that kept the rule a `Context-1` step creates out of the cut is gone, the exclusion living in the frame instead. `MeasLe` and `rFun ≤` remain available only where nothing is excused (finding 67) |
| `Procedure/Narrow.lean` | §4.4 | **the assignment survives a `Narrowing` step**, the third rule whose `λ'` this development builds and the only one that moves the *values*: the step replaces a redex by a rewrite rule's right-hand side throughout the frame and the constraints, so the constraints now ask for other values, and what they ask for is the first-order problem `xᵢ =? Cᵢ[t₁{t₀↦r},…]` — in DAG-solved form by Lemma 4.20's second half, and solved index by index by `Procedure/SoUnif.lean`'s unfolding, a value being an `ι`-indexed family of terms (`exists_lv_narrows`). Besides the constraints the construction gives the one property the other items need: every value only grows by **reduction**, `xᵢλ ⟶*_R xᵢλ'`, proved by the same lexicographic measure read as an induction principle (`induction_of_lex`). The equations and disequations then hold because a reduction is an `E`-equality when `R` is sound for `E`, and the normalisation conditions and the records because what they constrain is normal already, so the reduction there is empty — Proposition 4.16 placing the records inside `st(𝒩)`. The step's recorded arguments and its unifier follow `Constrain`'s shape, and the hypothesis every unifying rule asks of the assignment is *proved* rather than assumed: the new assignment unifies the redex with the rule's left-hand side exactly as the old one did, so `compFo_of_mgu` — `Mgu.general` read index by index, no idempotence needed — absorbs the unifier. The file ends with the thesis' lemma assembled (`exists_xSatBy_measLt_narrowing`): the assignment survives the step and the measure drops, the strict decrease being read off the one fact the step is guessed from, that the redex occurs in the value (`transGen_synReplaces`, `ne_of_transGen`, `exists_wit_of_hasMatch`). The construction is now **factored**: `exists_lv_of_symb` is the solver of the first-order problem a pre-resolved system describes — index by index it is a first-order system, solved by `SoUnif`'s unfolding, acyclic by Lemma 4.20's second half — taking the per-constraint symbolic data and the redex/reduct pair, and `Narrowing`'s own lemma is a five-line application of it. The two `Context` rules will use the same solver, with the rewrite rule itself as that pair · **And Corollary 4.27**, which is what the phase after the step runs on. The restricted frame keeps only the rules the replacement did not touch, and the cut at the arity the corollary bounds the unresolved constraints by does that for free — a rule whose value held the redex is totally stratified, so both readings of `X ⪯ M` bound that arity *strictly* below its `maxpar` (`sup_dedLevel_lt_maxpar_narrowing`, finding 74), and the thesis’ explicit exclusion of `Φ₀` is not needed. The one thing this step costs that no other rule does is that the assignment itself **moves**: the thesis discharges `Rfun*(λ′,Φ₁σ′,Ψσ′,t) ⊆ Rfun*(λ,Φ₁,Ψ,t)σ′` with one sentence, "pour tout `x ∈ var(Φ₁)`, `xλ′ = xλ`", and the construction now tracks it — `exists_symb_of_narrows` says *why* a value changed (no rule whose recipe is a node of the constraint’s own held the redex), `exists_lv_of_symb` turns that into an invariant-set statement, and `xFrameVars_closed` discharges the invariance from stratification (finding 75). `rStar_eq_empty_narrowing` is the three put together, over `rStar_subst_subset_of_agree` |
| `Procedure/Resolve.lean` | §4.4 | **the thesis' lemmas for `Imitate`, `Project` and `Constrain`** (`comp_imitate`, `comp_project`, `comp_constrain`). These are the rules whose assignment does not move: what they ask of it is that it read the record as an equation already — `θ(X) = Mθ` for the two that resolve a constraint, `compFo μ lv = lv` for the two that unify — which is how the step was guessed, `xDed_ded_cases` splitting a constraint's derivation between `Imitate` (the recipes of the fresh variables) and `Project` (the rule that meets it). So each lemma is the three conclusions assembled: the step applies, the assignment survives it (`XSatBy.imitate`/`.project`/`.constrain`), and the measure does not rise — for `Constrain` it *drops*, on the fourth component. The two inclusions the third component asks for are discharged in `Procedure/Reduce.lean`, and the record fixing the parameters is read off the resolved variable not being one |
| `Procedure/Diagonal.lean` | §4.1.2, §4.4 | **finding 48's bridge**: the rules that unify ask for a first-order `μ` identifying two *values* read diagonally, which is the thesis' setting — a value there is a term — and not this encoding's, where a value is an `ι`-indexed family and a diagonal substitution cannot unify two families that differ index by index. With `ι` a subsingleton a value is its own component, so `Val.vars` is a `varFinset` and unifying values is unifying terms (`isubst_diag_eq_iff`). Together with the strengthened `exists_mgu` that gives **the unifier half of every step-existence proof once and for all** (`exists_unifier_of_isubst_eq`): from an assignment identifying two values, a `μ` and a list `xs` meeting every side condition the rules carry — unification, identity off `xs`, `xs` inside the two values' variables, `Nodup`, images that avoid `xs` (idempotence) and stay inside those variables, and the one clause about the *assignment* — that it absorbs the unifier, so the rules that unify leave the values where they are. A list version (`exists_unifier_of_isubst_eqs`) unifies the `n` pairs the two `Context` rules unify at once, which is their premise `hunif`. And the pairs themselves come from `isubst_updVars_eq_of_match`: the assignment extended by the matcher at the rewrite rule's own variables — the thesis' `λ ⊎ μ₀`, fresh for the system — identifies each rule's value with the part of the rule it matched |
| `Procedure/Fail.lean` | §4.4 | **the thesis' `Fail` lemma** (`comp_fail`): the rule does not apply to a system a solution satisfies. It is where the two halves of §4.4's machinery meet — a constraint whose head is not public has its derivation read a *fact*, so an environment rule meets it (`exists_xRule_of_not_pub`); `Xλ = Mλ` bounds the rule's parameters by `ar(X)` and total stratification turns that bound into positional legality (`subset_vars_of_totStrat`) and into the coverage of the rule's value (`subset_xCovered_of_xRuleOk`); and `t₀λ = tλ` makes the two values unifiable, which with one index is a unifier of terms (`exists_unifier_of_isubst_eq`). `Fail`'s premise denies exactly that conjunction. What the encoding adds is one hypothesis the thesis never states — that no variable of the values is one the system introduces — because `Fail`'s premise is the negation of `Project`'s applicability and so carries `Project`'s bookkeeping; it is §4.1's separation of the kinds, false exactly for `Marking.lean`'s fourth kind (finding 53). With Lemma 4.8 it gives the **progress** statement the progression lemmas open with (`exists_xStep_of_not_preResolved`): a satisfied system is pre-resolved or steps, and never to `⊥` |
| `Procedure/PrePhase.lean` | §4.4.3 | **the pre-resolution phase of a standard derivation**, and the dispatch it runs on. `exists_dec_of_not_preResolved` is Lemma 4.8 read *forwards* — a system that is not pre-resolved has a constraint asking for an **application**, or two constraints asking for one **variable** — because the rule that must fire is the one the *solution* dictates, not the one the syntax offers: `xDed_ded_cases` splits the constraint's derivation into `Project` (it reads a rule of the frame, and `exists_project_data` supplies the unifier) and `Imitate` (it applies the symbol, and `exists_imitate_data` gives the arguments' recipes to fresh variables), with `comp_fail` excluding the third possibility, and two constraints on one value are `Coalesce`'s (`exists_pre_step_of_not_preResolved`). Above the dispatch, `exists_preResolved_of_steps` iterates it on §4.1.3's measure to a pre-resolved system, carrying an abstract invariant, the solution, the measure's non-increase and the `rFun` inequality beside it — the latter being how the thesis' `Rfun* ⊆ Rfun*` propagates (finding 64). The rules move the recipes but never the values, so one `λ` runs the whole phase Below both sits the phase with **no hypothesis left but the solution** (`XPhaseOk`, `exists_preResolved`): the five conditions on the system and the two on the pair are all preserved by a step — the kinds' separation like `XKindsOk` (`sep_of_step`), the arity bound and the avoidance of the equations' binders by each rule's own account of how the assignment moves (`Coalesce` lowers the parameters needed, `Project` moves nothing, `Imitate` moves only at fresh variables given *arguments* of a recipe it already had), and the missing-equation sets stay empty because the measure's third component is compared pointwise. Two conditions turned out to be well-formedness read at an item rather than invariants at all. It also carries **the third conclusion of Corollaries 4.25 to 4.27** — the `Φ₁` refinement (`exists_xDed_restricted_ne`): a constraint on a value that is not pre-resolved is derivable from the rules whose recipes need at most `ar(X)` parameters and are *not* the one a `Context-1` step has published. The derivation is read over the system's rules as written, restricted by that bound and to the nodes of the constraint's own recipe, the published recipe excluded by Lemma 4.17(5), and only then are the survivors shown totally stratified — which asks of Proposition 4.28 only its **excused** form, and so works in the middle of a phase (finding 66). And the phase runs the **four** priority rules of Table 4.3, `Discard` included (`XPrioResolved`, `exists_prioResolved`): saturation for them is pre-resolvedness together with `lem:comp_prio`'s property (a), that no published rule asks for a bare variable — which is what `Discard` is for (finding 68). `exists_discard_data` is that argument: Proposition 4.19 gives a constraint with `X ⪯ M`, well-formedness gives one in the prefix, and pre-resolvedness makes them the same. The phase runs in a **class of values** (`SubClosed`): the `R`-reduced ones where `Relate` has been run to exhaustion, `sst(t₀)` where it has just fired, and their intersection where both apply — one statement for all three cases of `lem:comp_prio` (`XPreData`, `exists_pre_step_of_preData`, `exists_prioResolved_seq_of_preData`). Reading `Rfun` at reduced values only is the thesis' own quantifier and it removes a hypothesis that is *not* an invariant, the normality of the published rules' values (finding 71); what `Coalesce` needs of the class comes free from Proposition 4.16 (`normal_of_mem_xNps`). The phase a `Relate` step opens begins with the step the thesis never writes down (`exists_pre_step_of_single`): `Coalesce` cannot fire, because `Relate` leaves one value not pre-resolved with one constraint asking for it (`single_of_relate`), so the first step asks nothing of the quadruples — which is why `cor:appl_relate` is stated for a run of *one or more* rules. It also carries the equations the phase reads `Rfun*` over (`XEqnsOk`): the thesis' `Ψ`, the equations the system had *before* the main rule, which is the half Proposition 4.29 covers — the equation `Relate` or a `Context` rule records is not totally stratified until the constraint it created is resolved (finding 69). Each of the three rules carries `Ψ` to its own image, stratification and all, which needed the record each rule applies to be *named* rather than existential (`xRecordOk_coalesce`, `xRecordOk_imitate`, `xRecordOk_project`). Because of that `XPhaseOk` splits: `XPhaseOkBut` is the invariant *without* Proposition 4.29, which the phase carries, and 4.29 comes back at the pre-resolved end — `xTotStratEqns_of_preStar` where the phase opened with it, `xTotStratEqns_relate` where a `Relate` step opened it. The two main rules that record no recipe keep the rest of it: `XPhaseOkBut.relate` (whose fresh constraint takes the whole system for its arity, so the recipe the assignment gives it is legal there) and `XPhaseOk.constrain` (which keeps 4.29 too, recording no equation) · **And the whole phase now runs with one rule excused** (findings 66, 67, 76 and 77), which is what a phase a `Context-1` step opens needs. Everything is read on the away-frame: the dispatch takes the **restricted** derivation rather than computing it from the solution, so `xDed_away_cases` replaces `xDed_ded_cases` and the `Project` case lands at a rule the frame *keeps* — which is the point of excluding one, and which also means the rule's total stratification comes from frame membership instead of from `XTotStratSys`. Proposition 4.28 left `XPhaseOkBut` for `XPreData`, beside the equations and the bound `k`, because the excused recipe moves by each step's record exactly as the equations do; `XPhaseOkBut` is down to seven fields and three of its preservation lemmas got shorter, while `XPhaseOk` keeps 4.28 for the three cases that publish no recipe. The cost is finding 67, carried as one `Prop` flag on `XPreRun`: where nothing is excused the measure comes out in both readings, and where something is the phase is carried by the first component alone, which the three rules give unconditionally. |
| `Procedure/Context.lean` | §4.4 | **the assignment the two `Context` rules move to**, in the stages the thesis builds it in. The step fires at a redex inside the value a constraint's derivation computes, and what it offers is the same public context over the same rules with the *reduct* in place of the sub-context that held the redex — so both the recipe and the value of that constraint change, and every other constraint follows. The **recipes** move by Lemma 4.18 at a fresh hole standing for the replaced sub-recipe (`exists_rc_replace_hole`): what comes out is the new assignment, the designated constraint's equation, the other constraints' conditions — their contexts being unchanged — and Lemma 4.18's three comparisons, which `lem:rfun` and §4.3's arity conditions ask for. The **values** are then the solution of the first-order problem those new recipes describe, which `Procedure/Narrow.lean`'s `exists_lv_of_symb` solves. The two halves are assembled in `exists_xSatBy_context`: from the step's premise — a derivation with one sub-derivation left open (`CtxHole`) — the offered recipe and the reduct it derives, it returns the moved pair, the system satisfied by it, and the pointwise reductions the measure is spent on. Lemma 4.18's own two hypotheses come from the decomposition: the offered recipe is `⪰` the replaced one (`xPrec_subst_holes`) and so no image of a variable it names holds that recipe (`not_mem_subterms_of_subst_holes`). And the items the step does not touch are read again at the moved assignment by `XItemOk.reduces`, which is `Narrowing`'s transfer with the identity as the replacement. On top of all that sit **the thesis' two lemmas** (`comp_context₁`, `comp_context₂`): the step applies, the moved assignment satisfies the system it produces, and the measure drops on its first component — the values having reduced, strictly at the constraint the step was guessed from · **And the premise is now built too**, which is what the progression lemma's third case needs of it: the constraint's derivation read as a public context over variables standing for the rules it uses (`exists_pub_ctx_of_xDed`), the sub-context the reduction happens at (`exists_subctx_redex`, the thesis' depth-maximal position), Lemma 4.6's cut of the rewrite rule along it (`exists_context_data`), and the hole itself (`exists_ctxHole`) — opened by replacing that sub-context by a fresh variable throughout, so that the position never has to be named, and filled again by `subst_oneSubst_of_synReplaces`; its ranking clause is `covering_lt_of_uses` at each rule the context stands over, its derivation clause is the context read as a derivation again (`xDed_subst_of_pub`), and the hole is seen to **occur** on the value side — the replacement fired where the sub-context sits (`Replaces.subset_varFinset_of_hasMatch`), which is what the measure's strict drop is read at (finding 62) · **And the block's own items hold**: what a proper decomposition's holes are matched to is reduced (`Decomp.normal_subst_of_mem_pars` — a proper subterm of the redex, hence inside one of the arguments the depth-maximal position was chosen to have reduced), so the normalisation conditions hold (`xItemOk_norm_hole`) and are unmoved by the step's own reduction (`isubst_eq_of_normal`), and each fresh constraint holds with the hole's own public context for its recipe (`xItemOk_ded_hole`), with Lemma 4.18's two comparisons off a single proper-subterm condition at each hole (`isProperSubterm_rc_ctx`, `isProperSubterm_of_hole_ctx` — the recipe a step gives a fresh variable is strictly inside the one it replaces, which is the occurs-check `Context-1` spends). The two assignments the step starts from are named as well (`exists_rc_fam`, `exists_lv_match`): the recipes extended at the fresh second-order variables by the holes' contexts, and the values extended at the rewrite rule's own variables by the matcher. The unifier and the seven premises read off it are `exists_unifier_context`, the rule the step learns is derived from the one fact its block inserts (`xDed_offered_context₁`, finding 59 in one line), and that rule's own reduct is reduced (`normal_subst_of_rsub`) · And **the `Rfun*` conclusion of the `Context-2` lemma** (`rStar_eq_empty_context₂`, `rStar_eq_empty_context₂_of_move`): the block offers no rule, so the new frame is the image of the old one; it publishes nothing and its constraints are fresh, so the levels are the old ones; and it moves neither the values nor the recipes the frame below the cut reads — the latter by **Lemma 4.18's movement clause in its arity form** (finding 79), which `exists_rc_replace_hole` now proves: a recipe that moved has a variable of its own context that moved, and total stratification of that context puts the variable's arity strictly below the constraint's, so reading the chain down, only the designated constraint's recipe and those of strictly larger arity move |
| `Procedure/ContextStep.lean` | §4.4.3 | **the progression lemma's third case at a variable a constraint asks for**, end to end: from the constraint `X₀ ▷? x₀` whose value still reduces and the minimality the dispatch chose it with, one of the two `Context` rules fires, the pair it moves to satisfies the system it produces, and the measure drops. The chain is findings 59–62's: the constraint's derivation read as a public context over the rules it uses and the redex cut out of it (`exists_context_data`); those rules legal at the constraint's own position (`xRecipeOpen_of_pub_ctx`); the hole data with the fresh second-order variables (`exists_hole_data`), each hole carrying the public sub-context Lemma 4.6 left there; the assignment extended at the rewrite rule's variables by the matcher (`exists_lv_match`) and at the hole by the redex's value; the unifier (`exists_unifier_context`); the fresh variables' recipes (`exists_rc_fam`); the premise (`exists_ctxHole`); the moved pair (`exists_xSatBy_context`); the block's own two conditions glued to the old items' (`xSatBy_block₁`/`₂`); and the thesis' two lemmas. Both rules are here, dispatched on `decomp_rule_cases` · **And what the phase the step opens needs is handed out with it**: the cut `ar(X₀)`, the bound Corollary 4.26 gives at it (`dedLevel_xVnps_le_context₂`) and the `Rfun*` transfer — on **both** sides now, the four arguments being read at the block abstractly (`dedLevel_xVnps_le_context`, `rStar_eq_empty_block(_of_move)`) and instantiated twice. The `Context-1` branch hands out its excused recipe by name beside them, and differs in exactly two places: the frame it reads `Rfun*` over leaves the rule it publishes out (`xFactsAway_context₁`), and the set over which `λ'` has to agree with `λ` is enlarged by `var(r)` — the stability clause asks that set to be closed under the rules of the system the step *builds*, the published rule's `maxpar` is at most the cut, and its value is the rewrite rule's right-hand side (`xRule_block₁`). Enlarging costs nothing because §4.1's renaming convention makes those variables fresh, so no constraint of the system asks for one and the conditions on the set's members hold there vacuously (finding 77) · **And every `Context` step is also available with its block at the end of its arity zone** (`XContext₂Step.move`, `XContext₁Step.move`, finding 111), the two targets differing by exactly a `pub`-free block's position. Nothing in the premises resisted: those about the system the step starts from are literally unchanged, `hleg` and `hcovls` are monotone in the prefix, and `FoOk` reads `xSolved`, which a reordering does not see |
| `Procedure/FreeVars.lean` | §4.4 | **the thesis' `Normalize-free-variables` lemma** (`comp_norm_free_vars`), the one lemma of §4.4 that is not about a rule: the system does not move, only the assignment does. A variable the system mentions in an equation or a disequation but that **no deduction constraint asks for** is one Proposition 4.19 keeps out of the environment rules too, so neither the facts (`xFacts_congr_lv_of_ruleVars`) nor the constraints read it: replacing its value by the `R`-normal form (`normLv`, which exists because `R` terminates) leaves every item satisfied — the rest of the system by `Context.lean`'s `xRunsFrom_reduces`, the transfer along a *reduced* assignment — and strictly lowers the measure's first component, read off the one item that mentions the variable (`multiLt_itemTerms_of_lv`, with the inequality of the two instances coming from `subst_eq_of_subst_eq`). It is `lem:comp_prio`'s third case, sub-case (a), and the reason the progression lemma concludes with `Σ ⟹* Σ'`: here the derivation is empty and it is `λ` that progresses |
| `Procedure/RuleFresh.lean` | §4.1 | **§4.1's renaming convention, discharged**: `XRulesFresh` and its proof for `renClosure R`. A rule's variables are renamed off the finitely many a system mentions **together with the substitution that undoes the renaming** (`exists_fresh_ren`), the two built in one induction — which is why no injectivity has to be stated: what a rule needs of a fresh variant is not that its variables be distinct but that the old instance be recovered through it, and the induction carries exactly that, each step choosing a variable fresh for the images already used. Read against `R` itself the convention is not merely unproved but **false** for a finite `R` with a rule that has a variable, a derivation planting a renamed copy of that rule's variables into the system it reaches — so finiteness is not a weakening of it but incompatible with it (finding 83). And `var(r) ⊆ var(l)`, which §4.1.2 reads off convergence, comes off the subterm property instead (`rhsVars_of_subtermProperty`) |
| `Procedure/Progress.lean` | §4.4 | **the progression lemma's case analysis and Proposition 4.30's induction**. `exists_main_of_not_resolved` is `lem:comp_prio`'s three questions in turn: a value **missing an equation** (then `Relate`, `exists_relate_of_rSet_nonempty`), a system whose terms are all **reduced** (then the equality constraint it still owes, `exists_constrain_of_not_resolved`), or a term that still reduces (then `exists_progress_of_tMulti_ne_zero`, which dispatches on the **shape** of the minimal such term: `Narrowing` at a non-variable one, the `Context` rules at a variable some constraint asks for — the one branch still taken as a hypothesis — and `Normalize-free-variables` at a variable none does). The dichotomy that makes the dispatch sound is `exists_mem_xSt_min_cases`: minimise the instance's size, *then* ask whether a non-variable term attains the minimum, so that in the variable branch the public context the constraint's derivation gives is not a bare hole. Above it sits **Proposition 4.30** (`exists_resolved_of_phase`), the chapter's one-line upper layer: taking the progression lemma's conclusion as a hypothesis — a phase, lowering the measure — the induction that iterates it is `wellFounded_measLt`, so `R`'s subterm property is the one hypothesis, and standard derivations compose (`XStdStar.trans`). The thesis' `lem:comp_std` is the separate argument that turns a priority-respecting derivation into one standard in the full sense, on the *length* of the derivation rather than on the measure Above it, **`exists_resolved_of_main`** reduces the priority half of Proposition 4.30 to the main rule alone: the phase after the step is a theorem in two readings — the whole measure (`exists_preResolved`, for the phases `Relate` and `Constrain` open) and the first component only (`exists_preResolved_tMulti`, for those `Narrowing` and the `Context` rules open, where the third component may rise because the published rule joins the frame it counts over, finding 67) — and the main step offers its drop in whichever of the two it has. **Two of the three cases of `lem:comp_prio` are now theorems** rather than hypotheses: `exists_phase_of_relate` and `exists_phase_of_constrain` each take a satisfied system saturated for the four priority rules, fire the rule the case calls for, and run the priority phase after it — the first inside `sst(t₀)` and starting with the step that needs nothing (finding 70), the second on the whole class of reduced values, which is what the complement of the first case hands over. Both still take `lem:comp_prio`'s property (a) at *every* rule as a hypothesis: `XPrioResolved` gives it for the rules the procedure published, and the `pub` half is finding 72 — the thesis' `Discard` reads any element of `Φ`, where this encoding's `pub` item is both a published term and a parameter declaration, so removing it would move every level. **And the third case’s own two branches are theorems**: `exists_phase_of_norm_free_vars`, a phase of length zero where only the assignment moves, and `exists_phase_of_narrowing`, whose invariant travels by `XPhaseOk.narrowing` — eight of the nine conditions being §4.3’s `*_narrowing` lemmas, the ninth the arity bound, which holds because the step neither publishes a parameter nor touches a constraint — and whose quadruples travel over the **restricted** frame. So `lem:comp_prio` is now three of its four branches, and what is left is the two `Context` rules · **And the `Context-2` branch of the third case is whole** (`exists_phase_of_context₂`): the step is taken with everything `exists_context_step` proves of it — the invariant's two conditions on the pair, Corollary 4.26's bound at the cut `ar(X₀)` and the `Rfun*` transfer — the phase carries the equations the system already had, and the four priority rules run to saturation, Proposition 4.29 coming back at the pre-resolved end (finding 69). · **And its `Context-1` branch too** (`exists_phase_of_context₁`), on the `Context-2` hypotheses with the published rule *named*: Proposition 4.28 holds of the system the step builds only with that rule left out (`xTotStratBut_context₁`), what Corollary 4.25 says about its recipe comes with it (`xAwayOk_context₁`), and the `Rfun*` transfer is read over the frame that leaves it out (`rStar_eq_empty_context₁_of_move`). Inside, the phase runs with the rule excused and is carried by the measure's first component alone (finding 67), both propositions coming back at the pre-resolved end (`XContext₁Step.totStratSys`, `.totStratEqns`). The one clause that could have cost something is free: the recipe a `Context-1` step offers is the decomposition's context instantiated, and `Decomp.Proper` says that context is no bare hole, so the recipe is an application and `lem:ordering`'s occurs-check has something to stand on · **So `lem:comp_prio` is proved, all four branches** (`xContextPhase_of_data`, `exists_phase_of_cases`), and with it Proposition 4.30's priority half (`exists_resolved_of_cases`). What the statement carries beside the invariant is three conditions on the system the derivation has reached, not on a step: property (a) at every rule of the frame (finding 72), §4.1's renaming convention, and the recipes' keeping clear of the equations' bound variables (`XRcOff`, finding 80). The last two are the thesis' own conventions read at the system reached; the first is the one real gap |
| `Procedure/Relate.lean` | §4.4 | **the thesis' `Relate` lemma** (`comp_relate`), the one rule that lowers the measure's *third* component. The step is guessed **at** a quadruple the equations owed — a rule `M₀ ▷ t₀` of the frame and a derivation `M₂ ⊢ t₂` computing the same value without any small family of the system's equations identifying their recipes — and the assignment it leaves gives the fresh `X₀` **the derivation's own recipe**, `rc' = compSo (oneSubst X₀ M₂) rc`, so that the equation `X₀ ⋈ M₀` the step records is exactly the one the quadruple was missing. Then the quadruple is gone and no other appears, the appended items offering no rule (`rStar_mono_facts`, `rStar_anti_eqns` and `rSet_congr_rc` for the assignment's extension), so the third component's cardinal drops at that value. Two readings of a derivation make the assignment legal: its recipe is a recipe of the system (`xRecipeOpen_of_xDed`) and it instantiates (`XDed.inst_of_syn_of_cons`). And **the progression lemma's first case** (`exists_relate_of_rSet_nonempty`): a system missing an equation admits a `Relate` step at a value **minimal for the subterm order**, so the assignment survives, the measure drops, and below that value nothing is missing any more — which is what the rules that run after it ask for. That the assignment is `rc' X₀ = M₂ρ` is now a **stated** conclusion rather than a step of the proof, because it settles a design question: the fresh variable is not bookkeeping but the rule's content, so `Relate` has to repeat on the same rule once per quadruple owed at its value, and no premise read off the state can see the repeat — the pre-resolution phase in between substitutes the constraint's value away. One-shot `Relate` is therefore dead, and `Qadd`'s count up to binders forced (finding 97) |
| `Procedure/KindsInv.lean` | §4.1 | **the two kinds of variable stay disjoint**, all ten rules and from an initial system (`xKindsOk_of_derivation`): what a rule's constraint asks for is fresh for every variable the system mentions, and a unifier moves a variable out of the values for good, its images avoiding its support. This is what §4.1.1's construction needs of the system it is applied to, so Proposition 4.5(1) and the correctness statement now build their fresh constants instead of taking them as data (`sol_of_resolved_derivation'`, finding 44) |
| `Procedure/Marking.lean` | §4.1 | the thesis' **kinds of variable** — first-order, second-order, parameters — as a marking of `Sigma α`, which discharges once and for all the two conditions this encoding would otherwise repeat at every rule: that the parameters keep themselves, and that the bound variables of an equation are fresh for the frame. There is a fourth kind, for the one variable `ofItem` uses on both sides where the thesis' initial constraint `Xᵏ ▷? xᵏ` uses two, so the conditions read the value side and the recipe side rather than the kinds (finding 43) |
| `Procedure/MarkInv.lean` | §4.3 | **the rules keep a system marked**: each of the ten rules hands the system it produces the marking of the one before it, extended in at most two ways — at the second-order variables it invents (`updSo`: `Imitate`'s, `Relate`'s, the `Context` rules' `Yᵢ` and `Z_j`) and at the first-order variables of the rewrite rule it uses (`updFo`: `Narrowing`'s and the `Context` rules'). All of it needs the thesis' own reading of "variable fraîche": fresh for every variable the system mentions (`xVars`), values included, not merely for the ones it binds, since a variable fresh only for the binders could be a first-order variable of some value and the kinds would meet (finding 42). An **initial system** is marked (`xMarked_ofCSystem`, from well-formedness), so every system a derivation reaches has a marking — existentially, `xVars` being non-monotone (finding 43) |
| `Procedure/Nps.lean` | §4.3.1 | the **non-pre-resolved terms** `nps(Σ)` of a system and the sub-values of a value, read on terms because a variable may sit at different positions in different components; **Lemma 4.14** (a substitution creates none outside its own image) and **Lemma 4.15** (a pre-resolution step leaves only instances of subterms of the old ones, the unifier's bindings included), with the remark that ties the definition to Definition 4.4 — a well-formed system is pre-resolved exactly when `nps(Σ) = ∅` |
| `Procedure/Invariant.lean` | §4.3.1 | **Proposition 4.16**: along any derivation the non-pre-resolved terms and the bindings the records of `σ` carry stay inside `st(𝒩)`, proved for all nine rules from two shapes — a rule that inserts items, and a rule that unifies — with the corollary §4.4 needs, that `Narrowing`'s replacement never reaches a deduction constraint |
| `Procedure/Strat.lean` | §4.3.3 | **Proposition 4.19**: every system reachable from an initial one is well formed. Well-formedness is read at **every position** of the list (`XSysWF.at_pos`); `Relate`, `Discard` and `Constrain` go through a general lemma for rebuilding a system around one item; `Coalesce`, `Imitate` and `Project` through the reading of a pre-resolution step as *recording a recipe* for the constraint it resolves; `Narrowing` and the two `Context` rules read their coverage **after** the unifier, which is where Proposition 4.16 and the rules' own side conditions do the work. On top of it: no rule unpublishes a parameter; a well-formed system's equations bind variables fresh for its frame (Lemma 4.11(3) for any assignment whose images are closed); and **`σ` stays a substitution**, three of whose four conditions are well-formedness itself — whence **Proposition 4.5(1) applies to a reachable system**. With the positional bookkeeping that no rule publishes a parameter in front of a constraint that did not already precede it (`XKeepsSo`), and the recipe a satisfying pair gives a variable being legal at that variable's own position, **the correctness chain closes**: `sol_of_resolved_derivation`, a derivation from an intruder constraint system that reaches a resolved system says that system has a solution · One small consequence of binding each variable once: **a recipe legal at a prefix cannot mention what a later constraint introduces** (`not_mem_varFinset_of_xRecipeOpen`), which is `Project`'s occurs check read off its legality premise rather than carried beside it |
| `Procedure/Deduc.lean` | §4.3.4 | **Lemma 4.21 and Proposition 4.22(1)**: along every rule, and so along every derivation, the equations of a system are equations of the next and what it computes the next computes — the recipes substituted, and for `Discard` replaced by one the equation it records relates to them; the values substituted, and for `Narrowing` **reduced**. The nine rule cases go through a single fact-level lemma, because a public context over carried facts is carried; and the freshness the thesis reads off its three kinds of variable is here well-formedness — the substitution a pre-resolution rule applies avoids the equations' binders. Both lines of the lemma are proved: the second restricts `Φ` to the rules whose value `𝒩` covers or that are closed and normal (`Φ^𝒩`), and there the values are **not** reduced — `Narrowing` reaches neither those rules nor the constraints, by its own side condition and by Proposition 4.16 · And **a record that fixes a system's variables fixes the system** (`XItem.substSo_eq_self_of_fix`, `xSubstSo_eq_self_of_fix`): substituting the recipes touches exactly an item's recipe variables, which `xVars` holds, so the endgame's comparison with `Σρ` is a comparison with `Σ` itself wherever the record is the identity |
| `Procedure/Standard.lean` | §4.3.5 | the **strict** subterms of a value (`sst`), and with them **Lemma 4.15(ii)**: when one term of the system is not pre-resolved and one constraint asks for it, a pre-resolution step leaves only *strict* subterms of it — `Coalesce` cannot apply, `Imitate` leaves the arguments, `Project` the images of a unifier whose support lies in the variables of two terms, neither of which is a variable. Runs of pre-resolution rules (`XPreStar`, `XPrePlus`) and **Corollary 4.25**: the run that follows a `Relate` step leaves only strict subterms of the value it published, the first step by (ii) and the rest by (i) · And the **occurs-check read on sizes**: a term is not a node of a proper subterm of itself (`not_mem_subterms_of_isProperSubterm`), a variable of a term is a node of it (`subOrSelf_var_of_mem_varFinset`), and from one proper-subterm condition at each variable come both of Lemma 4.18's comparisons (`not_mem_subterms_and_subset_of_isProperSubterm`) |
| `Procedure/PreTerm.lean` | §4.1.3 | **the priority rules terminate**, which the thesis says in three lines and which the completeness proof's priority phase rests on. The measure is the pair (the **unresolved first-order variables** `xUnsolvedFo`, the **total size of the constraints' right-hand sides** `xDedSize`), read lexicographically: `Coalesce` turns a constraint into a record and `Imitate` turns one into its arguments', paying the head symbol at every index, so both drop the second component while creating no first-order variable; and `Project` drops the **first** when its unifier moves something — the variables it moves leave the unresolved set for good, the records resolving them and the unifier's images avoiding them — and the second when it moves nothing, its record being a constraint the less. A second-order substitution does not touch a constraint, which is why the drops are read off the items the rules replace (`xDedSize_substSo`, `xValVars_substSo`). From the measure: `exists_preSaturated`, a run of the pre-resolution rules reaching a system no rule applies to |
| `Procedure/SoUnif.lean` | §4.3.2 | **Lemma 4.18**, the tool §4.4 uses at every rule: from a solution of a system of second-order equations where a variable `X₀` has been replaced by a recipe `M`, a solution of the system where `X₀` has been replaced by a *more general* recipe `N`. The thesis' "par induction sur `≺'`, il existe un unique `λ'`" is read as an **unfolding** — a system of equations is a substitution read at the variables it constrains, unfolded far enough (`SoSys.pow`) and composed with the old solution — which stabilises as soon as the dependency between the variables is acyclic; acyclicity gives the rank by counting predecessors, and is itself the thesis' two-shape argument: a dependency step either grows an image strictly or hides `Mλ` inside it, and hypothesis (2) forbids the second from closing a cycle. All the conclusions but (a), which is about domains: the new solution agrees with the old away from the system's variables, leaves `Mλ` and `Nλ` alone, changes an image only where `Mλ` sits inside it, only along the single equation `Mλ ⋈ Nλ`, and never asks for more parameters. With **Lemma 4.17(5)** in the direction that turns `N ⪯ M` into the lemma's hypothesis (2) for every well-formed solution |
| `Procedure/Covering.lean` | §4.3.3 | **Proposition 4.19 in the thesis' own terms**: every reachable system is stratified for the *pre-order* — every environment rule's recipe is not a second-order variable, and every first-order variable of its value is covered by a constraint `X ▷? t'` with **`X ⪯ M`** — and not merely for the list order, which is what `Procedure/Strat.lean` proves and what §4.1's applications need (finding 33). Three tools carry the nine rules: the levels are read off two selectors, so any rule that rebuilds the list item by item leaves them alone; a block that publishes nothing moves no level; and the variables a rule introduces are fresh, so they are not the ones the old rules' coverings use. `Coalesce`, `Imitate` and `Project` **reroute** the covering — to the constraint that stays, to the fresh ones at the same position, and through the environment rule the step uses — and `Project`'s four cases are closed by its own legality condition, which is `maxpar(M) ≤ ar(X)` and `maxar(M) ≤ ar(X)` together. For an initial system the two readings are the same statement, which is where the bridge `dedLevel_lt_parLevel_of_mem` sits. Two lemmas read the *converse* direction, which is what a rule that has to **produce** a legal recipe needs: a constraint the prefix does not introduce has its arity beyond what the prefix publishes (`nPars_le_dedLevel_of_not_mem`), and so the constraints that cover a rule's value stand before a position the rule's `maxpar` fits in (`subset_xCovered_of_xRuleOk`) — `Project`'s and `Fail`'s `var(t) ⊆ var(𝒞₁)` is this invariant read forwards; and so is every rule the designated constraint's derivation stands over, its recipe sitting inside the constraint's (`xRecipeOpen_of_pub_ctx`) · And the two **per-rule** conditions the inversion of a constraint's derivation really uses — each rule's recipe legal where it stands (`XRulesLegal`) and Proposition 4.19 at the variables the system already *covers* (`XRuleOkOn`) — which is what a `Context` block satisfies before the unifier has closed it (`xRulesLegal_context₁`/`₂`, `xRuleOkOn_context₁`/`₂`), its new rule's value being the rewrite rule's own right-hand side (finding 60) · And one small consequence of reading Proposition 4.19 **backwards** at a pre-resolved system: a constraint asks for an environment rule's value exactly when that value is a variable (`exists_ded_iff_varRhs`), so the premise one would put on a one-shot `Relate` is nothing but the `t ∉ 𝒳` the thesis struck out of Table 4.2 (finding 97) · And the invariant's own consequence that §4.5's endgame spends: **a rule's value mentions only variables the constraints cover** (`valVars_subset_xCovered_of_xStrat`), the thesis' "par stratification de `Σ`, on a `var(t) ⊆ var¹(𝒞)`" · And the arity side of the same: a block insertion moves no arity but its own constraints' (`dedLevel_insert_substFo_of_ne`, which needs no membership hypothesis at all), hence neither `Context` rule moves one that the old system's variables carry (`dedLevel_context₂`, `dedLevel_context₁`) — the seventh component's input at the endgame · And the **end of an arity zone** always exists (`exists_par_split`, `exists_zone_end`): any split of a well-formed system pushes right, without crossing a parameter, until every constraint beyond it has a strictly greater arity. That is the position finding 111 asks a `Context` block to be inserted at, so that `Coalesce` prefers the system's own constraint to the block's; what is left is to move a given step there, which needs a solution to survive a par-free block's being moved · And the arity half of the move itself (`parLevel_move_block`, `dedLevel_move_block`): exchanging two `pub`-free stretches leaves every level where it was, so `XLevelsOk` carries `maxpar` and `maxar` across too (`xLevelsOk_move_block`) — which is the interface §4.3's invariants already read, they being positional only through the arities |
| `Procedure/Vnps.lean` | §4.3.5 | the **variables a pre-resolution step can still touch**, `vnps(Σ)`: the constraints whose value is not pre-resolved, or is a variable of one. The stratification pre-order generalised to finite sets of recipes — read, as the thesis reads it, on the set's variables and greatest parameter level, and in the shape the statements use: the images of a finite set of variables under a substitution, of which a single recipe `M` is the case `var(M)`, so no symbol has to be invented to bundle a set into a term. Then `lem:subst_vnps` (substituting the values adds only the constraints asking for a variable the unifier touches) and **Lemma 4.24**: a pre-resolution step can only lower `vnps` in the pre-order. `Coalesce` and `Imitate` are inclusions; `Project` is the case with content, where a variable the unifier touches is one of the two terms it unified — of the resolved value, and the old `vnps` already had that constraint, or of the environment rule's value, and Proposition 4.19 on that rule gives a constraint below its recipe, which is the image of the variable the step resolved. The record substitution's own conditions come with it — read where they have to be, the images' levels in the new system and the arities in the old, which is what `Imitate`'s fresh variables force — and with them the lemma **composes along a whole run**: the variables a run of pre-resolution rules leaves stay below the recipe it started under, instantiated by what the run records. Reading that right-hand side as a single recipe is what spares the development the set-level stability of `⪯` under substitution. With the system a `Context` step builds — still pre-resolved before the unifier, since its fresh constraints ask for the decomposition's variable holes — that gives **Corollary 4.26's second conclusion**, `vnps(Σ') ⪯ M₀σ'`: the two conventions of §4.1 it rests on, the rule's variables being fresh and the unifier creating no variables, are now premises of the `Context` rules. Standard derivations are read here as **phases** — a main rule on a pre-resolved system, then pre-resolution to the end and `Discard` — which is all §4.3.5 and §4.4 ask of Table 4.3's priority order, over a base case that is the **opening** run of the priority rules (`XStdStar.start`), since the order puts them above the main rules (finding 84); and **totally stratified** recipes come with the remark that makes them useful, that `⪯` is the comparison of parameter levels on them, and with the stability of the condition under a step's record · And **what a phase with one rule excused carries about that rule** (`XAwayOk`, `xAwayOk_of_record`): Corollary 4.25's second conclusion read at the excused recipe, together with the one thing `lem:ordering`'s occurs-check needs — that a recipe which is a bare variable is a parameter, and so no constraint's. Both travel by the step's record, the first by Lemma 4.24's own induction and the second because a record fixes the parameters and the levels keep them. What does *not* travel, and so had to be dropped from the input of the restricted derivation, is any arity bound read off that recipe: a record can only **raise** its `maxpar`, which is the first line of Lemma 4.24's proof (finding 77) · The phase reading is also the answer to whether `Discard` belongs with the pre-resolution rules: it does not, because there are **three** groupings and not two — what a rule does to the answer (Table 4.1 against Table 4.2, where `Discard` deletes an environment rule and so is main), when it may fire (`Discard` is the lowest **priority** rule, which is `XPrioStep`), and the shape of a phase (pre-resolution to saturation and *then* `Discard`, which is `XStdStar.phase`'s tail and is lost the moment the two stars are merged). What the question did yield is that the invariants were stated once per run relation instead of once per step kind, so each `_of_preStar` is now one line off its `_of_prioStar` (finding 96) |
| `Procedure/Standard.lean`, `Procedure/Vnps.lean` (continued) | §4.3.5 | **Corollary 4.27**'s two conclusions, for `Narrowing`: the redex is an application, so no replacement reaches the constraints of a pre-resolved system, and everything the step leaves unresolved comes from its unifier — which puts there something *strictly* smaller than the two terms it unified, hence a subterm of one of the arguments the step records; and every variable a further pre-resolution step could touch lies below the recipe of any rule whose value held the redex, because a variable the unifier touched is a variable of the redex — hence of that value, where Proposition 4.19 covers it — or of the rewrite rule's left-hand side, which the system does not mention · And what a `Discard` **phase** does, which §4.5's endgame spends twice: it removes only environment rules and adds none (`mem_of_discardStar_of_ne_know`, `mem_know_of_discardStar`), so `𝒞`, `𝒩`, `σ` and the equations of `Ψ` cross it unchanged — the thesis' "les règles appliquées entre `Σ₂` et `Σ'` ne font que retirer des règles d'environnement" |
| `Procedure/TotStrat.lean` | §4.3.5 | **Proposition 4.28**: along a standard derivation every environment rule is *totally stratified* — it needs a parameter published later than the constraint of any of its variables — unless it is the one a `Context-1` step has just created and the system is not pre-resolved yet. On such recipes the stratification pre-order is the comparison of parameter levels, which is what §4.4's measure rests on. The condition survives a step's record, since the images are legal at each variable's own arity, so the five main rules that substitute no recipe and the pre-resolution rules are bookkeeping. `Context-1` is the case with content: the recipe it adds is the decomposition's context instantiated, so it is enough to bound each hole's image — the recipes of the rules the step reused, closed public terms at the variables the recipe drops, and at the fresh constraints whatever the phase built for them, which is bounded because in a pre-resolved stratified system a recipe deducing a value one rule's value already carries has every variable's arity below the two recipes' parameters. That the rule the step derives takes no part in that deduction is the thesis' occurs-check again, and the one thing the thesis leaves out is that a step reusing no rule offers a recipe with no parameter at all — which is not a missing premise but · And the §4.3 invariants' side of finding 111's move: total stratification is `maxar < maxpar`, so it transports along anything that keeps the levels (`xTotStrat_congr_of_levels`), and with it Proposition 4.28's excused form and Corollary 4.25's reading of the excused recipe (`xTotStratBut_congr_of_levels`, `xAwayOk_congr_of_levels`) — the readings `xNps` and `xVnps` being sets, which a reordering does not see |
false statement, since such steps are needed for completeness, so *totally stratified* is read here
one variable at a time, a closed recipe included (findings 38 and 41). **Proposition 4.29** is here too, rule by rule: a totally stratified *equation*, the condition with one equation excused carried through a phase — which needs the records to leave the equation's own bound variables alone, and so a step to carry its equations forward as well as backward (finding 40) — and then the rules: `Narrowing` and `Constrain` record none, `Discard`'s is immediate from the thesis' `N ⪯ M` (finding 39), `Relate`'s rests on its constraint deducing the matched rule's value, and the two `Context` rules' on the same per-hole bound as their rule, read at the free variables of the equation. Both propositions then land on a **standard derivation** (`xTotStrat_of_stdStar`), phase by phase, an initial system having no environment rule but its own parameters and no equation at all. The condition also reads legality in the direction a rule that must *produce* a recipe needs it: a totally stratified recipe whose `maxpar` is at most what a prefix publishes lives on that prefix's variables (`subset_vars_of_totStrat`), the parameters going through the closed bridge and the constraint variables through `maxar(M) < maxpar(M)` — the thesis' one line in `lem:comp_fail` · And the same read at a rule the derivation merely **uses** rather than ends with (`xRecipeOpen_of_used`), which `xRecipeOpen_of_pub_ctx` then reads at every rule the constraint's derivation, taken as a public context, stands over — what the two `Context` rules ask of the rules they reuse · And **the arity arithmetic of the recipe a `Context` step offers**: both of `cor:appl_context`'s inequalities `maxpar(M') ≤ ar(X₀)` and `maxar(M') ≤ ar(X₀)` (`maxpar_ctx_subst_le`, `maxar_ctx_subst_le`), read hole by hole — a matched rule's recipe is legal where the constraint stands, and a fresh second-order variable has exactly the constraint's arity, the block that introduces it publishing nothing and standing at its position. Together with Corollary 4.26 they put the cut the `Context-2` phase runs at on the designated constraint's own arity (`dedLevel_xVnps_le_context₂`) · And **the excused condition carried across each priority rule at that rule's own record** (`xTotStratBut_coalesce`, `xTotStratBut_imitate`, `xTotStratBut_project`): the general per-step lemma leaves the record existential, which is no use to a phase that must read `Rfun*` over a frame moving by a *known* substitution, so the three are restated at the record the rule actually applies — the last ingredient the dispatch needs before it can run with a rule excused (findings 76 and 77) |
| `Procedure/Examples.lean` | §4.1, §4.3 | the rules run on examples: **the position of a constraint decides satisfiability** — two systems with the same items in a different order, exactly one of them satisfiable — and a **three-step derivation** (`Imitate`, `Coalesce`, `Project`) to a resolved system whose records of `σ` are the attacker's recipe, with its solution carried back up by the soundness theorems; and **`Fail`** firing on an unsatisfiable system |

Extended constraint systems keep chapter 3's shape: a system is the chronological list of its
items, the arity of a second-order variable is the number of published parameters before it, and
chapter 3's systems embed with their regularity condition becoming chapter 4's stratification
invariant (`xSysWF_ofCSystem`) and their semantics becoming chapter 4's (`sol_iff_xSol`). Two readings of Definition 4.3 were corrected along the way — its
deducibility is over the environment rules alone, and nothing is required of `Φ` — and the weak
solutions of Definition 4.9 earn their place three times over. Two findings of §4.2 so far: of the
four rules the chapter groups as not *locally* sound, only `Context-1` is non-local for the
*assignment* (it alone adds a rule to `Φ`); and the thesis' "quitte à renommer les variables de
`β`" does real work in Lemmas 4.2 and 4.3, where this encoding, having one kind of variable where
the thesis has three, must state the freshness conditions. A third finding, about §4.3's arities:
satisfiability is *not* a property of the set of items, so the thesis' remark that the largest
arity `k₀` "subsume intuitivement toutes les autres" names the weakest of a strictly ordered family
of demands, and the freedom the derived rules leave in `k` is load-bearing for completeness. Two
findings of §4.3: three side conditions of Table 4.2 that soundness never needed — `Narrowing`'s
`t₀ ∉ st(𝒩)` and `l ∉ 𝒳`, and the convention that the unifier creates no variables — are exactly
what Proposition 4.16 rests on, and are false to omit; and the `Context` rules need no freshness
assumption at all, because Definition 4.5 already asks each `yᵢ` to be a variable of one of the
matched `lᵢ`, which are what the step normalises. A fourth, from closing the correctness chain: the
recipes of the canonical solution are *not* all constants and parameters — on a variable `σ` has
resolved, the canonical recipe is the recipe recorded for it — so what carries the solution back to
the initial system is that a satisfying pair's recipe is legal at its own position, together with
the positional fact that no rule publishes a parameter in front of a constraint that did not already
precede it. A fifth, from §4.3.2: Lemma 4.18's "par induction sur `≺'`, il existe un unique `λ'`"
needs no recursion and no uniqueness — the new solution is the system of equations, read as a
substitution, **unfolded** far enough and composed with the old one, which stabilises exactly when
the dependency between the variables is acyclic; and that acyclicity, which the thesis proves by
picking a minimal sub-chain, comes out of two inductions along the dependency chain, one under
"`Mλ` is inside the image" and one under its negation. A sixth, from §4.3.3: the sharp invariant is a
*global* condition where the positional one is inductive, so it needs a second pass over the nine
rules — and two of them, `Project` and `Context-1`, cannot be read as "rebuild, then substitute the
values", because the constraints that cover the new rule's value are only identified with the old
ones **by the unifier**, so the step has to be checked with `μ` already applied. A seventh, from
§4.3.5: the *other* half of §4.1's convention that "la substitution ne crée jamais de variables" —
that the variables of the unifier's **images** stay inside the two terms it unified — is what
Lemma 4.24 rests on, and only the support half was encoded; `Project` and `Fail` now carry both. In
exchange, the thesis' `σ'` simplifies: a recipe sees only the second-order part of a step's record,
because the unifier's support avoids everything the system introduces. An eighth, from the marking:
the initial constraint `Xᵏ ▷? xᵏ` is written here with **one** variable, and a three-way partition of
the unknowns cannot fit that — `xᵏ` would have to be first-order, as a variable of its own
constraint's value, and second-order, as the variable the constraint asks for — so the marking has a
fourth kind for those shared names and its conditions read the value side and the recipe side. Until
that was noticed, "the system reached is marked" was a hypothesis no initial system could meet. A
ninth, from the same corner: §4.1.1's construction asks a system for exactly that disjointness
(`XKindsOk`, with the same escape clause for a constraint written `X ▷? x` with `X = x`), and nothing
proved it along a derivation — so the correctness statement had to take the fresh constants as given.
The invariant holds, rule by rule, on the strength of the two premises §4.3.5 already needed: the
variables a rule invents are fresh for `var(Σ)`, and a unifier's images avoid its support, which is
what makes a variable it moves leave the values for good.
