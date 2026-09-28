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
| `Preliminaires/Interreduction.lean` | §2.6 | **the corrected Proposition 2.6** |
| `Preliminaires/Equational.lean` | Table 2.1, l.243 | equational logic and its equivalence with `=_E` |
| `Preliminaires/Replacement.lean` | §2.5 | replacement modulo `E`, free symbols, (1) ⇒ (2) |
| `Preliminaires/FreeSymbols.lean` | §2.5 | **(2) ⇒ (1)**, the other gap found in the review |
| `Preliminaires/JointFree.lean` | §2.5 | families of free symbols, and replacement of free constants |
| `Preliminaires/SubtermConvergent.lean` | §2.7 | subterm property, **Proposition 2.8**, most of **Proposition 2.9** |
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
(Definition 3.12) is the chronological list of its items — `pub w t` for `w ⊩ t`, `ded x` for
`X ⊩ x`, `eq`/`neq` for the two kinds of test. That list *is* the thesis' regularity conditions:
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
`not_sEquiv_sendSystem` is the witness, machine-checked: for the system `[X ⊩ z,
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
`{Xᵢ ⊩ xᵢ}; {u =ᴱ? v}` is satisfiable. The forward direction reads the recipes off the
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
and interleaved with a constraint `Z ⊩ z`, `z =ᴱ? c` per input and per output. Inserting such a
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

Begun: §4.1 and §4.2 are done. `PLAN-CH4.md` holds the plan — what the chapter proves, what it would cost (35k–50k Lean
lines, more than chapters 2 and 3 together), the seven stages, the encoding decision, and what the
work so far has settled and found. One prerequisite of §2.2 that chapters 2 and 3 never needed is
in `Preliminaires/Unification.lean`: substitution composition, support and restriction, the two ways
a unification fails (clash and occurs check), **the existence of an idempotent most general
unifier** — by the classical algorithm, run as a lexicographic induction on the number of variables
and the size of the problem rather than as a function — and **Lemma 4.7**, that idempotence survives
composition. A unifier can always be taken with finite support, by restriction, which is all the
records of `σ` need. The `Procedure` library (nine files, ~4,800 lines) carries §4.1.1, the
rules of §4.1.2, and the first group of §4.2's soundness proof:

| File | Thesis | Contents |
|---|---|---|
| `Preliminaires/ARS.lean` | §2.3 (abstract part) | termination, (local) confluence, normal forms, **Newman's lemma**, Church–Rosser, uniqueness of normal forms |
| `Preliminaires/Terms.lean` | §2.1–2.2 | signatures, terms, substitution and its composition, proper subterms, renaming |
| `Preliminaires/Rewriting.lean` | §2.3, §2.6 | the rewrite relation `Step`, stability under substitution, congruence and inversion lemmas, `Interreduced`, `Canonical`, the thesis' `R'`, encompassment, `VariantFree` |
| `Preliminaires/Size.lean` | — | term size, variable sets, and the measure that makes strict encompassment well founded |
| `Preliminaires/Interreduction.lean` | §2.6 | **the corrected Proposition 2.6** |
| `Preliminaires/Equational.lean` | Table 2.1, l.243 | equational logic and its equivalence with `=_E` |
| `Preliminaires/Replacement.lean` | §2.5 | replacement modulo `E`, free symbols, (1) ⇒ (2) |
| `Preliminaires/FreeSymbols.lean` | §2.5 | **(2) ⇒ (1)**, the other gap found in the review |
| `Preliminaires/JointFree.lean` | §2.5 | families of free symbols, and replacement of free constants |
| `Preliminaires/SubtermConvergent.lean` | §2.7 | subterm property, **Proposition 2.8**, most of **Proposition 2.9** |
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
(Definition 3.12) is the chronological list of its items — `pub w t` for `w ⊩ t`, `ded x` for
`X ⊩ x`, `eq`/`neq` for the two kinds of test. That list *is* the thesis' regularity conditions:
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
`not_sEquiv_sendSystem` is the witness, machine-checked: for the system `[X ⊩ z,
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
`{Xᵢ ⊩ xᵢ}; {u =ᴱ? v}` is satisfiable. The forward direction reads the recipes off the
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
and interleaved with a constraint `Z ⊩ z`, `z =ᴱ? c` per input and per output. Inserting such a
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

Begun: §4.1 and §4.2 are done. `PLAN-CH4.md` holds the plan — what the chapter proves, what it would cost (35k–50k Lean
lines, more than chapters 2 and 3 together), the seven stages, the encoding decision, and what the
work so far has settled and found. The `Procedure` library (twelve files, ~7,600 lines) carries
§4.1.1, **all ten rules** of §4.1.2, and §4.2 in full:

| File | Thesis | Contents |
|---|---|---|
| `Preliminaires/CommonContext.lean` | §4.1.2 | the **greatest common context** of two terms, as a term whose holes *are* the pairs of subterms they stand for — which is what makes Lemma 4.6's grouping of identical subterms happen by itself — with substitution, size and enumeration read at the holes |
| `Procedure/Values.lean` | §3.1.4 | `=ᴱ` as an equivalence and `≠ᴱ` as a congruence for it, which chapter 3 never needed |
| `Procedure/Rewriting.lean` | §4.1.1–§4.1.2 | a rewrite step survives the replacement of constants no rule mentions, whence normality under a fresh substitution; and a replacement `{t₀ ↦ r}` changes a term only up to `=_E` |
| `Procedure/Extended.lean` | §4.1.1–§4.1.2 | **Definition 4.1** (extended systems as chronological lists, no arities), **Definition 4.2** (`⊩_{Φ,𝒞}`, `≐_Ψ`), **Definitions 4.3 and 4.9** (solutions and weak solutions), substitution through a system, the stratification invariant, the four rules of Table 4.1 and the soundness of three of them |
| `Procedure/Resolved.lean` | §4.1.1 | **Definition 4.4**, **Lemma 4.8** (pre-resolved = saturated), and **Proposition 4.5(1)**: a resolved system is satisfiable |
| `Procedure/Fresh.lean` | §4.1.1 | the fresh free public constants the construction chooses exist, so Proposition 4.5(1) assumes nothing beyond §4.1's conventions |
| `Procedure/Main.lean` | §4.1.2 | the `=ᴱ`-invariance of the weak semantics (in the items and in the assignment), **the six main rules of Table 4.2** (Narrowing, Constrain, Context-1, Context-2, Relate, Discard) with their soundness, and the records `σ` keeps for a unifier |
| `Procedure/Equations.lean` | §4.1.1 | the frame `[Φλ]` and the interpretation `M[Φλ]`, **Lemmas 4.2 and 4.3** on the equations, and deducibility from a frame **is** evaluation |
| `Procedure/Correct.lean` | §4.2 | the derivation relation, **Definition 4.10** and the invariant, and **Proposition 4.12 (Correction)**, for all nine rules that produce a system: along any derivation from an initial system the invariant holds and **the procedure never invents solutions** |
| `Procedure/Initial.lean` | §4.1.1, §4.2 | **the bridge to chapter 3**: for an initial system, chapter 3's solutions are exactly chapter 4's, whence **Lemma 4.11(2)** |
| `Procedure/Decomp.lean` | §4.1.2 | **Definition 4.5** (the decompositions of a rewrite rule), as a public context whose *holes are the terms they stand for* — so the thesis' three groups of parameters are readings of the context, not data, and their distinctness is a matter of definition; the two computations the `Context` rules rest on — the rule `Context-1` derives is redundant, and the equation both record is correct under the assignment extended at the fresh bound variables; and **Lemma 4.6**, that every public context matching a rule's left-hand side *is* a decomposition of it |
| `Procedure/Marking.lean` | §4.1 | the thesis' **three kinds of variable** — first-order, second-order, parameters — as a marking of `Sigma α`, which discharges once and for all the two conditions this encoding would otherwise repeat at every rule: that the parameters keep themselves, and that the bound variables of an equation are fresh for the frame |
| `Procedure/Nps.lean` | §4.3.1 | the **non-pre-resolved terms** `nps(Σ)` of a system and the sub-values of a value, read on terms because a variable may sit at different positions in different components; **Lemma 4.14** (a substitution creates none outside its own image) and **Lemma 4.15** (a pre-resolution step leaves only instances of subterms of the old ones, the unifier's bindings included), with the remark that ties the definition to Definition 4.4 — a well-formed system is pre-resolved exactly when `nps(Σ) = ∅` |
| `Procedure/Invariant.lean` | §4.3.1 | **Proposition 4.16**: along any derivation the non-pre-resolved terms and the bindings the records of `σ` carry stay inside `st(𝒩)`, proved for all nine rules from two shapes — a rule that inserts items, and a rule that unifies — with the corollary §4.4 needs, that `Narrowing`'s replacement never reaches a deduction constraint |
| `Procedure/Strat.lean` | §4.3.3 | **Proposition 4.19**: every system reachable from an initial one is well formed. Well-formedness is read at **every position** of the list (`XSysWF.at_pos`); `Relate`, `Discard` and `Constrain` go through a general lemma for rebuilding a system around one item; `Coalesce`, `Imitate` and `Project` through the reading of a pre-resolution step as *recording a recipe* for the constraint it resolves; `Narrowing` and the two `Context` rules read their coverage **after** the unifier, which is where Proposition 4.16 and the rules' own side conditions do the work. On top of it: no rule unpublishes a parameter; a well-formed system's equations bind variables fresh for its frame (Lemma 4.11(3) for any assignment whose images are closed); and **`σ` stays a substitution**, three of whose four conditions are well-formedness itself — whence **Proposition 4.5(1) applies to a reachable system**: a derivation that reaches a resolved system reaches a satisfiable one |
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
matched `lᵢ`, which are what the step normalises.
