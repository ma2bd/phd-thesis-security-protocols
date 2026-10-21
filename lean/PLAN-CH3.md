# Chapter 3 (Spécification de protocoles cryptographiques): the development's record

*Internal working notes, moved out of `README.md` on 19 October 2026 when that file became the
project's short front page. This is the per-file inventory, the status, the design choices and the
findings for `Specification/`, including §3.5's decidability results and §3.6's 3-SAT reduction;
the reader-facing account is the Verso manual in `doc/`.*

# Chapter 3: the process calculus

## Layout

| File | Thesis | Contents |
|---|---|---|
| `Specification/Processes.lean` | §3.1.1, §3.1.4 | the signature partition (`Kinds`), names as free constants, values, the process syntax, reindexing, substitution, closedness, public processes. §4.1's fixed constant reads here as `cstTerm S α τ`, closed over any variables; that it is **public** is a `Kinds` matter and stays a hypothesis (`pubTerm_cstTerm`), the signature of `prop:3sat` having no public constant |
| `Specification/Semantics.lean` | §3.1.2, §3.1.4 | configurations, composition, the transition relation of `tab:sem` and `tab:ex_session`, divergence (`tab:ex_primitives1`), `ℰ ⊆ ℰ'`, and the transitions that survive composition |
| `Specification/Projection.lean` | §3.1.4 | inverting a projection, and **lifting a transition of one component** to the whole configuration |
| `Specification/Equivalences.lean` | §3.1.3–§3.1.5 | barbs, `≈may`, barbed and strong barbed (pre-)congruences, **`lem:precongb`**, `≈sel`, and **`th:equiv_incl`** |
| `Specification/Renaming.lean` | §3.1.1, §3.1.4 | renamings of names, the stability of `=_E` under them, **`prop:renom_diff`** and **`lem:renom_sem2`** |
| `Specification/Contexts.lean` | §3.2 | process contexts, `scope`, free variables, **`lem:vars_fill`** |
| `Specification/Safety.lean` | §3.2 | replacing the signal `bad` by `diff[c₀,c₁]`, and **`lem:codage_surete`** |
| `Specification/SecurityProperties.lean` | §3.2 | simple secrecy, off-line hiding, strong secrecy (`def:simple_secrecy`, 3.9, 3.10) |
| `Specification/Examples.lean` | §3.1.5 | the equivalences have content: `≈diff` is reflexive, `0 \| 0 ≉bf 0`, `!0 ≉bf 0`, and `≈diff ⊊ ≈bf` |
| `Specification/Handshake.lean` | §3.1.1, §3.2, `ex:handshake_guessing` | a concrete signature and theory, a model of it, and **the dictionary attack on the Handshake keys** |
| `Specification/HandshakeSymb.lean` | §3.4.1, `ex:handshake_sys` to `ex:handshake_passive` | the constraint system of the main session, the two systems the dictionary attack separates, and S-equivalence as static equivalence |
| `Specification/Open.lean` | §3.3.1 | deducibility from the attacker's knowledge, extended configurations, the open semantics of `tab:ex_primitives2` and `tab:sem2`, and instantiation of a simple process by a history |
| `Specification/OpenSound.lean` | §3.3.2 | **`lem:corr_loc`** (local soundness) and **`th:cc_sem_ouv`, (ii) ⇒ (i)** |
| `Specification/Publication.lean` | §3.3.2 | the relation `≼pub_n`: replacing the attacker's names by free public constants, and the transfer of `→` and `↑` along it |
| `Specification/OpenComplete.lean` | §3.3.2 | **`lem:compl_loc`** (local completeness) and **`th:cc_sem_ouv`** |
| `Specification/OpenShape.lean` | §3.3.2 | the diagonal configurations that cannot diverge, and the phase change a divergence of `P*` has to cross |
| `Specification/OpenDict.lean` | §3.2, §3.3.2 | **`lem:att_dict`** and **`prop:equiv_att_dict`** in full |
| `Specification/Constraints.lean` | §3.4.1 | intruder constraint systems, solutions, equivalence and S-equivalence, and **`prop:rel_sat_equiv`** |
| `Specification/Symbolic.lean` | §3.4.2 | symbolic configurations, `tab:sem_symb` and `tab:div_symb`, and the instantiation relation `≼` |
| `Specification/SymbComplete.lean` | §3.4.3 | recipes as deducibility, incoherence as divergence, and **`lem:compl_loc_symb`** |
| `Specification/SymbSound.lean` | §3.4.3 | **`lem:corr_loc_symb`** and **`th:cc_sem_symb`** |
| `Specification/SymbRename.lean` | §3.5.1 | **`lem:renom_sem_symb`** for variables: renaming preserves solutions, S-equivalence, divergence and every transition |
| `Specification/SymbNames.lean` | §3.5.1 | **`lem:renom_sem_symb`** for names, and the immateriality of the name (new) chooses |
| `Specification/SymbSearch.lean` | §3.5.1 | the canonical successors, the finite branching modulo `≅nam`, and the reduction of divergence to finitely many S-equivalence problems |
| `Specification/Positive.lean` | §3.5.1 | positive configurations and the choice of disequalities the corrected proof of (*) makes |
| `Specification/Replay.lean` | §3.5.1 | the transitions without (test-2), the refreshing of a run, **the statement (*)** of `th:dec_sem_symb`(2), and the immateriality of the variables a rule chooses |
| `Specification/Access.lean` | §3.5.1 | the characterisation inside **`th:dec_access`**, corrected, and the shape invariant its proof reads off the rules |
| `Specification/Bounds.lean` | §3.5 | what a symbolic run costs: the measure it decreases, and the dag a configuration is |
| `Specification/SatReduce.lean` | §3.5.2 | **`prop:sat_reduc_access`**: satisfiability into reachability |
| `Specification/Reductions.lean` | §3.5.2 | **`prop:reduc_unif`**: `E`-unification into satisfiability |
| `Specification/ThreeSat.lean` | §3.5.2 | **`prop:3sat`**: 3-SAT into satisfiability, over the empty theory |

## Status

All of §3.1 and the provable content of §3.2 are formalised, with no `sorry` and only Lean's
standard axioms.

**`th:equiv_incl`** (`equiv_incl`): `≈sel ⊆ ≈bf ⊆ ≈b ⊆ ≈may`. The last two inclusions follow
from `lem:precongb` and maximality; the first is `isStrongBarbedPrecong_diffEquiv`, which shows
diff-equivalence is a strong barbed pre-congruence.

**`lem:precongb`** on barbed pre-congruences, in both the weak and the strong form: the empty
relation and equality are pre-congruences, unions of them are, `(∼₁∼₂) ∪ (∼₂∼₁)` is, and so
are the reflexive and transitive closures. Hence `≈b` and `≈bf` are equivalence relations
(`barbedCong_refl`, `BarbedCong.symm`, `BarbedCong.trans`, and their strong counterparts).

**`th:cc_sem_ouv`** (`divergesStar_iff_openDivergesStar`): for a double configuration `𝒦`, some
public configuration makes it diverge exactly when the extended configuration `ℐ(𝒦) = 𝒦; ∅`
reaches a divergent one. Both directions, from **`lem:corr_loc`** (local soundness) and **`lem:compl_loc`**
(local completeness). This is what removes the quantifier over the attacker. See "The open
semantics" below.

**`def:config`** (`Transition.wellFormed`): the semantics keeps a configuration well formed.
Both halves: the processes stay closed, the rules (comm) and (new) substituting a *closed* value
(`Transition.allClosed`), and their names stay restricted, (new) adding its name to `ℰ`
(`Transition.allNamesIn`).

**`ex:handshake_guessing`** (`not_hiddenOffline`, `Specification/Handshake.lean`): the shared key of the
Handshake protocol is not hidden from an off-line dictionary attack — the property of
`def:att_dict` fails for `≈diff`. See "The dictionary attack" below.

**`lem:renom_sem2`** (`transition_rename_iff`, `diverges_rename_iff`): renaming names changes
neither `→` nor `↑`. **`prop:renom_diff`** (`DiffEquiv.rename`): diff-equivalence is stable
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
  `Unit → Bool`, so `tab:sem` and `tab:ex_session` are *one* relation (`Transition`), the conditions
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
  on pre-configurations; `PreConfig.WellFormed` is `def:config` (closed processes, names
  restricted). Composition asks nothing of the two name sets: every composition used in
  §3.1 is with a *public* configuration, which restricts no name.

## Two points the thesis leaves out

* **Lifting a transition needs the simple-name convention.** In the proof of `th:equiv_incl`,
  "par inspection des règles" produces, from a transition of `fst(𝒦)`, a transition of `𝒦`.
  Besides the absence of divergence, this needs the components to restrict the *same* names
  (`Transition.of_map`): otherwise the rule (new) cannot be lifted, since a name fresh for
  one component need not be fresh for another. The thesis reduces to that case first, by
  `prop:renom_diff`, and the convention that follows it.

* **"Comme 𝒦 est sans divergence, 𝒦' l'est également."** For every rule but (next) this is
  immediate, because `ℒ | 𝒦 → ℒ | 𝒦'`. The rule (next) drops the *attacker's* running
  processes as well, so `ℒ | 𝒦'` is in general not reachable from `ℒ | 𝒦`. The attacker has
  to be repackaged: its running processes go to the waiting multiset and its waiting
  processes behind a `wait`, so that the phase change hands both back
  (`NoDiv.transition`, using `transitions_unwrap_wait`).

**`lem:vars_fill`** (`Ctx.freeVars_fill`): `var(C[Q]) = var(C) ∪ (var(Q) - scope(C))`, with the
closedness criterion the thesis draws from it (`Ctx.closed_fill_iff`).

**`lem:codage_surete`** (`Split.codage_surete`): for a private free constant `bad` occurring only in the
signal, and two public constants that `E` keeps apart, some public context makes `𝒦` emit on
`bad` exactly when some public context makes `𝒦{bad ↦ diff[c₀,c₁]}` diverge. This is what lets
the safety properties of §3.2 be read as diff-equivalence problems, and it is where chapter 2
is used a second time: **`cor:symb_libre2`** is what shows the signal is never consumed *inside*
the configuration, since no `bad`-free channel is `E`-equal to `bad`.

Three things the formalisation of `lem:codage_surete` turned up:

* The non-degeneracy assumption that §3.2 attaches to the sort of `bad` need not be assumed
  in `lem:codage_surete`: it follows from `¬ c₀ =_E c₁`, since a degenerate sort would identify the two
  public constants (`Split.not_degenerate`).
* Condition (*) can be weakened. The proof never uses that the signal's *message* is `bad`, nor
  that its continuation is `0`; it only needs every occurrence of `bad` to be the channel of an
  emission, and that channel to be the constant `bad` itself (`Split.SignalOnly`). The signal
  is never consumed, so its message and continuation are irrelevant.
* The two directions do not need the same hypotheses. Recovering a transition of `𝒦` from one
  of `𝒦{bad ↦ diff[c₀,c₁]}` (`Split.transition_of_config`, the direction (ii) ⇒ (i)) uses only
  that `E` keeps `c₀` and `c₁` apart; the freeness of `bad` and `cor:symb_libre2` are needed for
  (i) ⇒ (ii) alone.

## The dictionary attack (`ex:handshake_guessing`)

`Specification/Handshake.lean` is the first file that needs a *concrete* signature: everything
before it is parametric in `S` and `E`. The symbols are the fragment of `ex:handshake0` the attack
uses — symmetric encryption `enc`, its decryption `dec`, the function `f`, the public channel `c`
and a countable family of names — and `E` is `ex:handshake0`'s theory `E₀` in full, both equations of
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

`not_hiddenOffline` is the negation of `def:att_dict` instantiated at that protocol: the context
is one finished session, publishing `m₁` and `m₂`, the observation point is `0`, and the secret
is the shared key. What makes it provable at all is that a diff-equivalence between two
configurations running a *single* process has only one candidate witness — the bi-process
pairing them, by `PreConfig.eq_of_proj_singleton` — so it is enough to make that one
configuration diverge. The public attacker records the two messages, waits for the phase change,
receives the revealed value `y` and tests `f(dec(m₁,y)) = dec(m₂,y)`; nine transitions later the
test succeeds on the component that revealed the key and fails on the one that revealed a fresh
name, which is divergence.

What is *not* formalised is the size of `P₁*` and `P₂*` as `ex:handshake_guessing` writes them: the roles
`P_A` and `P_B`, the key function `k(·,·)`, the intruder's own sessions and the replications are
all there so that *some* run hands `m₁` and `m₂` to the attacker, and a context that publishes
the two messages directly takes their place. The equational facts, the phase change, the forced
witness and the divergence are the same.

## The open semantics (§3.3)

The point of §3.3 is to remove the quantifier over public configurations: a configuration carries
the set `𝒮` of messages the attacker knows, and the attacker's moves become rules of the
transition relation. `Deducible` is `ℱpub[𝒮]`, `ExtConfig` is `𝒦; 𝒮`, `OpenTransition` is
`tab:ex_primitives2` and `OpenDiverges` `tab:sem2`.

**`lem:corr_loc`** (local soundness) is the direction that turns the open semantics back into the
ordinary one. The attacker it builds is a *simple* process `P` whose variables name the messages
received so far; `Proc.dinst σ P` instantiates them, and `extend σ y t` is what a reception does
to the history. `Attacks E σ Dv I` packages the conclusion. Unwinding an open run back to its
start leaves the history empty, where `Proc.dinst_dsubstVars` says `Pσ` is just `P` read
diagonally — so `P` is the simple public closed process `th:cc_sem_ouv` asks for.

Two things the thesis leaves out, both found while formalising it:

* The hypothesis `𝒮 ⊆ ℱpub[im(σ)]` of `lem:corr_loc` is not enough. The conclusion
  `expr(Pσ) ⊆ ℱpub[𝒳¹ ∪ 𝒮]` needs the *other* inclusion as well, since `P` is built out of the
  variables that `σ` sends into `𝒮`. The `Names` structure carries both. (In the formalisation
  the conclusion is strengthened to `P.Public`, which is what makes the invariant compose and is
  also what `th:cc_sem_ouv` actually needs.)
* The case analysis on the rule assigns `P = wait.P'` to the rule (wait) and `P = P'` to
  everything else. **It is the other way round.** For (wait) the attacker is untouched:
  `𝒦 | Pσ → 𝒦' | Pσ` directly. It is (next) that needs the `wait`, because it drops the running
  processes — the attacker's included — so `𝒦 | Pσ` does not reach `𝒦' | Pσ`; with `P = wait.P'`
  the attacker steps into the waiting multiset first and the phase change hands it back. This is
  the same gap as in the proof of `th:equiv_incl` (`NoDiv.transition`), in the same place.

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
constant `c` — where `ex:handshake0` supplies the family `ℱ_c`; nothing in the dictionary attack
depends on it.)

**`lem:compl_loc`(1)** is proved (`locComplete_diverges`): whether the divergence sits inside `𝒦₁`,
across the two parts, or inside the attacker, the open semantics accounts for it — by
(div-comm)/(div-test), by (div-recv)/(div-send), or by (div-static). `Decomp` is the invariant
(`𝒦 ≼pub_n 𝒦₁ | 𝒦₂`, the attacker restricting no name and building its values out of `𝒮`), and
`cons_eq_add_cases` is the multiset-addition inversion that the thesis' "selon son
positionnement" amounts to. `Deducible.of_closed` records why the `𝒳¹` of `ℱpub[𝒳¹ ∪ 𝒮]` is
superfluous for the values of a configuration: those are closed, and a closed deducible value
needs no variable.

### A third finding about the rule (next)

**The thesis' case analysis for `lem:compl_loc`(2) omits the rule (next), and for (next) the lemma is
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
available before the step. The repair is therefore to state `lem:compl_loc`(2) with its conclusion
turned round, as the implication `𝒦₁'; 𝒮' ⇑o → 𝒦₁; 𝒮 ⇑o` rather than `𝒦₁; 𝒮 →o* 𝒦₁'; 𝒮'`; that
is what the induction of `th:cc_sem_ouv` uses anyway, and it is how `lem:corr_loc`(2) is stated here.

This is the third time the rule (next) is the gap, in the same shape each time: the proof of
`th:equiv_incl` ("comme 𝒦 est sans divergence, 𝒦' l'est également"), the case analysis of `lem:corr_loc`,
and now `lem:compl_loc`. In each the culprit is that (next) discards the *attacker's* running processes
along with the protocol's.

### `lem:compl_loc`(2) and `th:cc_sem_ouv`

`locComplete_step` is `lem:compl_loc`(2), by the case analysis `Transition.comp_inv` supplies: a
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

`divergesStar_iff_openDivergesStar` is `th:cc_sem_ouv`. Its hypotheses are the ones §3.1.1 and §3.3.2
ask for: the names free in `E` (`FreeNames`), infinitely many free public constants of each sort
(`FreeConstsInfinite`), and the configuration well formed with simple names.

`def:config` had to be proved preserved along the way, both halves (`Transition.wellFormed`):
the (new) case of `lem:compl_loc`(2) needs to know that a name fresh for `ℰ` really occurs nowhere.

### `lem:att_dict`: the shape of the attacker

`lem:att_dict` says the attacker of `th:cc_sem_ouv` can be taken to be a *single sequential* process
`C_L[wait. c(x₁) … c(xₙ). if u = v then 0 else 0]`, `C_L` built from `u(x)` and `ū⟨v⟩`
instructions only, with `n ≥ 1`. The thesis proves it in one sentence, *"étant donné la forme de
`P` et la sémantique du `wait`, la preuve de (ii) ⇒ (i), à l'aide du lemme 3.9, montre l'existence
d'un contexte `L` de la forme voulue"*. It is `exists_waitShape_of_not_hiddenOffline`, stated from
`def:att_dict`'s own hypothesis, and it comes out of four ingredients.

* **The shape `lem:corr_loc` builds.** `AttackerShape` records it: a chain of `ū⟨v⟩`, `u(x)` and `wait`
  prefixes ending in `0`, in a test, or in the broadcast `new y. ū⟨y⟩` of a fresh name — one base
  case per divergence rule of `tab:sem2`, one prefix per transition rule. `lem:corr_loc`(2) is stated so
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

* **What the phase change promotes.** Since `C[Q]` has no `wait` — `def:att_dict`'s hypothesis,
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

### `prop:equiv_att_dict`

By `th:equiv_incl` only `≈may ⊆ ≈diff` is at issue, and it is proved by contraposition. The thesis
proves it in §3.2 from `lem:att_dict`, then recovers from `L | P* ⇑` a normal form of the run; the
formalisation does it in §3.3 instead, as a corollary of the local-soundness construction, which
is what `lem:corr_loc` is for — so that normal form never has to be recovered. The pieces:

* *A lighter may-test than the thesis'.* Where the thesis writes `new y₁ … new yₙ` to get values it
  can be sure the protocol did not choose, the attacker can simply write down **fresh public
  constants**, which §3.1.1 entitles it to. `exists_fresh_subst_repl` builds the substitution into
  them together with the replacement that sends each back to the value it stands for. The may-test
  is then `C_L[wait. c(x₁) … c(xₙ). if u = v then (if u' = v' then 0 else d̄⟨d⟩) else 0]` with
  `(u',v') = (u,v)` with those constants for the values published since the phase change — no name
  creation at all, so no binders to fold over and no extra steps in the run.

* *That it fires on `P₁*`* — proved, `exists_barb_of_openDivergesStar`. `not_conv_subst_fresh`:
  undoing the substitution sends the inner test back to the second component of `lem:att_dict`'s
  divergence, where the test fails, so the inner test fails; the outer one succeeds because the
  divergence is oriented that way (`conv_true_and_not_conv_false`); and `barb_dictTest` runs the two
  tests and leaves the signal. Since the attacker creates nothing, the run in the double semantics is
  empty and everything happens in the first projection.

* *The machinery it is built on.* What the run of `lem:corr_loc` ends in is a parameter (`AttacksTo`),
  so the construction that yields `th:cc_sem_ouv`'s diverging attacker yields the may-test and its
  run; the shape it carries is a parameter too (`ShapeSpec`); and the iterations thread an arbitrary
  invariant on the history and the configuration, which is how the emitting phase's description
  reaches the base case (`PreHist`, `EmitHist`, `emitHist_of_preHist`). The construction is stated
  as a **transport** — "any attacker for the end of the run becomes one for its start" — with the
  endpoint quantified *inside*, so that what the base case writes down may depend on the run. That
  is what lets `prop:equiv_att_dict` take its signal fresh for the prefixes (see below).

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
    `attacksIn_dictTest` takes `d` fresh for it. This is the thesis' own order of proof — `lem:att_dict`
    first, `d` afterwards.

* *The description of the emitting phase.* `StarEmitting` says each process after the phase change
  is the emission `new x. c̄⟨diff[s,x]⟩` of the secret, or `c̄⟨diff[s,n]⟩` once the `new` has created
  `n`, and records which secret each created name stands for; the bookkeeping stays light because
  the name is registered when the `new` fires, where the rule's own freshness condition makes it
  new. `EmitInv` bundles that with well-formedness, `emitInv_of_starInv` establishes it at the phase
  change, `OpenTransition.emitInv` carries it through, and `EmitInv.histReducible` extracts the
  hypothesis that orients the divergence.

## What §3.1 and §3.2 do not cover yet

* The thesis states `prop:renom_diff` as `≈nam ⊆ ≈sel`, relating configurations that restrict
  *different* sets of names. Under the convention of §3.1.4 adopted here — a double
  configuration restricts simple names — `≈sel` relates the two projections of one such
  configuration, so what the statement expresses is that `≈sel` is preserved by renaming both
  sides, which is what "la diff-équivalence est stable par renommage" says. The general form
  would need the double names of §3.1.4 with their partial-injection condition.
* **The strictness of the inclusions of `th:equiv_incl`**, partly. `Specification/Examples.lean`
  proves that the chain is not vacuous and not trivial: `≈diff` is reflexive, witnessed by the
  diagonal double configuration, which never diverges (`noDiv_diag`, `diffEquiv_refl`); and
  `0 | 0 ≉bf 0`, `!0 ≉bf 0`, because a configuration with nothing running and nothing waiting is
  stuck while the left-hand sides still move (`not_strongBarbedCong_par_nil`,
  `not_strongBarbedCong_repl_nil`). By `th:equiv_incl` the same two pairs separate `≈diff` as well.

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
* Of the eight examples of the chapter, four are formalised: `ex:handshake_guessing` (see above) and the
  three of §3.4.1 (see below). What is left is the modelling of the Handshake protocol in
  `ex:handshake0` and `ex:handshake` — the signature and the theory *are* formalised, in
  `Specification/Handshake.lean`, but not the processes `P_A`, `P_B`, `P` — the simple-secrecy
  variant `P₀*` of `ex:handshake_secrecy`, whose claim that simple secrecy *holds* is the chapter's only
  positive protocol statement and is attributed to ProVerif, the authentication variant of
  `ex:handshake_auth`, which depends on `def:auth`, and the primitive tables of §3.1.3.
* **`def:auth`** (authentication). It quantifies over monitor processes `T_inj` and
  `T_non-inj` that the thesis specifies in prose and only sketches as an encoding.

## Next steps

**`prop:equiv_att_dict` is proved** (`hiddenOffline_iff`): on `def:att_dict`'s configurations the four
equivalences of §3.1.3 coincide. Three implications are `equiv_incl`; the fourth is
`hiddenOffline_diffEquiv_of_mayEquiv`, which turns a failure of the diff-equivalence into a
may-test that separates the two projections (`exists_barb_and_not_barb`).

**The write-up is done** (`these/specification.tex`, rebuilt with `make` in `these/`). `prop:equiv_att_dict`'s proof in §3.2 is now three lines — it cites the may-test — and the construction of that
may-test has moved to §3.3, where it is the second item of `lem:att_dict`, sharing its induction. Both
normal-form displays of the old sketch are gone, and with them the `new y₁ … new yₙ`: fresh public
constants do its work. The signal's two conditions are stated and justified where the constant is
chosen — its sort is the sort of the test, and it is fresh for `C_L` and the constants `e_z` as well
as for `P`, with the counterexample that shows why — as are the two points the negative half rests
on, the pairwise distinctness of the published names and the restriction of `θ` to the values
published since the phase change. Nothing downstream renumbers: `lem:att_dict` is still 3.11.

## The symbolic semantics (§3.4)

**§3.4.1 is done** (`Specification/Constraints.lean`). An intruder constraint system
(`def:sci`) is the chronological list of its items — `pub w t` for `w ▷ t`, `ded x` for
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

**`prop:rel_sat_equiv`** is proved, all four items: S-equivalent systems are equivalent
(`SEquiv.cEquiv`, which needs a public constant, so `FreeConstsInfinite E`); `Σ` is universal iff
it is equivalent — iff S-equivalent — to `⊤(Σ)` (`universal_iff_cEquiv_csTop`,
`universal_iff_sEquiv_csTop`); `Σ` is satisfiable iff it is *not* equivalent, and not S-equivalent,
to `⊥(Σ)` (`satisfiable_iff_not_cEquiv_csBot`, `satisfiable_iff_not_sEquiv_csBot`); and, when one
non-degenerate sort receives every other by a free public symbol (`Collapsing`), S-equivalence is
decided at that sort alone (`sEquiv_iff_sort`), by `cor:symb_libre1` on free symbols.

`sEquivAt_iff` is worth singling out: S-equivalence at a sort, with the two added constraints
unfolded, says that for all recipes `M`, `N` of that sort over the frame, `θ` solves one system
with `Mλ =_E Nλ` exactly when it solves the other with the same. In particular the relation does
not depend on the variables chosen for the test — the thesis' parenthetical remark, here a
theorem — and `SEquiv` is that, at every sort.

**§3.4.2 is done** (`Specification/Symbolic.lean`): symbolic configurations, the transitions of
`tab:sem_symb` (`SymbTransition`, which takes no `Rules S α` — a symbolic test is recorded, not
performed), the rule (div-Σ) of `tab:div_symb` (`SymbDiverges`), and the instantiation relation `≼`
(`Inst`). Arities being positions in the list, the *order* in which (send) appends its items is the
thesis' condition `ar(Z) = |Φ|`: the `ded` for the channel comes before the published message.

**`lem:compl_loc_symb` is proved** (`Specification/SymbComplete.lean`), both halves. Two tools carry it.
The instantiated frame is exactly what the attacker knows, so recipes and deducibility coincide
(`deducible_frameKnows_iff`) — this is `exists_dsubst_of_deducible` of §3.3 read through the
frame. And a constraint the two components disagree on makes the two projections have *different
solutions*, hence not S-equivalent by `prop:rel_sat_equiv`(1), so that (div-Σ) applies
(`not_cEquiv_append_eq`, `symbDiverges_of_not_cEquiv`); when the disagreement is between two
recipes, (div-Σ) applies at once (`symbDiverges_of_recipe_div`), which is the (div-static) case.
`symbComplete_diverges` is part (1) and `symbComplete_step` part (2), rule by rule.

**`lem:corr_loc_symb` is proved** (`Specification/SymbSound.lean`), both halves. Part (1)
(`symbSound_diverges`): on a coherent system the failure of S-equivalence yields a solution and
two recipes the components disagree on (`exists_recipe_div_of_symbDiverges`), and the instance
they define diverges by (div-static). Part (2) (`symbSound_step`) is the thesis' alternative: a
step from a coherent configuration either leaves an incoherent system, and then the four
`div_of_not_coherent_*` lemmas turn that incoherence into an open divergence of an instance of
the *source*, or leaves a coherent one, and then every instance of the target is reached from an
instance of the source by the open rule of the same name.

**`th:cc_sem_symb` is proved** (`divergesStar_iff_symbDivergesStar`): a public configuration makes
`𝒦` diverge exactly when `ℐ(𝒦) ⇑o`, and exactly when `𝒥(𝒦) ⇑s`. The first equivalence is
`th:cc_sem_ouv`; the second is `openDivergesStar_iff_symbDivergesStar`, by induction along the run
in both directions, with `SymbConfig.WF` carried along by `SymbTransition.wf`. The hypotheses are
those of `th:cc_sem_ouv` plus the closedness of `𝒦`, which is what makes `𝒥(𝒦)` well formed: its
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
in `def:sci`'s conditions (ii)–(iii) (`s_j λ` for `s λ`); `⊤(Σ) et λ` for `⊤(Σ) et Σ` in
`prop:rel_sat_equiv`(2), with the sentence it broke; the arity `maxar(𝒞)` for `|Φ|` in `lem:corr_loc_symb`(1);
the restriction `λ'|var²(𝒞)` for `λ'|var¹(𝒞)` in `lem:corr_loc_symb`(2), `λ` being first-order; `𝒥(𝒦) =
∅; {𝒦}; ∅; ∅; ∅` for `𝒦; ∅; ∅` in `th:cc_sem_symb`; and a doubled *alors* in `lem:corr_loc_symb`'s statement.
None of them affects a proof.

**§3.4 is complete**: `def:sci` and `def:sat`, `prop:rel_sat_equiv`, `tab:sem_symb` and `tab:div_symb`,
`lem:compl_loc_symb` and `lem:corr_loc_symb`, `th:cc_sem_symb`.

# Chapter 3, §3.5: decidability

**What is out of reach here.** The headline results of §3.5 are *complexity* statements —
`th:dec_sem_symb` and `th:dec_access` read "résoluble en temps polynomial non-déterministe avec oracle pour la
S-équivalence", and `prop:sat_reduc_access` and `prop:3sat` are polynomial-time reductions. This development
has no model of computation, so the words "temps polynomial non-déterministe" are not formalised.
Everything they rest on is: `lem:renom_sem_symb` for variables and for names, the finiteness of the search
and the reduction of divergence to finitely many S-equivalence problems, the bounds on the length
of a run and on the size of the systems it builds, the statement (*) inside `th:dec_sem_symb`(2), the
characterisation inside `th:dec_access`, and the three reductions of `prop:sat_reduc_access`, `prop:reduc_unif` and `prop:3sat`
with the size of what they build.

**Two errors in the proof of `th:dec_sem_symb`(2)**, found by trying to formalise it, and now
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
measure that decreases is the one `SymbConfig.measure` formalises. The proof of `th:dec_sem_symb`(1)
bounds the size of a reachable configuration by "une telle transition introduit au plus 4
nouveaux sous-termes", which (comm) refutes — it substitutes an arbitrary emitted value, so the
new nodes are as many as the receiving process has; the write-up now carries the
accumulated-substitution argument that is formalised here, with the factor `card ι` it entails.
And the proof of `prop:sat_reduc_access` says the run of `P(Σ)` rebuilds `Σ`, where it rebuilds it
renamed and interleaved with a channel constraint per input and per output; the write-up now says
so, and why that leaves satisfiability alone.

**A third error, in the proof of `th:dec_access`.** The thesis characterises the divergent
symbolic configurations of a reachability problem by: `diff[c₀,c₁]` appears *in the frame `Φ`*
and `fst(Φ;𝒞)` is satisfiable. The first condition is not necessary — and in the encoding of
`lem:att_dict` it never holds, so the criterion as stated would make the encoding never diverge.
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
configuration the encoding of `lem:codage_surete` starts from, so `not_sEquiv_iff_of_reachable` states the
characterisation for any configuration a run reaches.

That last step is what made condition (*) of `lem:codage_surete` precise. `Split.SignalOnly` now says what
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
projections cannot share a solution and `prop:rel_sat_equiv`(1) applies. The second half needs that
the first-order solution of a system with a simple frame is itself simple (`simpleVals_fo`),
which is where "the frame is simple" is used.

**`prop:reduc_unif` is proved** (`satisfiable_unifSystem_iff`): an `E`-unification problem
`u =ᴱ? v` between public terms is solvable by a public substitution exactly when the system
`{Xᵢ ▷? xᵢ}; {u =ᴱ? v}` is satisfiable. The forward direction reads the recipes off the
solution — with an empty frame they are closed public terms — and the converse closes a public
unifier by substituting free public constants for the variables it leaves, which is the
"par renommage" of the thesis' proof.

**`lem:renom_sem_symb` is proved for variables** (`Specification/SymbRename.lean`). A renaming is a
bijection of the variables of each sort; it acts on terms, values, items, systems, processes —
their binders included — and on solutions, a recipe being renamed along with the parameters it
is written over. Renaming preserves solutions (`Sol_csVren`), satisfiability, S-equivalence
(`sEquiv_csVren`), divergence (`symbDiverges_vren`) and every rule of `tab:sem_symb`
(`SymbTransition.vren`); the renaming being bijective, the renamed configuration makes the very
same step, which is the thesis' `∃ 𝒥₂'` in the sharpest form.

**And for names** (`Specification/SymbNames.lean`). A renaming of *names* — the permutation of
symbols of §3.1.1, whose action on terms is chapter 2's replacement of free constants — acts on
items, systems and symbolic configurations (`csRename`, `SymbConfig.rename`) and preserves the
first-order solution (`fo_csRename`), solutions (`Sol_csRename`), satisfiability, equivalence and
S-equivalence (`sEquiv_csRename`), divergence (`symbDiverges_rename`) and every rule of `tab:sem_symb`
(`SymbTransition.rename`), in the `iff` form as for variables. Names are easier than variables
here: a recipe is a *public* term and names are not public, so a renaming leaves the recipes of a
solution alone, and the side conditions of (recv) and (send) are about variables, so nothing has
to be transported but the freshness condition of (new) — exactly as in `lem:renom_sem2`, which
`Specification/Renaming.lean` proves for the ordinary semantics.

**The name (new) chooses is immaterial.** `SymbConfig.NamesIn` is `def:config`'s name invariant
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
from `lem:renom_sem_symb`: "la sémantique symbolique devient à branchement fini. Par le lemme de König et le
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
divergence (`symbDivergesStar_congNam`, `lem:renom_sem_symb`'s two halves together) and every rule drops the
measure, iterating `succs` with a budget of `J.measure` steps collects a finite list of constraint
systems of which one fails S-equivalence exactly when `J` diverges
(`symbDivergesStar_iff_exists_mem_sysList`); composed with `th:cc_sem_symb` that is
`divergesStar_iff_exists_mem_sysList`, the thesis' sentence end to end. König's lemma is not
needed: the measure bounds the depth of the search uniformly, so an induction on it suffices.

**And it is bounded, not merely finite.** The decidability sentence needs only finiteness, but the
NP argument of `th:dec_sem_symb`(1) needs a polynomial bound on the branching — "le nombre de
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
§3.4 above. By `lem:renom_sem_symb` the run can be renamed so that it only introduces variables outside a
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

**`prop:sat_reduc_access` is proved** (`satisfiable_iff_reachesBad_accProc`,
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
and for the *channel* it uses, so the system the run builds is `Σ` renamed — `lem:renom_sem_symb` again —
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
run to an emission whose constraint system is satisfiable — the sense in which `th:dec_access` reads
accessibility with an oracle for satisfiability.

**The reduction of `prop:3sat` is polynomial**, in the sense the thesis needs: the encoded
system has `2 + n + 5m` items (`length_sys`) and its dag — "le nombre de sous-termes distincts",
which `csSubterms`/`csSize` now define for a system as `SymbConfig.subterms` does for a
configuration — has at most `9m + n + 3` nodes (`csSize_sys_le`), every node being a link of the
tower, a link of a clause's chain, a published message, or a variable. The word "time" would need
a machine model; this is the arithmetic it rests on.

**`prop:3sat` is proved** (`satisfiable_sys_iff`, `Specification/ThreeSat.lean`): over the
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
oracle for S-equivalence *between positive systems* is all that `th:dec_sem_symb`(2) ever calls — the
sentence "sans cette règle tous les systèmes de contraintes engendrés sont positifs" of its proof.

**The three examples of §3.4.1 are proved** (`Specification/HandshakeSymb.lean`), in the concrete
signature and theory of `Specification/Handshake.lean`. `ex:handshake_sys`: the main session of the
Handshake protocol, written by hand as a constraint system, is satisfiable, the solution being the
normal run (`satisfiable_sysMain`) — the thesis' arities `ar(X₁) = 1` and `ar(X₂) = 2` are the
*positions* of the two `ded` items in the chronological list, so nothing has to be said about them.
`ex:handshake_equiv`: publishing the true key and publishing another private constant give two systems that
are equivalent — the item they differ by is a publication, which asks nothing of a solution
(`cEquiv_sysKey`) — but not S-equivalent (`not_sEquiv_sysKey`): the test `f(dec(w₁,w₃)) =ᴱ?
dec(w₂,w₃)`, which the recipes of arity 3 allow, converts on the true key and is separated by the
group model on the other constant, its two sides being `κ · φ` and `φ · κ` — the very terms of the
dictionary attack of `ex:handshake_guessing`, as the thesis remarks. `ex:handshake_passive`: on a *frame* — a system whose
items all publish — S-equivalence is exactly static equivalence (`sEquiv_iff_static`), stated for an
arbitrary signature since nothing of the protocol is used; closedness of the frame, which the
thesis assumes, is not needed.

**§3.5 is complete** but for the complexity statements of `th:dec_sem_symb` and `th:dec_access` and of
`prop:sat_reduc_access` and `prop:3sat`, which would need a machine model: what is proved here is that the
reductions are correct, that what they build is of the size the thesis claims, that the search
space a run explores is bounded and finitely branching, and that deciding divergence comes down to
finitely many S-equivalence problems.

## The complexity claims of §3.5

They are of two kinds. `th:dec_sem_symb` and `th:dec_access` are *relativized* upper bounds — nondeterministic
polynomial time with an oracle — and no machine model is available here; `prop:sat_reduc_access` to `prop:3sat`
are reductions, whose polynomial time is a statement about the size of what they build. What can
be proved without a model of computation is the arithmetic underneath. The NP argument of
`th:dec_sem_symb` and `th:dec_access` rests on three counting facts:

1. **runs are short** — proved (`symbSteps_le_measure`, below);
2. **the systems they build are small** — proved (`symbSteps_size_le`, below);
3. **a configuration has boundedly many successors modulo `≅nam`** — proved: the successors are
   `≅nam` to the members of an explicit list (`exists_mem_succs`, below), that list is of
   quadratic length (`length_succs_le_measure`), and deciding divergence comes down to the
   finitely many S-equivalence problems it collects (`divergesStar_iff_exists_mem_sysList`).

**Runs are short** (`symbSteps_le_measure`). A *finite* configuration is one with no replication
(`Proc.NoRepl`), and the measure is twice its instruction count plus one while a process waits
(`SymbConfig.measure`). Every rule of `tab:sem_symb` drops it (`SymbTransition.measure_lt`): all of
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
binders (`AvoidsNew`), which `exists_fresh_steps` — `lem:renom_sem_symb` — always allows.

**The bound** (`symbSteps_size_le`, `symbSteps_size_le_measure`). Iterating along a run
(`SymbSteps.insts`) gives `Insts B D' σ' J'` with `|D'| ≤ |D| + 2n`; counting one instance per
component (`ncard_instances_le`, `Insts.ncard_subterms_le`) gives

> `|dag(J')| ≤ card ι · (|dag(J)| + 2n)`  and  `‖J'‖ ≤ instr(J) + card ι · (|dag(J)| + 2n)`,

and with `n ≤ measure J` a bound in the source alone. For a bi-process `card ι = 2`: this is the
thesis' linear claim, with the doubling the thesis does not mention made explicit.
