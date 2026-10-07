# From the formalisation to a tool

The development proves the procedure correct, complete and terminating, and §4.6's criterion as a
biconditional. None of that is *executable*: the rules are inductive **relations**, the readings are
`Set`-valued, and the one existence theorem that looks like an algorithm — `exists_mgu` — is a
strong induction on the number of variables with classical choice inside. This file is the plan for
an executable procedure and a command-line tool, and for the refinement proof that ties the
executable back to the relation the chapter is about.

## What is in the way, precisely

Five things, and only the last two are real work.

1. **`DecidableEq (Term S α τ)`.** `Term.app f hf ts` carries its arguments as a function
   `Fin (S.arity f) → Term …`, so no instance derives. One hand-written decision procedure (a
   mutual recursion with `Fintype.decidableForallFintype` at the arguments), or a `beq` with
   `LawfulBEq`. Everything else decidable follows.
2. **The `Set`-valued readings.** `xSt`, `xPars`, `xDed`, `xVars`, `xCovered`, `xFacts` are `Set`s.
   The development already carries `Finset` twins where a proof needed one — `xVarFinset`,
   `xValVarsFinset`, `xBoundFinset`, `Val.varsFinset` — with `mem_…_iff` bridges, so the pattern and
   half the lemmas exist. The rest is mechanical.
3. **`Classical.propDecidable` inside the data** — mostly *spurious*, and now gone. Fifteen
   definitions on the evaluation path carried a `noncomputable` marker they did not need:
   `updSubst`, `updRecipe`, `foFrom`, `fo`, `updT`, `canonStep`, `canonFrom`, `xFrame`, `xFrameAt`,
   `xEval`, `oneSubst`, `updVars`, `updRc`, `backOf`. Deleting the marker is the whole change, and
   with it **the frame and the evaluation of a recipe in it compute** — which is the deduction
   oracle `Project` and `Discard` test, deducibility over a frame *being* evaluation
   (`xDed_xEval`). Three markers are genuine, and **none of the three is on the executable's path**: each lives inside
   an existence proof, where a classical choice costs nothing.

   * `updFam` is used once, inside `exists_rc_fam` — a `∃ rc′, …` of the completeness construction.
   * `XItem.rhsPair` and `xRhsOf` are used once, inside `exists_freshConsts`.
   * `invIn` and `invOf` likewise, and only there.

   So nothing has to be rewritten. What the *tool* needs instead is a **concrete-signature
   `def freshConsts : FreshConsts E Γ`**, because `exists_freshConsts` yields only
   `Nonempty (FreshConsts E Γ)` and a witness cannot be printed from a `Nonempty`. At a signature
   the tool owns, the constants can be minted deterministically and the structure's fields proved
   at that supply — a layer-5 obligation, not a layer-0 one.
4. **A unifier.** `exists_mgu` is not an algorithm. A computable Martelli–Montanari (or Robinson
   with occurs-check) returning `Option (List ((τ : S.Srt) × α τ × Term S α τ))`, plus the proof
   that its output satisfies `Mgu`, `SuppIn`, `ImgIn`, `MguClosed` and finding 121's most-generality
   — which is exactly what the rules record and what the branching proofs consume.
5. **Enumerators for the ten rules.** Each rule is a relation that *guesses*. What the executable
   needs is `successors : XSystem → List XSystem`, and the branching proofs already did the hard
   part: `finite_narrowing`, `finite_constrain`, `finite_coalesce`, `finite_project`,
   `exists_finite_cover_imitate`, `exists_finite_cover_context₁`/`₂`, `finite_xDiscardStep`,
   `exists_finite_cover_relate` each name **the datum the rule branches on**. The enumerator's index
   set is that datum, read as a list.

Not in the way: the state type. `XSystem S α ι` is a list of items over `Term`s, and
`Val S α ι τ = ι → Term S α τ` collapses to a term at `ι := Unit`, which is chapter 4's setting
(`Subsingleton ι` is a hypothesis almost everywhere). `Subst` stays a function; it is built from
`oneSubst`/`updT`/the unifier's assoc list, all computable once (3) is done.

## The layers

### 0 · `Compute/` — decidable equality and the finite readings
**`DecidableEq (Term S α τ)` is done** (`Compute/DecEq.lean`): no instance derives and none can,
the arguments being a map out of a `Fin` rather than a constructor's fields, but `Fin n` is a
`Fintype`, so equality of two argument families is decidable as soon as equality of their values
is — and that is the recursion. `Compute/Smoke.lean` pins it with `#guard_msgs` on an `#eval`,
which is the only check that an instance *computes*: a `Decidable` built with
`Classical.propDecidable` is useless to a tool, and this file breaks rather than the tool if one
ever appears on the path.

**The finite twins are done too** (`Compute/Finsets.lean`). Six of the eight readings the rules test
are *selector-shaped* — `{p | some p ∈ Γ.map sel}` for an item-level
`sel : XItem → Option (Sigma α)` — so one construction and one bridge lemma serve `xPars`, `xDed`,
`xBound`, `xSolved`, `xSolvedFo` and `xSolvedSo`; the other two are unions over the items
(`xIntro`, because an equation introduces a *list* of binders; `xCovered`, because a constraint
covers a value's variables) and take the shape `xVarFinset` already has.

*One practical note worth not rediscovering.* The `Decidable (p ∈ xPars Γ)` instances compute when
supplied explicitly but Lean does **not** find them by resolution: a `Decidable (p ∈ s)` with `s` a
`Set` is not usefully indexed, `Set` membership being a function application. So the executable
computes with the `Finset` twins and the `Set` statements stay for the proofs, with the `mem_…`
bridges between them. Fighting for the instances is wasted effort.

**And the evaluation path computes** — see (3) above. Two things the plan expected to owe turn out
not to be owed. `xFactsList` is not needed: the executable does not *search* the facts, it evaluates
the recipe in the frame and compares, which is what `xDed_xEval` says a frame's deduction is. And
the three remaining `noncomputable` markers need no twins, each being confined to an existence
proof.

**So layer 0 is done.** What is left before the tool runs is a concrete signature —
`Op`/`Srt` as inductive types or `String`s with `DecidableEq`, `α τ := ℕ` — and, for witness
output, the `freshConsts` term of (3). §3.6's handshake example already supplies a signature, and it
is what the smoke pins run on.

### 1 · `Compute/Rewrite.lean` — the equality oracle
One-step rewriting as a function, normalisation (`partial def` or fuel), and
`decide (Conv E u v)` by comparing normal forms. `R` convergent and terminating are hypotheses of
the chapter already; under them, normalisation decides `=_E` — which is what `XResolved`'s
disequality and normality clauses need, and what `prop:syst_resolus`'s "oracle pour le problème du
mot" is.

### 2 · `Compute/Unify.lean` — the unifier
Martelli–Montanari on a list of equations with an occurs-check, returning the substitution as an
assoc list together with its support. Then the refinement: `unify eqs = some σ → Mgu σ.toSubst eqs`
and the four conventions, and `unify eqs = none → ¬ ∃ θ, UnifiesAll θ eqs`. This is the one layer
whose proof is substantial, and it closes finding 121's debt in the direction the executable needs.

### 3 · `Compute/Steps.lean` — ten enumerators
`stepCoalesce`, `stepImitate`, `stepProject`, `stepFail`, `stepDiscard`, `stepNarrowing`,
`stepConstrain`, `stepContext₁`, `stepContext₂`, `stepRelate`, each `XSystem → List XSystem` (or
`List (XSystem × Data)` where a later proof needs the datum). Two refinement statements per rule:
*soundness*, `Δ ∈ step Γ → XStep Γ (some Δ)` (or `XMainStep`), which is what the executable's
answers rest on; and *completeness up to renaming*, `XStep Γ (some Δ) → ∃ Δ′ ∈ step Γ, XRenEq V Δ Δ′`,
which is the branching proofs re-read as a list.

**Fresh names.** The rules invent fresh variables and §4.1 asks them to avoid a reserved set — a
condition the development currently *assumes* (`XPhaseConv`, one of the four conditions
`exists_finite_cover_stdStar` takes). An enumerator picks them from a deterministic supply
(`ℕ` above the system's maximum), and that **discharges the condition** rather than assuming it.
Making the procedure computable is therefore not only engineering: it pays off one of the four open
conditions.

### 4 · `Compute/Search.lean` — the procedure
Saturate the priority rules (terminating by §4.1.3's `prioMeas`), then branch on the main rules,
depth-first, with the stopping condition `¬ XSubsumes Γ Λ` as the loop check. Two versions:

* **fuel-bounded**: `search : ℕ → XSystem → Option Bool`, total, `none` meaning *out of fuel*.
  Soundness is immediate from layer 3; completeness needs "satisfiable → some run of ≤ n steps
  reaches a resolved system", which is `exists_resolved_of_initial` plus a bound on the run's length
  — and *that* bound is finding 120's open end, so the honest first statement is
  `search n Γ = some true → Satisfiable` and `Satisfiable → ∃ n, search n Γ = some true`.
* **proved-total**: recursion on `measT`, once a computable measure exists (the components are
  `Set.ncard`s today; `Finset.card` twins would make them computable).

### 5 · `Tool/Main.lean` — the executable
`lake exe decide-constraints`. Input: a small textual format — sorts, symbols with arities and
public/private marking, rewrite rules, the frame `Φ`, the constraints `𝒞`. Output: the verdict,
and on `satisfiable` the witness `λ` (computable once layer 0 is in: `canonFrom` is `noncomputable`
only because of the classical `if` in `rc₀`), pretty-printed. A second mode for the
inclusion/S-equivalence question once Prop 4.5(2) is instantiated: append a test pair per sort and
apply the criterion's test — build `θ₀`, `λ₀`, `λ₀′`, and check the equations of `Ψ` in
`Σ′`'s frame modulo `E`, which layer 1 decides.

## What the algorithm rests on, and what it does not

§4.6 is the **complexity** section (`sec:algo_NP`, procedure.tex:7406). The algorithm needs nothing
from it. Both clauses of `prop:resume` are *wrappers*: clause 1 is "satisfiable, and the witness is
small", clause 2 is "not included, and the witness is small", and stripping the bounds leaves the
propositions below, all of them earlier in the chapter.

| what the tool does | what it rests on | where |
|---|---|---|
| answers `satisfiable` | Prop 4.5(1), a resolved system is satisfiable · Prop 4.12, correctness | §4.1 (`sec:proc_decision`) · §4.2 |
| answers `unsatisfiable` | Prop 4.30, completeness | §4.4 |
| terminates | `prop:terminaison`(1), or fuel | §4.5 |
| prints the witness | Prop 4.5(1)'s construction, `canonFrom` | §4.1 |
| answers S-equivalence | Prop 4.5(**2**), the inclusion criterion | §4.1 |

`sol_iff_exists_resolved` is the one thing in `Criterion.lean` that looks like §4.6 content and
isn't: it formalises §4.6's *opening sentence*, and its proof calls completeness and
`sol_of_resolved_stdStarW` — Propositions 4.30, 4.5(1) and 4.12. It is a convenient statement to
specify the tool against, never an ingredient.

So the **inclusion criterion the S-equivalence mode needs is `prop:syst_resolus`(2) = Prop 4.5(2)**,
which sits at procedure.tex:568, in the chapter's first section — not `prop:resume`(2). Findings
134–137 attach to Prop 4.5(2); `prop:resume`(2) and finding 120's polynomial bound are off the
tool's critical path altogether.

**One test pair per sort.** Finding 136's coercions `h_τ : τ → τ*₀` exist to make a *single* test
pair adequate in a sorted signature. A tool that appends the test itself should append one pair
**per sort** and skip the chapter's condition (*) entirely: that is what chapter 3's `SEquiv`
already quantifies over, and it removes a hypothesis on the input signature instead of imposing
one.

**Three of the four assumed conditions are discharged by implementing.**
`exists_finite_cover_stdStar` assumes four things of a derivation; an executable gives three of them
away. §4.1's **reservations** are discharged by a deterministic fresh-name supply. The **stopping
condition** is something the search *implements*, so it is a property of the search and not a
hypothesis. And "no phase takes `Discard` as its main rule" holds because the search never does.
What remains is the `Context` rules' positional condition, which is the enumerator's business to
respect.

## The decisions taken

**Verified as you go, rule by rule.** Layers 0–2 are finished with their proofs, and then each rule's
enumerator is built together with its soundness proof before the next one starts. Nothing is
runnable until all ten are done, and no intermediate state has an untrusted gap.

**Both halves: satisfiability and S-equivalence.** The tool parses a problem file and decides
satisfiability; a second mode appends a test pair per sort and runs the inclusion criterion. The
second mode needs **Prop 4.5(2)** instantiated, which is independent of layers 0–4 and can be
finished alongside them.

So the order is: layer 0, layer 1, layer 2, then the ten rules of layer 3 one at a time, then
layer 4 and the tool's satisfiability mode, with Prop 4.5(2)'s instantiation folded in wherever it
fits and the S-equivalence mode last.

## Sizes, and the two orders they can be built in

| layer | lines, executable only | lines, with the refinement proof |
|---|---|---|
| 0 Core | ~300 | ~500 |
| 1 Rewrite | ~200 | ~600 |
| 2 Unify | ~300 | ~1500 |
| 3 Steps | ~700 | ~3000 |
| 4 Search | ~200 | ~600 |
| 5 Tool | ~500 | ~500 |
| | **~2200** | **~6700** |

**Trusted first** gets a usable tool at ~2200 lines, with the chapter's theorems as the
specification and the enumerators as the trusted gap; the refinement proofs then close that gap rule
by rule, each one independently. **Verified first** never has an untrusted gap but produces nothing
runnable until layer 3's proofs are done.

## What a reader should be told either way

The tool decides the problem the *chapter* specifies, and one of its ingredients is external to the
formalisation even in the verified version: `R` convergent and terminating, hypotheses of the
chapter that the tool does not check unless a termination checker is added. Abadi–Cortier — which
the thesis itself admits — is **not** among them: it belongs to §4.6's complexity argument, and the
tool's verdicts, satisfiability and inclusion alike, rest on propositions proved here.
