# From the formalisation to a tool

The development proves the procedure correct, complete and terminating, and §4.1's inclusion
criterion — `prop:syst_resolus`(2) — as a biconditional. None of that is *executable*: the rules are inductive **relations**, the readings are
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
3. **`Classical.propDecidable` inside the data** — mostly *spurious*, and now gone. Eighteen
   definitions on the evaluation path carried a `noncomputable` marker they did not need:
   `updSubst`, `updRecipe`, `foFrom`, `fo`, `updT`, `canonStep`, `canonFrom`, `xFrame`, `xFrameAt`,
   `xEval`, `oneSubst`, `updVars`, `updRc`, `backOf`, `Term.substVar`, and §4.1.1's canonical pair
   itself, `lv₀` and `rc₀` — the last two once being a parameter was *decided* rather than chosen
   classically (`decidableMemXPars`, finding 138), which is the only thing either of them asked of
   a `Set` (and so **the canonical solution of a resolved system computes**, and the tool prints
   it). Deleting the marker is the whole change, and
   with it **the frame and the evaluation of a recipe in it compute** — which is the deduction
   oracle `Project` and `Discard` test, deducibility over a frame *being* evaluation
   (`xDed_xEval`). Three markers are genuine, and **none of the three is on the executable's path**: each lives inside
   an existence proof, where a classical choice costs nothing.

   * `updFam` is used once, inside `exists_rc_fam` — a `∃ rc′, …` of the completeness construction.
   * `XItem.rhsPair` and `xRhsOf` are used once, inside `exists_freshConsts`.
   * `invIn` and `invOf` likewise, and only there.

   So nothing has to be rewritten. What the *tool* needed instead was a **concrete-signature
   `def freshConsts : FreshConsts E Γ`**, because `exists_freshConsts` yields only
   `Nonempty (FreshConsts E Γ)` and a witness cannot be printed from a `Nonempty`. That is
   `Tool/Witness.lean`, and it came out short: the constants are `pc (bound + rep x)` where `bound`
   exceeds every public constant the system and the theory mention, so freshness, non-occurrence
   and freeness are all **one inequality**; `rep` reads the pairing off the system rather than
   choosing constants and then matching them, which makes `paired` hold by construction; and the
   two inverses are `backOf` of two partial maps on indices, which is where finding 137's
   observation lives — `rep` collapses `X` and the `x` it deduces onto one constant, so the
   first-order inverse sends it back to `x` and the second-order one to `X`.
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
is — and that is the recursion. *One dead end not to retry.* The first attempt mirrored a term into
an untyped tree whose arguments are a `List`, to decide equality there and transport it; that tree
is a **nested** inductive, on which `deriving DecidableEq` reports that no handler applies and the
`induction` tactic refuses to run at all, so the instance has to be hand-written anyway — at which
point the mirror only adds an injectivity lemma. Deciding equality on `Term` directly costs one
`Fintype.decidableForallFintype` and no casts. A parse-and-print type is a *layer 5* question, and
should be shaped by the parser rather than by this. `Compute/Smoke.lean` pins it with `#guard_msgs` on an `#eval`,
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

### 1 · the equality oracle — **done**
Three files, and the shape of all three is forced by the same obstacle: a `Term`'s arguments are a
function, so the recursion that matches or rewrites them cannot be structural in the obvious way.

**`Compute/Assoc.lean`** — a substitution as data: `Assoc S α = List ((τ : S.Srt) × α τ × Term S α τ)`
with `find?`, `dom` and `toSubst`, the identity off its domain. Two facts carry the matcher's
proofs: `toSubst_append_of_disjoint` (extending a list at the front leaves it alone on its own
domain, so an equation checked against the bindings found so far stays checked) and `Agrees` —
*every entry records `θ`'s value* — which is a condition on the list's **entries**, hence maintained
by the only operation the matcher performs.

**`Compute/Match.lean`** — one-sided matching, on a *list* of equations rather than a pair, because
an `app`/`app` equation produces one equation per argument and pushing them onto the list is where
the single dependent cast lives: once the two head symbols are identified, the argument sorts agree.
Recursion is on fuel, with `Eqns.measure` (the patterns' total size) as what the fuel stands for;
`matchTerm?` supplies `size + 1` and the fuel is invisible from outside. Proved: `matchEqns_extends`
(the answer extends the accumulator disjointly — the invariant the rest rests on), `matchEqns_sound`,
`matchEqns_isSome` (*a solvable list gets an answer*, which is what stops a matcher that always
fails from being correct), and the headline `matchTerm?_isSome_iff : (∃ σ, matchTerm? l t = some σ) ↔
∃ θ, lθ = t`. One practical note: the definition dispatches on the two terms with tactic `cases`, so
its generated equations are a `Term.casesOn`; the four the proofs want are derived once, each by
`iota` reduction at an instantiated pattern, and every proof goes through those.

**`Compute/Rewrite.lean`** — `ruleStep?` (one rule at the root, the sorts' agreement being the one
`dif`), `rootStep?` (the first rule of the list that applies), `step?` (innermost-first: an argument
if one can be rewritten, the root otherwise), `normalise`, `convDec`. Two statements per layer,
soundness and *nothing is missed*: `step?_sound` and `step?_eq_none : step? R t = none →
Normal R.toRules t`. The second is why innermost-first is the right order — it leaves the recursion
in exactly the situation `exists_rule_of_not_normal` inverts, the lemma the two `Context` rules are
read from. Then `normalise_normalFormOf` and the oracle itself:
`conv_iff_normalise_eq (hsub) (hconf) : Conv R.toRules u v ↔ normalise R hsub u = normalise R hsub v`.

**The normaliser is total, by well-founded recursion on `prop:term_theorie_st`'s measure.** Under the
subterm property every step lowers `μ`, the number of positions carrying a reducible subterm
(`mu_lt_of_step`), so `normalise R hsub t` recurses on `mu R.toRules t` and needs no fuel; the
property is a hypothesis of the function, a proof erased at run time, and `normalise.induct` is the
induction every statement about the function uses (`normalise_normalFormOf`, `normalise_ren`). The
hypothesis is exactly the chapter's: `def:theorie_st`'s class, decided on the input by
`subtermPropertyTest`, with `Terminating ℛ` following from it (`terminating_of_subtermProperty`).
Confluence is then what makes two normal forms a decision — `convDec` is a `Bool`, exact under
confluence (`convDec_eq_true`, `convDec_eq_false`). The normaliser was fuelled first (`normalise R
n t : Option`, with `exists_normalise` saying termination supplies the fuel and `normalise_mono`
that more does not change the answer), and on 16 October 2026 the fuel left it and, with it, the
resolvedness test, the search, the decision, the leaf search and the tool's two verdicts: nothing
in the development carries a fuel any more, and `Verdict` has two values.

`Preliminaires/ARS.lean` gained the one general fact these need, `eqvGen_of_reflTransGen`
(reduction is conversion), which `Interreduction.lean` had been carrying in a term-level copy.

### 2 · `Compute/Unify.lean` — the unifier — **done**
Martelli–Montanari on a list of equations with an accumulator, and the whole of `exists_mgu`'s
conclusion proved of it (`unify_spec`): a most general — hence idempotent — unifier, §4.1's two
conventions on its support and its images, finding 89's reading of its images' nodes, and the
symbols it may use. Plus the one statement `exists_mgu` has no room for: **`fail` is a proof that
there is no unifier** (`unify_fail`). The recursion is well-founded on §2.2's measure
(`unifyMeas`), so the unifier always answers and carries no fuel.

Four things worth not rediscovering.

* **The accumulator is kept reduced.** Eliminating a variable removes it from the equations that are
  left *and* from the images already recorded, so what the records denote needs no unfolding — which
  is what makes `Assoc.toSubst` of the answer idempotent, and §4.3's standard systems ask for that.
  The invariant is `Reduced`, with two halves that feed each other: a recorded variable occurs in no
  image, which is what idempotence needs, and in no remaining equation, which is what keeps the next
  elimination from picking a variable already recorded.
* **The outcome is two-valued.** `Answer` has `success` and `fail`, and `fail` is a proof that
  there is no unifier (`unify_fail`); there is no *out of fuel*, the recursion being well-founded.
* **Two of the four conventions are free.** `MguClosed` and the symbol clause are theorems about
  *every* most general unifier (`MguClosed.of_mgu`, `Mgu.eqnOccursOp_of_occurs`), already in the
  development; only `SuppIn` and `ImgIn` are properties of this algorithm, and both come from one
  invariant — no step invents a variable (`unify_vars`).
* **The dependent types are confined to two dispatches.** `varSide` finds a variable on one side of
  an equation and forgets which side (the solutions do not mind); `decomp` decomposes an equation
  between two applications, where identifying the head symbols is the file's one cast. With those
  split off, `unify` is a well-founded recursion on `unifyMeas` — the dependent `match _hv :
  varSide …` and `if _hmem : …` hand the decreasing proofs their hypotheses — with its equations
  (`unify_varSide`, `unify_decomp`, `unify_drop`, `unify_occurs`, `unify_elim`, `unify_clash`) and
  its induction principle (`unify_rec`) proved once and used by every lemma after.

The measure is §2.2's own — the number of distinct variables, then the total size, under
`Prod.Lex` (`unifyMeas`) — so the development's three measure lemmas (`card_eqnVars_lt_of_elim`,
`eqnVars_decompose_subset`, `eqnSize_decompose_lt`) are the decreasing proofs verbatim
(`unifyMeas_elim`, `unifyMeas_decomp`, `unifyMeas_drop`); only the bridge from `varSide` and
`decomp` to the shapes they are stated at is new. The unifier was fuelled first (`unifyT`,
`fuelOf`, `unify_mono`, with `exists_unify` saying some fuel answers), and on 15 October 2026 the
fuel left it and with it the whole enumeration layer — `constrainAt`, `projectOne`, `narrowOne`,
the two `Context` enumerators, `preSteps`, `mainSteps`, `preSat`, `discardTree`, `policyTree`,
`Lit`, `XStdEnum` and their coverings carry none, and the fuel-monotonicity block of
`Compute/Prune.lean` and the `∃ N, ∀ fuel ≥ N` bookkeeping of `Compute/Enum.lean` are gone. A
concrete bound would have been exponential — this is the textbook algorithm, whose output can be
exponentially larger than its input without sharing (`x₁ ≐ f(x₀,x₀), x₂ ≐ f(x₁,x₁), …`) — and
well-founded recursion needs none. Anything polynomial — §4.6's bounds, finding 120 — needs the dag
representation, not this.

### 3 · `Compute/Steps.lean` — ten enumerators — **eight done**
`stepCoalesce`, `stepImitate`, `stepProject`, `stepFail`, `stepDiscard`, `stepNarrowing`,
`stepConstrain`, `stepContext₁`, `stepContext₂`, `stepRelate`, each `XSystem → List XSystem` (or
`List (XSystem × Data)` where a later proof needs the datum). Two refinement statements per rule:
*soundness*, `Δ ∈ step Γ → XStep Γ (some Δ)` (or `XMainStep`), which is what the executable's
answers rest on; and *completeness up to renaming*, `XStep Γ (some Δ) → ∃ Δ′ ∈ step Γ, XRenEq V Δ Δ′`,
which is the branching proofs re-read as a list.

**The decomposition is shared, and done** (`Compute/Splits.lean`): every rule is stated at a system
written `Γ₁ ++ item :: Γ₂`, and `Coalesce` at one written that way twice, so `splits` lists the ways
and carries both directions. The completeness direction is the one proved by induction on the
*prefix* rather than on the list, and it is what makes an enumerator complete.

**`Coalesce` is done**, both directions and exactly (`stepCoalesce_sound`,
`stepCoalesce_complete`): the rule guesses nothing but the two positions, so the list is the pairs
of positions and completeness needs no renaming. One thing worth not rediscovering. Two `ded` items
can be coalesced only when their sorts *and* their values agree, and identifying them is a
transport — so the step is split in two: `coalesceOne?`, which takes the two variables already at one
sort and is therefore transport-free with usable equations, and `coalesceAt?`, which does the one
`dif` on the sigma `⟨τ, t⟩` and calls it through a `cast`. Keeping the tactic-built part down to a
single `cast` is what lets `simp [coalesceAt?]` prove the two equations the proofs go through; a
branch whose *body* is built by tactics does not reduce, which is the same lesson as
`Compute/Match.lean`'s.

Deciding a value's equality asks for `[Fintype ι]` beside the two `DecidableEq`s, since
`Val S α ι τ = ι → Term S α τ`; at `ι := Unit`, which is the chapter's setting and the tool's, that
is free.

**`Constrain` is done** — the first rule that unifies, and the one that shows the layer-2 interface
works. Of its nine premises, layer 2 supplies five (`Mgu` and §4.1's two conventions give `hunif`
through `isubst_diag_eq_iff`, `hsupp`, `hxs`, `hμvars`, and the reduced accumulator gives `hxsnd`
and the first half of `hμimg`, which is idempotence); **three are not about the unifier at all and
have to be tested** — that the variables it moves were not introduced by the system
(`hxsfresh`), that its images avoid what the system has resolved (`hμimg`'s second half), and that
it fixes what the system has resolved (`FoOk`) — and all three are decidable through layer 0's
finite twins, which is what those twins were for. The enumerator hands layer 2 a **single**
equation, there being one index.

*What completeness says here.* `Constrain` branches **on the nose**: `Mgu.eq_of_suppIn` makes the
unifier a function of the equation and of the list `xs` of records, both of that lemma's hypotheses
being premises of the rule. So at the list the enumerator records there is nothing to choose and
completeness is an equality (`constrainAt_complete`), not a covering. What the general statement
still owes is the *choice of list*: the rule also allows a longer `xs`, padded with records `x ↦ x`
for variables the unifier does not move, and the other orientation of a variable–variable equation,
which is a different unifier related by a renaming. The thesis' own notation `supp(σ)σ` says the
padding is not intended (finding 134 reads it that way) and §2.2's orientation convention pins the
orientation; the enumerator records exactly the support and fixes an orientation, so what is proved
is the rule at the thesis' intended datum. The covering statement for an arbitrary `xs` is
`XRenEq`-shaped and belongs with the other nine rules' coverings.

**Fresh names — done** (`Compute/Fresh.lean`). The rules invent fresh variables and §4.1 asks them
to avoid a reserved set — a condition the development currently *assumes* (one of the four
`exists_finite_cover_stdStar` takes). A `Fresh S α` class is the supply, `freshFam` mints a family
of pairwise distinct ones (the computable twin of `exists_fresh_family`, each minted against the set
grown by the ones before it), and the instance at `α τ := ℕ` is "one above the largest so far".
That **discharges the condition** rather than assuming it, the variables being a function of the
system. Making the procedure computable is therefore not only engineering: it pays off one of the
four open conditions.

*One thing the twin needed that the development did not have.* The test is freshness against
`var(Σ)`, and `xVarFinset` is **not** the finite twin of `xVars`: it is contained in it but does not
contain it, an equation's bound variables being ones the system introduces without occurring in
either side (`mem_xVars_of_mem_xVarFinset` is the only direction that holds). So
`Compute/Finsets.lean` gained `xVarsFinset` — the union of the values', the recipes' and the
introduced variables, each already finite — with the `↔` the tests need.

**`Imitate` is done** (soundness): the item's value must be a *public* application read diagonally,
its arguments become the values of as many new constraints at the same position, and the variables
that ask for them come from the supply. Two small bridges were needed: `XStep.imitate'`, the rule
read at a value given by an *equation* rather than matched against a pattern — the same
accommodation the development already makes for `Fail` (`XStep.fail'`), and for the same reason, a
system's item not being definitionally of the matched shape; and the diagonal reading of the value,
which is `val_eq_diag`. Completeness here is genuinely *up to renaming*, the rule allowing any
fresh family where the enumerator picks one, so it waits for the `XRenEq` statement the remaining
rules share.

**`Project` is done** (soundness), and with it the pattern for every rule that both unifies and
reads the system: three of its premises are about the recipe and the value rather than the unifier —
legality at the position, that the constraint's own variable does not occur in the recipe, and that
the value's variables are covered by what comes before — and all three are decidable, legality
because a term's symbols are a finite set with an `↔` to `Occurs`, so `Compute/Finsets.lean` gained
`decidablePubTerm` and `decidableXRecipeOpen`. The constraint's value has to be an **application**,
a constraint on a variable being pre-resolved; the enumerator needs that only as a guard, so it
tests it with a `Bool` (`isApp`) and the proof recovers the decomposition.

**`Fail` is done** (soundness), and it is the one rule whose premise is a claim about *all*
substitutions. What makes it decidable is layer 2's two-valued answer: `fail` is a proof that
there is no unifier. The other half of the argument is that a
rule imposes no obligation when a condition `Project` would need of it already fails, so the test at
one rule is a disjunction — it does not apply, or its term does not unify — and the test at a
constraint is that *every* rule of the system passes it. `Fail` answers `none`, so what it
enumerates is a **verdict**, and the test is a `Bool` throughout.

*And its test is sound but not complete, which is worth being precise about.* The rule's premise
quantifies over the substitutions `μ` that meet the **side conditions** `Project` would impose —
`FoOk`, the support inside the problem's variables, the images avoiding the support and what the
system has resolved, freshness against what the system introduces — so a constraint also fails when
a unifier *exists* but every such `μ` is inadmissible, and the test, which asks only whether a
unifier exists, does not see that. Two things keep the gap empty where the chapter works. `Fail`
asks the constraint's head to be **private**, and in a signature whose private symbols are all
*names* — constants, which is `Kinds.nm_arity` and the thesis' own setting — the value is a
constant, so the only unifiers are the empty one and one that sends a frame rule's *variable* to it;
and a frame rule whose value is a variable the system has resolved is what `XValsOk`, an invariant
the derivation carries, forbids. Strengthening the test to "no unifier, **or** the unifier it finds
breaks a side condition" would close the gap in general, and its soundness is finding 134's reading
of `supp(σ)σ` — that the record list is the support and not a padded one — which is the same reading
`Constrain`'s completeness already takes.

**With those four, `XStep` is covered**: `Coalesce`, `Imitate`, `Project`, `Fail` are the whole of
`tab:proc_rules1` as the development states it.

**`Discard` is done** (soundness), and with it the **priority phase**, which is `tab:proc_rules1` together
with `Discard` (`XPrioStep`). It is the one rule that guesses a *recipe*, so it is the one rule that
needs the deduction relation **searched** rather than tested — `Compute/Deduce.lean`. What makes the
search finite is the shape of `XDed`: its `app` rule applies a public symbol to recipes for the
arguments *of the value*, so the recursion is on the value's own term and the branching is over the
facts. Layer 0's note that `xFactsList` was not needed stands for every other rule — over a frame
deducibility is evaluation — and `Discard` is the exception. One general utility came with it,
`piList`, the product of a family of lists, since a recipe for an application is built from one
recipe per argument.

**And the search the other way round** (`Compute/Values.lean`): given a *recipe*, which values it
computes. `Discard` asks the first question, `prop:syst_resolus`(2)'s witness asks this one, and
they are different questions because this one has more than one answer — the frame may offer a rule
for one of the recipe's subterms, and taking that rule instead of evaluating the subterm gives
another value. That is exactly what `examples/handshake.txt` turns on: the equation it reports has
a first side whose evaluation is *reducible*, while the rule `Context-1` made available for one of
its subterms gives it a normal value, and `def:solutions_sce`(i) asks for a derivation and not an
evaluation. The recursion is `deduceTerm`'s and finite for the same reason; `piList` serves again.
`Tool/Equiv.lean` wraps it as `dedNormTest?`, the first value in normal form, and that is what lets
the S-equivalence verdict stop assuming anything about the witness it reports.

**`Relate` is done** (soundness), and it is the simplest rule of the ten: an environment rule and a
fresh variable of its sort, and the step appends the constraint that asks for that rule's value, the
equation between the two recipes, and the normality condition. Two premises, one of them the
freshness the supply gives.

**`Narrowing` is done** (soundness), and it is the rule with the most premises — sixteen, which
divide in three. Layer 2 supplies the five about the unifier, as at `Constrain`. Six are finite
checks on the system — that no normality condition already contains the redex, that neither the
redex's nor the rule's variables are resolved, that the redex's variables are ones the frame and the
constraints mention, and the three the records need — and layer 0's twins decide them. The remaining
five are about the **rule**, and they are what the renaming and the node list are for: the left side
is not a variable (`isApp`), the right side's variables are the left's, the rule's variables are
fresh for the system (`ruleRen_fresh`), the rule belongs to `renClosure R` (`mem_renClosure_subst`
at a fresh renaming), and the redex is a node of the system (`mem_xStList`).

Two pieces came with it. **The replacement** (`Compute/Narrow.lean`): the rule replaces a redex
`t₀ = f(t₁,…,tₙ)` by a rule's right-hand side throughout the system, which the development states as
a relation (`XItem.Narrows` over `SynReplaces`), and the replacement being *syntactic* — `Conv ∅` is
equality — it runs as a function. The sort is the one subtlety: a term matches only if its sort is
the head symbol's result sort, so the test is an equality of `STerm`s and the target comes back
through a cast, kept in one place (`targetAt?`, whose two spec lemmas are all the proofs use). And
**the fresh renaming of a rule** (`Compute/Fresh.lean`): `freshRenList` is the renaming as data — an
`Assoc` whose images are fresh variables — with the two facts the rules need, that it is a renaming
(`IsRen`, which is all `mem_renClosure_subst` asks) and that it sends the rule's variables outside
the system's. Injectivity is not asked for anywhere.

*One thing worth not rediscovering.* **`Finset.toList` is noncomputable** — it picks a
representative of a quotient — so a finite reading is something an enumerator can *test* against but
never *iterate* over. `Narrowing` iterates twice, over the nodes of the system and over the
variables of a rule, so both readings had to be lists from the start (`Compute/Lists.lean`:
`Term.varList`, `Term.subtermsList`, `xStList`), with the finite twins kept for the tests.

### 3b · `Compute/Context.lean` — the heaviest two — **both are in**

The two `Context` rules read `def:decomp`'s decompositions and are, with twenty-odd premises each,
the heaviest of the ten by a wide margin. Both are enumerated and sound (`stepContext₂_sound`,
`stepContext₁_sound`), and the search takes them, so **all ten rules are enumerated** — the two
`Context` enumerators over every cut of the system, since the position a block goes at is data the
rule carries and not slack (finding 141).

What makes it fit in one file is that the rule branches on a choice **per hole**, so `piList`'s
`Fin n` shape is the wrong one: the product is taken along the list of holes instead, as a list of
*dependent* triples `⟨q, M, t⟩` (`choiceList`), which identifies the sort each `know` item carries
once, where the item is read (`knowList`), and never again. `rcp` and `tv` are then **lookups** in
that list (`rcpOf`, `tvOf`), and two of the premises hold by construction: a hole of `d.ls` finds
its chosen rule, so `hrules` is `know_rcpOf`; a hole of `d.ys ++ d.zs` finds nothing and takes the
fresh variable, so `hfresh` is `rcpOf_var`. The variables the block introduces are minted by a
**key-indexed** fresh family (`freshKeyList`, `Compute/Fresh.lean`), `freshFam`'s construction read
along a list of keys rather than along `Fin n`, against everything the rule asks them to avoid: the
system's variables, the unifier's own support, and the rule's variables at the holes.

Two of the premises are not decidable checks on the system and are worth naming.

* `hmgu` asks for a most general unifier of `tv q =? q` at **every** index, which is one problem in
  the chapter's setting (`Subsingleton ι`) and layer 2 answers it.
* `hμfix` is the **only conditional premise in the ten rules**: the unifier must fix the system's
  variables, but only *if* the `lᵢ` can be matched into the values the chosen rules compute. So the
  enumerator decides its hypothesis — one-sided matching decides exactly that (`matchEqns_isSome`,
  read contrapositively) — and asks for the conclusion only when the hypothesis holds.

`Context-1` adds three readings on top, and all three are **determined** rather than guessed:
`rcp'` is `rcp` at the `lᵢ` and the `yᵢ` and the sort's own constant `c_τ` at the `z_j` (which is
what makes the rule branch finitely, finding 132); `zc` closes the rule off at those variables; and
the reduct's position is a test — strictly inside one of the `lᵢ`.

**Both rules cut the system in two and put their block at the cut, and the enumerators take the
cuts at the ends of the arity zones** (`zoneCuts`, layer 6d). That costs nothing in soundness — the
rule allows any cut — and it is §4.5's own reading of the rule (`hzone`): a block at a zone's end
has no constraint of its own arity after it, so the `Coalesce` of the pre-resolution run that
follows keeps the system's constraint over the block's and the order the stopping condition reads
survives. The construction puts its block immediately before the constraint it works at; it is
moved to the zone's end with everything it proves of its target — the levels, the solution, the
measure, the stratification bundle (`XContext₂Prem.move`, `Procedure/ContextMove.lean`) — so the
covering is at the cut the enumerator takes. One cut per arity zone rather than one per position is
also what keeps the search usable, the two `Context` rules' enumeration being the expensive part of
every node.

And `Context-1` is what the protocol examples need. `examples/decrypt.txt` is the Dolev–Yao
decryption: the frame publishes a ciphertext and its key, the constraint asks for the plaintext,
and no rule of the frame has that value while the name's symbol is private — so neither `Project`
nor `Imitate` can meet the constraint and the attacker has to **learn to decrypt**. The tool
answers it, and the witness it prints is `X2 ↦ dec(w0,w1)`: the rule `Context-1` added to the frame,
used by `Project`, with the key's own constraint met by the frame's second parameter.

### 4 · `Compute/Search.lean` — the procedure — **both halves are done**
Two pieces, and both are in. (This heading read "the sound half is done" until 19 October 2026; the
completeness half was finished long before, `search_complete` and `exists_searchFirst_of_sol`, and
the "what is **not** done" list below is kept for the history of how it got there.)

**The stopping condition.** `def:syst_particuliers`'s `XResolved` has four clauses, and they divide as every
rule's premises do: two are finite checks on the list — the constraints' right-hand sides are
variables, pairwise disjoint in what they cover, and no equality constraint is left — and two are
the **oracles** of layer 1, the normality conditions being `step? = none` and the disequalities a
comparison of normal forms. Both oracles are total, so the verdict is a `Bool` (`resolvedTest`),
exact under confluence: `resolved_of_test` and `test_of_resolved`.

**The search.** §4.4.3's standard derivation is a sequence of phases and `XStdStar` says what one
is: the priority rules run before the first main rule — from an initial system that is `Discard`
alone — and then each phase is a main rule on a pre-resolved system, the pre-resolution rules to
saturation, and `Discard` to the end. `stdReach` is that shape read as a list, and `search` asks
whether any system it collects is resolved. Soundness is `search_sound`: a positive answer exhibits
a standard derivation to a resolved system, which is the right-hand side of
`sol_iff_exists_resolved` — so by that biconditional the system it started from **is satisfiable**.

**And the search had to stop building before it looked.** `stdReach` *builds* the systems a standard
derivation reaches and `search` scans the list afterwards, so a problem whose answer sits on the
first branch paid for every other branch too — Lean's lists being strict, and the expensive part
being the two `Context` rules' enumeration at every node. `stdFind?` is the same recursion with the
test threaded through (`discardFind?`, `phaseFind?`, and the level-by-level `stdFind?`), tied back to
`stdReach` by a membership lemma so that `searchFirst?_sound` is the old proof with one step more.
The saving is the last level, which is never expanded when an earlier one answers: it took
`examples/decrypt.txt` from **fifteen seconds to one**, and it took the S-equivalence question at a
pair of frames the attacker can take apart (`examples/equiv-decrypt.txt`) from *not finishing in
three minutes* to one second.

What the search does **not** do is prune with `Fail`, and that is finding 138 rather than an
omission. It did: `phaseReach` tested `stepFail` beside pre-resolvedness where a phase starts. The
test was dead code — `Fail` asks a constraint's right-hand side to be an application with a private
head and pre-resolvedness asks every right-hand side to be a variable, so a pre-resolved system has
saturated the rule along with the other three
(`Compute.stepFail_eq_false_of_preResolved`). Removing it prunes exactly as much and **drops an
obligation from the completeness statement** — that the pruning discard nothing a derivation passes
through, which wanted a *strong* solution at each phase boundary while the criterion's backward half
produces only a weak one. The one place `Fail` could prune is inside the pre-resolution run, where a
system is not pre-resolved; that prune is sound and its completeness is what the strong solution
would be needed for.

What is **not** done, and why.

* **Completeness.** All ten rules are now enumerated and **all ten coverings are theorems** — the
  count below stopped at seven and was not raised as the last three landed; what follows is the
  taxonomy of the first seven, which is still the right way to read them.
  The three groups:

  *Four are equalities, the rule inventing nothing.* `Coalesce` (`stepCoalesce_complete`),
  `Constrain` (`constrainAt_complete`) and `Project` (`projectOne_complete`,
  `stepProject_complete`) branch **on the nose**: an mgu is determined by its support and by its
  images avoiding it (`Mgu.eq_of_suppIn`, both of whose hypotheses are premises of those rules), so
  at the record list the enumerator itself makes there is nothing to choose. `Discard`
  (`discardAt_complete`, `stepDiscard_complete`) guesses a **recipe**, and what makes it an equality
  too is that the oracle offering the candidates is complete: `deduce_complete`, by induction on
  `XDed`, whose two cases — a fact of the system, or a public symbol applied to recipes for the
  arguments — are exactly the two the enumeration recursing on the *term* produces. The two
  remaining premises are the filter's own tests.

  *Two are coverings, the rule inventing names.* `Relate` (`stepRelate_complete`) invents one
  variable and `Imitate` (`stepImitate_complete`) a family; the enumerator mints them from the
  deterministic supply, and the two steps are the same step up to a renaming fixing the system's own
  variables. The renamings are `xRenEq_relate` and `xRenEq_imitate`, which were the **pairwise
  halves of the development's own finite covers**, extracted from inside them — so each cover is now
  that lemma applied once, and the enumerator's completeness is the same lemma at the supply.

  *And `Fail`'s is a theorem about the reading its test takes* (`failsAt_complete`,
  `stepFail_complete`): the rule's premise quantifies over the substitutions meeting `Project`'s
  side conditions and the test does not look at them, so what is proved is the premise read without
  them — if the head is private and every environment rule of the constraint's sort either fails a
  positional condition or has no unifier with it, the verdict fires. The paragraph on `Fail` above
  says where that gap is and why it is empty where the chapter works.

  *And the three that are left read a fresh copy of a **rule**, which needed a definition the
  development did not have.* `renClosure` is defined over `IsRen` — a substitution taking every
  variable to a variable, *not* necessarily injectively — so it contains copies that **collapse** two
  of a rule's variables, and a step at such a copy is not a renaming of the step at an injective copy
  but an **instance** of it: no covering can hold over that set. The thesis' rules read a "règle
  fraîche issue de `ℛ`", one fresh variable per variable, and **that closure is now defined**
  (`renClosureInj`), with everything the development needs of it:

  * it rewrites exactly as the rules do (`step_renClosureInj_iff`, since a collapsed copy's step is
    one of the rule's and the identity is injective), so normality, termination, confluence,
    convergence and `=ᴱ` transfer as they did;
  * every condition on the rules restricts to it (`occurs_of_mem_renClosureInj`,
    `conv_of_mem_renClosureInj`, `subtermProperty_renClosureInj`, `lhs_ne_var_renClosureInj`);
  * §4.1's **freshness convention** holds over it (`xRulesFresh_renClosureInj`) — and all that
    needed was to notice that the renaming the convention is built from is injective on the rule's
    variables: `exists_fresh_ren` mints each image against the ones already chosen, so they are
    pairwise distinct, which its statement never said;
  * so the completeness construction runs there (`exists_resolved_of_initial_renClosureInj`) and
    **the criterion holds over it in both directions** (`sol_iff_exists_resolved_renClosureInj`);
  * and the enumerators' soundness is now stated over it, their copies being injective
    (`injOnVars_ruleRen`, over `freshRenList_injOn`).

  So soundness and completeness now speak of the same rule set, and the three remaining coverings
  are statable. What they still need is the renaming transport: a step at one injective copy is a
  step at another under the renaming between the two copies (`Mgu.ren`, `xMainStep_narrowing_ren`
  and the `Context` replays are the machinery), and the two unifiers agree at the record list the
  enumerator makes, which is `Mgu.eq_of_suppIn` read as `Constrain`'s completeness reads it —
  two *reduced* mgus of one problem can still differ by the orientation of a variable-variable
  equation, so the datum has to be the intended one (finding 134).

  **And the assembly is proved** (`Compute/Complete.lean`): a standard derivation is enumerated at
  its own number of phases and a depth its runs fit in (`stdReach_complete`), and with the verdict's
  test complete at a resolved system (`test_of_resolved`) the search answers
  (`search_complete`) — so the search's completeness **is** that the derivation be one the
  enumerators make (`XStdEnum`), and one named thing besides. The induction carries a renaming, which composes because the rules replay under
  one (`xStep_ren`, `xMainStep_ren`), pre-resolvedness survives one (`xPreResolved_ren`) and the
  tests are complete at a system satisfying them (`test_of_preResolved`); the two runs are the
  opening `Discard` chain, enumerated on the nose, and the pre-resolution chain, enumerated up to a
  renaming. The one thing besides is, for a negative answer to mean *unsatisfiable*, §4.5's
  termination at a computable measure.

  Two others stood here and are gone, one deleted and one proved. The pruning's `Fail` condition was
  **dead code** where the search made it (finding 138). And the **fuel** is gone altogether: the
  oracle commutes with an invertible renaming of the variables step for step (`step?_ren`,
  `normalise_ren`, `convDec_ren`), so the test passes at the renamed copy the search reaches exactly
  when it passes at the derivation's endpoint (`resolvedTest_ren`), and `depth` and `phases` are the
  only bounds left. That costs one condition on `ℛ` the thesis never states, a right side mentioning no
  variable its left side does not — which `Terminating ℛ` already gives and a tool can check
  (finding 139).

  **And the obligation is at the derivation and not at every step the rules allow, because the
  latter is false (finding 140).** A rule that unifies records the variables its unifier moves as a
  *list*; the rule pins the list's elements — §4.1's convention that the unifier's images avoid its
  support forces them to be exactly the support — but not its order, the enumerator makes one, and
  two orders are not renamings of one another as soon as two records carry distinct closed images.
  So `MainCovering` and `PreCovering`, which quantified over every step, were **false**, and the
  coverings are now carried one per step by `XPreEnum` and `XStdEnum`. What the chain ends at is
  that a standard derivation to a resolved system can be replaced by one the enumerators make.

  **All ten rules are now accounted for in exactly that currency.** Three keep no record list and
  have their covering outright — `preCovered_coalesce`, `preCovered_imitate`, `mainCovered_relate`.
  Two unify and have theirs at the record list the enumerator's own unifier makes, finding 140 read
  as a hypothesis — `mainCovered_constrain`, `preCovered_project`; for those the renamed reading is
  the same reading because the unifier is **equivariant** (`unify_ren`: the same branches, the same
  failure, the same records in the same order). Three read a fresh copy of a *rewrite rule* —
  `mainCovered_narrow`, `mainCovered_context₂`, `mainCovered_context₁` — and there the derivation
  picks a copy while the enumerator mints another, so the covering goes through the renaming
  **between the copies** (`exists_renInv_copies`), which fixes the system and therefore composes
  with the one the induction carries. The two `Context` rules add a third renaming, between the two
  families of names their block binds (`exists_renInv_match` at the holes), and it carries only the
  block (`block₂_ren_of_fix`, `block₁_ren_of_fix`) — the premises not mentioning the family, a block
  resolving nothing. `Discard` is enumerated on the nose and is not a covering at all, being a
  priority rule, and `Fail` never fires where the search branches.

  **What the coverings are read at** — finding 140's kind, not the rules' — is **two** choices the
  rules leave free and an enumerator fixes: the **record list** every rule that unifies keeps, and
  the **order** in which a decomposition lists each group of holes. Both are the thesis' sets read
  as lists, and they are exactly what `XStdEnum` carries beyond the per-rule content.

  A third stood here, the **cut** a `Context` block goes at, and it is gone: the two `Context`
  enumerators now range over the cuts (`cuts`) instead of taking the thesis' `k = k₀`, and the two
  coverings are stated at an arbitrary `Γ₁ ++ Γ₂`. That was not slack — the construction puts the
  block immediately before the constraint the step is taken at, and the arity bound the phase after
  it is read on fails at the end of the system (finding 141).

  **And the construction is being re-run at those two choices**, which is what `Compute/Enum.lean`
  is. §4.4's cases read their unifier at an abstract `exists_mgu`; the computable twin is
  `exists_unify_of_isubst_eq`, which answers with §2.2's algorithm's own records — the same support,
  the same order, the same orientation. `Constrain`'s case and `Narrowing`'s are split at their
  choices (`exists_constrain_of_unifier`, `exists_narrowing_of_unifier`) and re-run
  (`exists_constrain_covered_of_not_resolved`, `exists_narrowing_covered_of_redex`); `Relate`'s
  needs nothing, inventing no list.

  For the two `Context` rules both choices are discharged too, and their case is assembled
  (`exists_context_step_covered`). The unifier is `exists_unify_context_fix`, the list version of
  the bridge (`exists_unify_of_isubst_eqs`) read at the matching problem, and it carries `hμfix`
  besides — the premise only those two rules have, which holds of §2.2's answer exactly because the
  problem is oriented with the rule's side on the left (`unify_dom_notMem_of_match`,
  `toSubst_eq_var_of_match`, finding 142). The hole order is `exists_context_data_canon`, §4.4's
  data lemma read at `Decomp.canon`. Three moves made the case consume them: it was split at the
  data §4.4 hands over (`exists_context_step_of_data`), the rules' premises were named
  (`XContext₂Prem`, `XContext₁Prem`), and the case was parametrised over the unifier it records and
  over what it reports of the datum — so the chapter's own statements keep naming no algorithm.

  **So all five of `lem:comp_prio`'s main steps are now covered at the enumerators' data**, and so
  is the pre-resolution side's one rule that unifies (`exists_project_covered`, over
  `project_data_of_unifier`) — every one of the six rules that unify records §2.2's own answer.

  **And so is the pre-resolution run between two main steps.** What a step reports travels through
  the whole dispatch as one bundle (`PreCovSpec`): the chapter's own callers pass the trivial
  reading (`preCovSpec_trivial`), so §4.4's statements are unchanged, and `preCovSpec_enum` is the
  bundle at the enumerators' data — `Coalesce` needs only the two names being distinct, `Imitate`
  the family it mints being fresh and injective, `Project` the unifier §2.2 computes, and `Discard`
  is enumerated on the nose.

  **And the assembly is done.** §4.4's phase recursion is parametrised over what it reports exactly
  as the pre-resolution lemmas are: the eight parameters the five cases share travel as one bundle
  (`XStdSpec`), the chapter's own callers pass `xStdSpec_trivial` so §4.4's statements are
  unchanged, and `xStdSpec_enum` is the bundle at the enumerators' data. The one case a bundle
  cannot carry is the two `Context` rules — their choices are made at a decomposition the caller
  lists — so that branch is a hypothesis of `exists_phase_of_cases_cov` and
  `exists_resolved_of_cases_cov`, discharged by `xContextPhase_covered` over
  `exists_context_step_covered`. The conclusion is `exists_resolved_enum`: **an initial system with
  a solution admits a resolved system reachable from it by a standard derivation the enumerators
  make** (`XStdEnum`). `henum` is gone.

  What is left of completeness is the bound on a standard derivation's *length* — what makes
  `depth` and `phases` **functions of the input** rather than the existentials `search_complete`
  reports. Finding 120's size bound was the half of it that was blocked and is now proved, at the
  procedure's own derivations (layer 8); what it does not give is the count of phases, which asks
  besides that every component of §4.5's measure be bounded along the derivation — the size bounds
  `narr`, `c` and `ℓ`, the frame and the unresolved variables are read along the way, `qadd` and
  `sar` are not yet — and then counts a strictly decreasing sequence of `ℕ⁷` inside a box. So for
  **this** search `false` means *not found*, never *unsatisfiable*, and what is proved stays
  `Satisfiable → ∃ depth phases, search depth phases … = true`. The decision does not wait on it:
  layer 6's `decideFrom` recurses on the measure itself rather than on bounds, so its `unsat` is a
  theorem about the problem (`Tool.not_sol_of_decideTool_unsat`), and a length bound would only
  turn the bounded search into a second route to the same verdict.
* **The `Fail` verdict.** `Fail` answers `none`, so it is a verdict rather than a step, and the
  search does not use it yet: a system where `stepFail` fires has no solution, which is the one
  negative answer available before completeness.
* **A proved-total version**, recursing on `measT` rather than on a depth parameter, still waits on a
  computable measure (the components are `Set.ncard`s; `Finset.card` twins would do it).

### 5 · `Tool/` — the executable — **it runs**
`lake exe decide-constraints <file>`, or with the problem on standard input. Thirteen files now,
four of them at the start: the parser, the printer and the verdict, §4.1.1's construction as data,
the encoding of the thesis' own system — and the pins, which run seven of the fifteen examples of
`examples/` at compile time.

**The signature is one fixed value**, and it is *not* §3.6's handshake one — nor, since finding 185,
any *fixed set of function symbols*: `Op.user name ar pub` is a constructor, so the input's `fun`
lines pick the symbols out of this one signature and nothing about it depends on the input. What
follows is why the signature is not §3.6's, which is the part that
has not changed. §3.1.1 makes a standing
assumption the rest of the specification never uses and that §4.1 **spends**: infinitely many free
public constants of each sort, out of which `prop:syst_resolus`(1) builds a resolved system's solution.
The handshake signature does not have them — its public symbols are `enc`, `dec`, `f` and the
channel, of which only the channel is a constant — so at that signature "resolved" does not mean
"satisfiable", and a tool whose verdict is about satisfiability needs another. `Tool/Sig.lean` is
that: whatever the input declares together with a countable supply of public constants, and the
assumption is a **theorem** there (`freeConstsInfinite_sig`), given only that the input's rules do
not mention those constants — which `noPcTest` now decides
(finding 184). The one general fact it needed is that a symbol a theory does not
mention is free for it (`freeSyn_of_not_occurs`), which is what the thesis means every time it says
"constante libre" and which the development did not have.

**What the input describes is the thesis' own system**, and that is what makes the verdict a
statement about the question rather than about the program. A file is `Σ = Φ; 𝒞` — a frame
(`pub w <value>`), some constraints (`ded x`), equalities and disequalities — which are chapter 3's
four items; the procedure runs on the **encoding** `ofCSystemW W Σ`, and the tool chooses `W`, §4.1
asking only that the second-order names be fresh for the system and distinct. Both hold by
construction here: the name of `x` is `x` shifted above every index the system mentions
(`Wof`, `wfresh_Wof`), and the shift is one more than a multiple of three, so the printer writes
them `X…`. What the verdict then means is `sol_of_searchFirst`: **the system the user wrote has a
solution**, in chapter 3's sense, by `sol_of_resolved_stdStarW`. What that rests on is named there —
the rewrite rules' own conditions, which no tool can check, and `SysWF`, which is syntactic and
which `sysWFTest` decides.

**And the claim the other way round is proved too**, at the same signature and about the same
function: `exists_searchFirst_of_sol` says that if the system the user wrote has a solution then
`searchFirst?` *finds* a resolved system, at some depth and number of phases — and it now
rests on **nothing beyond the chapter's own hypotheses about `ℛ`**. The derivation `prop:completude`
builds is one the enumerators make (`exists_resolved_enum`), so every choice the ten rules leave
free is settled the enumeration's way: the record list each of the six rules that unify keeps is
§2.2's own answer (finding 140), the decomposition the two `Context` rules read is the one
`decompList` lists, and the cut their block goes at is one of `cuts` (finding 141). There is no
fuel: the resolved endpoint passes the test outright (`test_of_resolved`). Getting there needed the
bridge soundness already crosses, read the other way — `stdReach` is what the statements are about and `stdFind?` is
what runs, so each `Find` function returning `none` has to say that nothing it reached passes the
test (`discardFind?_eq_none`, `phaseFind?_eq_none`, `stdFind?_eq_none`, composing into
`searchFirst?_isSome`).

*And one verdict disappeared, which is a fact about the question and not about the code.* A
chapter-3 constraint is `X ▷? x`: it asks for a **variable**. So `Fail`'s premise — a private head
with no rule meeting it — cannot hold at the system the question is about; it becomes available only
once `Constrain` has instantiated a constraint's value, and there one failing branch is not an
answer about the problem until the search is complete. So the tool's verdicts are two:
*satisfiable*, with the solution printed, and *not found*. Nor is `Fail` a **pruning** rule, which
is where this development first put it — see finding 138: the search's one chance to prune is where
a phase starts, and a system there is pre-resolved, which already rules the rule out. It stays
enumerated, sound, and unconsulted.

**And the input describes its symbols too** (19 October 2026, `PLAN-CH4.md`'s finding 185). This
paragraph used to say that a signature parser would make the `Signature` value depend on the input,
and every instance the procedure needs (`Kinds`, the decidability of being public, the fresh
supply) with it, which is engineering with no proof content. The first half is true and the second
is the wrong conclusion: what the procedure asks of a symbol is that its publicity be **decidable**
(`headNotPub`), never that the public symbols be **enumerable** — nothing in `Compute/` or
`Procedure/` ranges over `S.Op` — so the signature need not be small, only large enough to hold
whatever the input declares. `Op` already was, `nm` and `pc` making it infinite. So `Op.user name ar
pub` replaces the three fixed function symbols, `sig` stays one value, and a `fun` line is read by
the *parser* into the symbols it builds terms with: ProVerif's `fun f(t,u): v.` with the sorts read
for shape only (there is one sort), the short `fun f/2`, and `[private]` as ProVerif means it.
**Nothing is predeclared**, §3.6's `enc`, `dec` and `f` included; the exceptions are the two
infinite supplies no declaration could write down — the names `nm`, whose infinitude
`Kinds.nm_infinite` asks for, and the free public constants `pc` of §3.1.1's standing assumption,
which is why the tool's signature is not §3.6's at all. So an undeclared symbol is an error, which
at a tool that reads any signature is the right default: it is more likely a typo than an
intention.

One thing the format gets right that a writer would get wrong. §4.1 asks the three kinds of
variable — a value's `x`, a constraint's `X`, a parameter `w` — to be **disjoint**, and the
development has one supply with a marking on it; so the parser packs the three namings into the
residues of 3 rather than leaving the writer to keep them apart. The printer inverts that, and a
variable a *rule* invented comes out with whichever letter its index falls under.

**Three verdicts, and the third is about the search, not the problem.**

* *satisfiable*, with the resolved system **and a solution** printed: the system the file describes
  has a solution in chapter 3's sense (`sol_of_searchFirst`, over `sol_of_resolved_stdStarW`), the
  search having exhibited a standard derivation from its encoding to a resolved system —
  **conditionally on the chapter's hypotheses about the rules**, which no tool can check: `ℛ`
  convergent and terminating, `ℛ` and `E` agreeing, the subterm property. §3.1.1's assumption is not
  among them, being a theorem at this signature; nor is `SysWF`, which `sysWFTest` decides.
* *not found*: no resolved system within the bounds. All ten rules are enumerated, but a covering
  per rule and the bound on a derivation's length are open, so this says nothing about the problem.

There is no third: `Fail` asks for a constraint whose head is private, and a chapter-3 constraint
asks for a *variable*, so the rule cannot fire at the system the question is about — nor, by
finding 138, anywhere the search branches.

One example comes with the constants: `examples/freeconst.txt` asks for `p7` and is answered by
`Imitate` alone at a nullary public symbol, with no rule of the frame at all — the attacker builds a
public constant itself, which is exactly what makes `prop:syst_resolus`(1)'s construction work.

**Two of the thesis' own worked examples come out of the tool, which is the best check there is
that the rules were read right.**

* `ex:decomp_sym` (procedure.tex:919) lists the decompositions of `dec(enc(x,y),y)`: two proper
  ones, `D₁ = dec(enc(w₁,w₂),w₂)` with `n = p = 0, q = 2` and `D₂ = dec(w₁,w₂)` with
  `n = p = 1, q = 0`. `decompList` produces exactly those, plus the bare hole the thesis crossed
  out — properness being a test the enumerators make rather than a condition on the enumeration
  (`Compute/Smoke.lean`'s last pin).
* The example at procedure.tex:1508 instantiates `Context-1` at that rule and its second
  decomposition, and writes out what the step adds: `Φ ∪ {dec(M₁,Y₁) ⊢ x₁}`,
  `Ψ ∪ {dec(M₁,Y₁) ⋈ dec(M₁,Y₁)}` — "équivalent à `Ψ`", the thesis notes — `𝒞 ∪ {Y₁ ⊢? y₁}` and
  `𝒩 ∪ {enc(x₁,y₁)}`. That is **line for line** what the tool prints on
  `examples/decrypt.txt`: `know dec(w0,w1) ▷ n1`, `eqn ∀0. dec(w0,w1) ⋈ dec(w0,w1)`, the constraint
  for the key met by `Project`, and `norm enc(n1,n2) ∈ 𝒩`.

**And the twelfth is the thesis' own attack.** `examples/guessing.txt` is the dictionary attack on
Handshake as `ex:handshake_guessing` states it: after one session the attacker has seen
`m₁ = {N}_k` and `m₂ = {f(N)}_k`, and the question is whether the frame with `k` published is
S-equivalent to the frame with a fresh name instead. It is not, and the thesis quotes the known
test, `f(dec(m₁,x)) = dec(m₂,x)`. **The tool finds that test**, printed in the `enc`-oriented form
`enc(f(dec(w0,w2)),w2) ⋈ w1` — the same equation read through `E₀`'s second equation — in
thirty-nine seconds, using `Context-1` twice (once per decryption), `Imitate` for the `f` and the
re-encryption, `Project` for the key and `Discard` to record it.

*And it says something about the example.* With only `dec(enc(x,y),y) → x` — the usual
subterm-convergent presentation of symmetric encryption — the tool finds a **simpler**
distinguisher, `enc(dec(w0,w2),w2) ⋈ w0`, which uses the challenge and the key and never looks at
the reply: re-encrypting a decryption gives the ciphertext back exactly when the key is right. So it
is `E₀`'s *second* equation that makes that test vacuous, and therefore the second equation that
forces the attacker to use the protocol's reply at all. The thesis gives `E₀` both equations
(specification.tex:24) and never remarks on this; the attack it quotes is the one for the theory it
has.

**And the eleventh is §3.6's own protocol.** `examples/handshake.txt` asks S-equivalence at the two
frames the handshake leaves behind: a challenge `enc(n1,n2)`, a reply, and the key — the reply being
the protocol's `enc(f(n1),n2)` in one frame and a random `enc(n3,n2)` in the other. The tool finds
the distinguisher, and it is the protocol's own check read as a test on the frame:

```
enc(f(dec(w0,w2)),w2) ⋈ w1
```

decrypt the challenge with the key, apply `f`, encrypt again, compare with the reply. It holds in
the first frame and fails in the second, and the procedure needs five of the ten rules to get there
— `Context-1` to make the decryption available, `Imitate` to build the encryption and the `f`,
`Project` to meet what they leave, `Constrain` and `Discard` to record it. Thirty-four seconds.
`examples/handshake-nokey.txt` is the same two frames **without** the key, which is the case the
protocol is designed for, and there the tool finds no distinguishing equation.

**The ninth example is the one the two improvements made possible.** `examples/equiv-decrypt.txt`
asks S-equivalence at two frames that each publish a ciphertext, its key and a name, the name being
the plaintext in the first and not in the second. The attacker's observation is not the decryption
but the **re-encryption**: `enc(w2,w1)` equals `w0` in the first frame and not in the second, which
is the equation the procedure collects — `Imitate` builds the encryption, `Project` meets its two
constraints out of the frame, and `Discard` records that what it built is already a rule of the
frame. The tool answers in a second.

**The sixth example is the one that needed the last rule.** `examples/decrypt.txt` is the Dolev–Yao
decryption, and the tool answers it with `X2 ↦ dec(w0,w1)` — the rule `Context-1` adds to the frame,
used by `Project`. It is not pinned at compile time: `#eval` interprets, and even at a
second compiled that is minutes interpreted.

What the examples show, which is the honest measure of how far the stack works:
`examples/project.txt` is answered by `Constrain` and then `Project`, printing the attacker's use of
the frame's own parameter; `examples/constrain.txt` by one `Constrain` and two `Project`s;
`examples/freeconst.txt` by `Imitate` alone at a public constant; and `examples/imitate.txt` by
`Constrain`, `Imitate` and two `Project`s, printing the recipe that builds the encryption out of
the two parameters. Those four verdicts exercise the parser, the encoding, the enumerators, the
unifier, the equality oracle, the phase structure and §4.1.1's construction at once, which is why
they are the pinned ones.

**And the solution is printed with it.** The resolved system is the derivation's endpoint; the
*witness* is the assignment `prop:syst_resolus`(1) builds out of it, and `Tool/canonSol` is that
assignment as data, with `canonSol_spec` — `xSatBy_canonFrom` at this signature — saying it solves
the system. The three conditions the construction asks of the system are the **separation of the
two kinds** read where it needs them, and the tool *decides* them rather than assuming them
(`kindsTest`): on the variables the values mention the pairing is the identity, on the second-order
ones it inverts, and each constraint's own variable is paired with the variable it deduces. Which
of the three kinds a variable is, is likewise decided and not read off its name — a rule invents
variables, and the name the printer gives them need not match their kind, which is visible in
`examples/imitate.txt`, where the two recipes `Imitate` left are answered at variables named `w2`
and `x3`.

### 5b · `Tool/Equiv.lean` — the second question — **it answers; superseded by layer 7**

A file with **two** systems, separated by a line of dashes, asks S-equivalence instead of
satisfiability. The question is `prop:syst_resolus`(2)'s: a standard derivation from `Σ` collects a set
`Ψ` of visible equations between recipes — equations that hold in `Σ`'s own frame — and inclusion
fails exactly when one of them **fails in `Σ'`'s**. So the mode runs the search on `Σ`, closes each
equation off with the canonical solution (which keeps a parameter and gives everything else a public
constant, so what is left is a recipe over the other frame's own parameters), evaluates both sides
there (`xEval`) and compares normal forms.

What it answers positively is the half that carries a **witness**: *here is a pair of recipes that
compute the same value in `Σ` and different values in `Σ'`*, which is a refutation of inclusion by
`exists_xSol_not_sol_of_eqn`, the criterion's forward half and proved. The equation's *failing*
side is the mode's own business and is the oracle's (`equivTest?_sound`); its *holding* side is
`prop:syst_resolus`(1)'s, the canonical solution satisfying every item of a resolved system, equations
included.

**Two things the first attempt got wrong, and both are facts about the criterion rather than about
the code.** `searchFind?` returns the *first* resolved system on the list, and a system with no
constraints is resolved as it stands — so on a pair of frames it returned the input and the mode saw
no equations at all. `Discard` and `Relate` are the rules that *collect* the equations, so the
collection has to run over every system the search reaches, not over the first resolved one (any of
them will do: the criterion's forward half reads the equation off **a** system a standard
derivation reaches).
And the **test** §4.6 appends is not decoration: it is what gives the procedure anything to do at a
pair of frames. So the mode appends it, and what it appends really is `def:syst_particuliers`'s form (a) —
`xStdA_withTest`, over the fresh supply, which gives the four names pairwise distinct and outside
the system's variables in one step, and those are exactly the conditions
`prop:syst_resolus`(2) asks of the test pair.

With both, `examples/equiv.txt` — one frame publishing a name twice, the other publishing two —
answers *not included*, witnessed by `w0 ⋈ w1`, which evaluates to `n1 ≠ n2` in the second frame.
That is static equivalence's textbook distinction, decided; and `examples/equiv-same.txt`, where
both frames publish one name twice, finds no distinguishing equation.

**The bridge from the printed witness to the criterion's conclusion is built.**
`exists_xSol_not_sol_of_equivFind` instantiates the forward half at what `equivFind?` computes and
discharges fifteen of its sixteen hypotheses from the construction of the question: the test pair's
freshness from `testFo` and `Wof`'s shift, the solution from `canonSol_spec_encodedTest`, form (c)
at the reached system from `xStdC_of_equivFind?` — the preservation the thesis states and the
development now proves (`XStandard.stdStar`) — and the oracle's answer with the equation's binders
already closed. The sixteenth is the recipe the witness puts on the `λ` side, and
`exists_xSol_not_sol_of_equivFind_of_tests` closes it on any run where two decided tests answer
yes: that the frame derives the recipe to a value in normal form (`dedNormTest?`, sound **and**
complete) and that it is a recipe (`recipeTest`). Where the recipe has to be legal is no longer
assumed or decided but proved (`xStdArity_of_stdStar_encodedTest`). On every example, both
handshakes included, the two decisions come out yes.

**Nothing is owed at this layer, because the layer is superseded.** It used to read "still owed:
the **backward** half, where 'no equation of `Ψ` refutes' is inclusion only through
`sol_of_canonical_sol`, three of whose hypotheses are still the thesis' own assumptions", and that
is true of `equivFind?` — but no verdict consults `equivFind?` any more. Layer 7 takes the other
route, where the backward half is *proved* and its conditions discharged (`sol_csRead_of_test`,
`sol_of_includeTest`), which is why `sEquiv_of_decideEquiv` answers outright — and, since
findings 194–196, asks only `confluenceTest`, every hypothesis on `ℛ` being a
test; `Tool/Main.lean` imports `Tool/Equiv.lean` and calls nothing from it.

The **file** stays, and is load-bearing, because it holds two different things. Its test-pair
machinery — `testFo`, `withTestCS`, `testW`, `encodedTest`, `maxVar_mono`, `sysWF_withTestCS`,
`xStdArity_of_stdStar_encodedTest` — is what layer 7 builds the tool's fresh pair out of, and
`Tool/Include.lean` and `Tool/Refute.lean` use it throughout. What is superseded is the *mode*:
`equivFind?`, `refutes`, `equivTest?`, `dedNormTest?`, `recipeTest` and the
`exists_xSol_not_sol_of_equivFind*` family, which survive as statements — two of them pinned in
`Tool/Pins.lean`, for the hypothesis *count* that is their point — and in the manual, and which the
executable does not run.

### 6 · `Compute/Decide.lean` — the decision — **built and total; the added rule's discardability proved (6e)**

**What is missing, in one sentence.** `search` recurses on `depth` and `phases`, so its negative
answer means *not found within the bounds* and nothing about the problem. A decision needs a search
whose recursion is justified by §4.5's measure — which now drops along a phase whose step is over
`renClosureInj ℛ` with the measure read at `ℛ` (`measT_lt_of_phase_renClosureInj`, finding 144)
— and the measure drops only under conventions the enumerators do not yet guarantee. Each of them
is a piece of work, listed here in the order they are to be built, with what each costs and what
it is for.

**The verdict is two-valued**: `found Λ | unsat`. It was three-valued first — the oracle ran on a
fuel no tool can bound, a normalisation under a terminating `ℛ` having a length but not a computable
one, so the test could run dry and the search had to say so (`outOfFuel`) — until the normaliser
became a well-founded recursion on `prop:term_theorie_st`'s measure under the subterm property (layer 1),
the unifier already being one on §2.2's (layer 2). The two theorems are then `found → Sol`
(soundness, in hand) and `unsat → ¬ Sol` (the new one), and completeness is `Sol → ≠ unsat`
(from `exists_resolved_enum`).

**6a · The stopping condition, decided (`Compute/SubsumeTest.lean`) — done.** `hstop` is spent at exactly
two systems per phase, read off the per-rule lemmas: the pre-resolved system `Δ` the pre-run ends at
(`measT_lt_relate`, `measT_lt_context₂`), and at `Context-1` the target `Δ''` of the `Discard` that
removes the added rule (`measT_lt_context₁`). So the search prunes a phase by testing `XSubsumes Γ`
at those two, not at every priority-reachable system — `XStdTermPhase`'s `∀ Ξ, XPrioStar Θ Ξ → …`
is stronger than what the drop needs, and the search's own phase relation will carry the weak form.
The test must be **sound and complete**: completeness (`test = false → ¬ XSubsumes`) is what the
termination proof spends, soundness (`test = true → XSubsumes`) what search-completeness spends.
`XSubsumes Γ Γ'` asks for a bijective renaming under which the **non-slack lists are equal**, so the
renaming is pinned positionally on their variables; what is left free is the variables that occur
only in slack items — recorded variables and equations' binders — and those are matched by
backtracking against `Γ'`'s slack items. The shape is `Compute/Match.lean`'s: a renaming
accumulator (variables to variables, kept injective), `matchTerm?`'s recursion with images forced
to be variables, items matched constructor by constructor, values at `default` under
`[Subsingleton ι]`. **Both directions are in** (`subsumesTest_iff`): soundness extends the
accumulator to a permutation by `exists_renInv_of_injOn_fix`, which asks no infinite supply, and
completeness follows the witnessing renaming through the matcher — through the backtracking too,
where the first candidate that succeeds need not be the witness's, so what is carried is that
*some* path succeeds rather than which. The test is exact, with no invariant assumed of the two
systems; the price is the backtracking over slack items, whose candidates are few in practice (a
record matches only a record with the same value).

**6b · Completeness survives the pruning, by `lem:comp_std` — done** (`Compute/Prune.lean`,
`Tool.not_sol_of_decideTool_unsat`). What the decision owes is `unsat → ¬ Sol`, and what was in
hand was `exists_resolved_enum`: a solution yields an
enumerated standard derivation `XStdEnum E R₀ Γ₀ Λ` to a resolved `Λ` — each main step and
each pre-resolution step covered by the enumerators *up to a renaming* (`MainCovered`,
`PreCovered`), the `Discard` runs literal. The search explores exactly those derivations, except
that it **prunes** a phase whose pre-resolved system `Δ` the phase's source `Γ` subsumes (and a
`Context-1` phase whose cut it subsumes, through clause (3), 6e). So the claim is: an enumerated
derivation to a resolved system can be replaced by one no phase of which is pruned. The plan,
after sizing the alternatives:

* *Not* the semantic route — an induction on the completeness construction's own measure
  `measOf` (`exists_phase_of_cases_cov`) with the solution carried along. The pruned case needs the
  measure to transfer along `XSubsumes`, and it does not: `rFun` counts the equations `Relate`
  still has to add, and the subsumed side may hold fewer equations. The route also needs
  `XPhaseOk` along `XSubsumes`, whose `nps` clause reads the normality conditions the subsumed side
  may lack.
* The **replay route**, the thesis' own (`prop:syst_equiv_sub` (6), `xReplays_xSubsumes`), at the
  level of the enumerators. Three pieces. (i) **Literal chains**: an `XStdEnum` derivation is
  carried along the renamings its coverings allow into one whose steps are *the enumerators'
  own* — `Θ ∈ mainSteps R₀ Γ`, `Δ ∈ preSteps Θ`, `Δ' ∈ stepDiscard Δ` — which is what
  `stdReach_complete` already does phase by phase; the chain is read front to back, as the search
  recurses, with the `Discard` run of a phase folded into the start of the next
  (`decideFrom` searches every end of `discardAll`). (ii) **Replay of a literal step under
  subsumption**, one lemma per enumerator: `XSubsumes Γ Δ → Θ ∈ stepX Δ → ∃ Θ⁺ ∈ stepX Γ,
  XSubsumes Θ⁺ Θ`. The content is that each enumerator reads the non-slack items — the split it
  fires at (`exists_split_cons_of_dropSlack`), the rules a `Context` step chooses
  (`choiceList`), the cuts (`zoneCuts`, levels being non-slack) — and that its guards are
  **monotone** in the slack items: a name is fresh for `Γ` if fresh for `Δ` (`xVars Γ ⊆ xVars Δ`
  up to the renaming), the records' variables to avoid are fewer, the unification problem is the
  same so `unify` answers the same (`unify_ren` for the renamed copy). `Narrowing` reads the
  normality conditions too (`xStList` runs over `measVals`, norms included), so its redex may sit in
  a slack item the subsumed side lacks; `xMainStep_narrowing_subN` shows the step still replays,
  and the enumerator lemma has to say the same. (iii) **The induction**: on the number of phases
  of the literal chain from the system a `Discard`-run end `Γ'` of the search's current `Δ`
  starts at — `C(Δ)`: for every `Γ' ∈ discardAll Δ` and every literal chain of `n` phases from
  `Γ'` to a resolved system, the join over `discardAll Δ` is not `unsat`. A pruned first phase
  `Γ' ⇒ Θ ⇒* Δ₁` has `XSubsumes Γ' Δ₁`; the chain's remainder — `Δ₁`'s `Discard` run to the next
  phase start and the `n − 1` phases after it — replays from `Γ'` by (ii), the replayed `Discard`
  run ending at a `Γ'' ∈ discardAll Δ` (`mem_discardAll_of_step`), and the resolved end transfers
  back along `XSubsumes` (`XSubsumes.good`); so the induction hypothesis at the same `Δ`, with
  `Γ''` for `Γ'` and `n − 1` phases, closes the case. The resolvedness test at the end answers
  `true` for a resolved system (`test_of_resolved`), which is not `unsat`.

That is how it was built, with three adjustments the building found. (i) The literal chain `Lit`
is read off `XStdEnum` at *any* renaming of its start (`exists_lit_of_xStdEnum`). (ii) The per-rule
replay is stated with
`XSubN` — subsumption with the renaming taken out — and concludes a *covering* rather than a
literal step: `XSubN Γ Δ → Θ ∈ stepX Δ → ∃ Θ', MainCovered R₀ Γ Θ' ∧ XSubN Θ' Θ`, the
covering theorems of `Compute/Complete.lean` read at the enumerator's own data transported along
the split (`XSubN.split_cons`, `XSubN.split_append`), its tests being freshness conditions that
only get easier at the poorer system; the renaming is then taken out by the covering's quantifier
(`xSubsumes_of_renEq_subN`, `mainSteps₄_subsumes`, `stepContext₁Data_subsumes`,
`preSteps_subsumes`). The two `Context` rules
replay through their premise bundles (`XContext₂Prem.subN`, `XContext₁Prem.subN`, mirroring
`xMainStep_context₁_subN` field by field) and the coverings `contextCov₂_of_prem`,
`contextCov₁_of_prem`, whose `ContextQ` the unifier's answer supplies
(`contextQ_of_unify`) and whose zone condition reads levels the slack does not
change (`nPars_xDropSlack`, `zone_of_dropSlack`); `Discard` is enumerated on the nose and needs no
covering (`xDiscardStep_subN`, `xDiscardStep_ren`). (iii) The resolved end passes the test
(`test_of_resolved`: a disequality the oracle settles negatively would be a convertible pair,
against `XResolved.neq`). The induction is `exists_ne_unsat_of_lit`, `decideSys_unsat` its reading at the start, and the
tool's `not_sol_of_decideTool_unsat` is the negative verdict's claim under the same hypotheses on
`ℛ` as `exists_searchFirst_of_sol`. The verdict `unsat` now prints **unsatisfiable**, and
`examples/unsat.txt` is pinned.

What this did not cover at first was the cut: a chain through a `Context-1` phase whose cut the
source subsumes reached the end, and the search stopped there. That is 6e's clause (3), since
imposed (see 6e): the derivations discard the rule at the cut first, so the chain passes through a
system the source subsumes and the stopping condition prunes it there too — the literal chain's
`Context-1` phases run through `policyAll` and the induction's list is closed under `Discard`
steps (`exists_ne_unsat_of_lit`, now over any such list).

**6c · The reservations — done.** `XResvd ℛ Z Ξ` at every system of a phase's two runs
(`XPhaseResvd`): no witness `Z q` and no variable of a rule of `ℛ` occurs in `Ξ`. The rules'
premises only say a fresh name is `∉ xVars Γ`, which cannot locate it, so this is the enumerators'
business — and simpler than the even/odd encoding first planned. A supply **avoids a set** `F`
when no name it mints is in it (`FreshAvoids`, `Compute/Fresh.lean`), and each enumerator puts in
its target only names of its source and minted ones (`Compute/Names.lean`: `stepX_names` for the
nine rules, over the item-level calculus of `XItem.allVars` under the two substitutions, the
replacement and the `Context` blocks, and over `unify_vars` for the unifier's domain and images —
`Coalesce`, `Constrain`, `Project` and `Discard` mint nothing at all). So a system clear of `F` has
every system the search reaches clear of it (`stdReach_avoids`), and with `xResvdSet ℛ Z ⊆ F`
every enumerated phase carries the convention (`xPhaseResvd_of_enum`), which is what 6f's
recursion hands the measure lemmas. At `α τ = ℕ` the supply is `freshNatAbove B`, one above the
largest name of the system and of a finite `B` of reserved numbers (`freshNatAbove_avoids`);
nothing is encoded. `B` is a block above the input's names holding the witnesses — `Z` may be
constant per sort, no statement asking it to be injective — and the variables of a renamed copy
`ℛ` of the input rules, which changes nothing: `renClosureInj (rulesRen ρ R₀) = renClosureInj R₀`
for an invertible `ρ` (`renClosureInj_rulesRen`), so the enumerators keep reading `R₀` while the
measure is read at `ℛ`. What 6f owes here is only the instance — `B`, `Z` and `ρ` chosen from the
input, `XAvoids F Γ₀` at the start.

**6d · `hzone`, finding 111's position — done.** The two `Context` rules' cuts are enumerated at
zone ends only (`zoneCuts`, the test `∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p` being
decidable), so every enumerated step carries `hzone`. No replay was needed: the construction's
step is moved to the zone end at the level of its **premise bundle** (`XContext₂Prem.move`,
`XContext₁Prem.move`), the target of the moved step being the old one with a `pub`-free block
moved past a `pub`-free stretch, and everything `exists_context_step_of_data` proves of its target
is invariant under that move — the levels (`parLevel_move_block`, `dedLevel_move_block`), the
solution (`xSatBy_move_block`), the stratified facts and the `Rfun*` emptiness (`rStar_move_block`),
the multiset measure (`tMulti_perm`) and `prop:total_strat_regles`'s bundle (`xTotStratBut_congr_of_levels`)
— so `exists_context_step_covered` hands the phase construction the moved step with the same
conclusions as before, and its covering by the restricted enumerator (`Procedure/ContextMove.lean`,
`Compute/Enum.lean`). The data lemma gained one covering per branch for it, each read inside its
own branch, so that the premise bundle the covering is built from is the step's own.

**6e · `Context-1`'s trio** (`hadded`, `hcut`, `hlen`) — **done: clause (3) imposed and spent, the
added rule's discardability proved, the verdict `stuck` gone.** What the measure lemma actually
spends turned out to be less than the
trio: `measT_lt_or_cut_context₁_renClosureInj` (`Procedure/NoUnif.lean`) concludes "the measure
drops, **or** the pre-resolved system the phase reaches carries a rule at the position the block
was inserted at and the source subsumes that system with the rule cut out" — no `Discard` step is
needed, the cut alone is tested, and it is the cut the search computes (`ruleCut`). `hadded` is
gone: the measure lemmas take the phase's `Discard` run as a run respecting clause (3) at the cut
(`XPolicyRun`, `hpol`) together with the rule at the cut being discardable once the first three
components have not moved (`hdisc`), and read every rule the phase ends with as an old rule's
image from the two (`exists_rules_context₁_of_policy`, `exists_rules_context₁_of_policy_noUnif`,
`exists_pull_context₁`), which is what `hadded` used to supply. The one obligation that was left,
`hdisc` — that the rule standing at the cut can be discarded in the branch where no component
dropped — is now a theorem (`exists_xDiscardable_context₁`, `Procedure/Discardable.lean`; its
reading at a phase, `exists_xDiscardable_of_context₁Prem`, `Procedure/DiscardPhase.lean`), proved
without §4.1's convention on the unifier. The search derives it
from `SearchInv` and the data (`context₁Data_disc`), the position test therefore never answers
`none` where the three components agree (`policyCut_eq_some_of_context₁Data`), and the verdict
`stuck` is gone from `Verdict`.

*First step taken: the readings are asked only where the measure spends them.* `hadded` and the
cut test enter the measure proof only in the branch where the **first component** has not moved
(the rule reading — then `know_of_context₁`, since replaced by `exists_pull_context₁` — is spent
in `XTermMain.nmatch` and `.nres`, both conditional on `narr` equality, and in the `qadd` and `sar`
branches of the cascade), so both hypotheses are now
conditional on `xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i` — through `xTermMain_context₁`,
`measT_lt_or_cut_context₁_renClosureInj` (whose right branch now carries the equality),
`measT_lt_context₁_cut_renClosureInj`, `XTermSide.context₁` and its renaming lemma (`xNarr_ren`)
— and the search computes that component (`Compute/NarrTest.lean`: `narrFinset`, `card_narrFinset`,
with `closedRedTest` deciding `ClosedRed` through `step?`): a `Context-1` phase whose first
component dropped is recursed into with nothing asked (`ctx₁End`). On `examples/decrypt.txt` this
is **not** yet enough, and a trace says why: at the first phase `narr` is `1` on both sides (the
constraint's own variable, `Constrain` firing only the next phase), the cut is subsumed and the
added rule survives — exactly the thesis' all-equal reading — while the component that drops is
the **third**, `ℓ`: `n1` was a secret and `dec(w0,w1)` makes it visible.

*Second step taken: the first three components.* The two readings are now conditional on `narr`,
`c` **and** `ℓ` being unmoved, which is the order the cascade reads them in: `XTermMainW`
(`Procedure/NoUnif.lean`) is `XTermMain` with its `nmatch` and `nres` fields taking `c` and `ℓ`
equality as premises — what the lexicographic cascade grants them, `measT_lt_or_eq_of_mainW`,
`measT_lt_or_of_mainW` — and the two `Context-1` main-step bounds produce it, the three big lemmas'
right branch carrying the three equalities, the corollaries, `XTermSide.context₁` and its renaming
lemma (`cCount_ren`, `xLevelSum_ren`) and the size clause (`ncard_xSt_le_of_phase_of_eq`,
`XTermRun.keep`) taking the `ℓ` equality the thesis' own statement has. And `ℓ` is computed
(`Compute/LevelTest.lean`): the secrets are `secrFinset`, the levels `levelTest` — a minimum over the
recipes `deduce` lists from `factListNorm`, all of them by `deduce_complete`, capped at `k₀ + 1` —
and `levelSumTest_eq` is the equality with `xLevelSum`; `ctx₁End` tests the three components at
once and recurses when one dropped. **`examples/decrypt.txt` is now answered by the decision
itself**, in a fraction of a second. What `stuck` then still covered is the branch where the three
components agree — a `Context-1` step that made no secret visible — which is where the thesis'
clause (3) is spent.

*Third step taken: clause (3) imposed.* The order is a relation on the `Discard` run of a
`Context-1` phase (`XPolicyRun`, `Procedure/Standard.lean`): at the cut `k` the step inserted its
block at, if the rule standing there has a non-variable recipe and `Discard` can remove it
(`XDiscardable`, the step's premises at a position), the run removes it first, by any recipe. That
is the thesis' "en priorité aux règles les plus récemment ajoutées" read at the one position the
measure lemma spends it, and the variable case is kept out because it is what `comp_discard`'s side
condition excludes — the block's rule has a non-variable recipe, so nothing is lost where the case
arises. The completeness side builds its runs in that order (`exists_step_discard`, any `Discard`
step keeping the solution; `exists_discarded_policy`, `exists_prioResolved_seq_policy`;
`exists_phase_of_context₁` with the covering indexed by the cut, `MainCovered₁`, and a second
constructor of the enumerated derivations, `XStdEnum.phaseCtx₁`, the four other rules going through
`MainCovered₄`), the policy run survives a renaming (`xPolicyRun_ren`) and subsumption
(`policyAll_subsumes`, through `xDiscardable_congr`). The search lists the runs the clause allows
(`policyAll`, sound and complete for `XPolicyRun`) and **prunes the phase outright** when the
source subsumes the pre-resolved system without the rule at the cut (`policyPrune`): every run the
clause allows passes through a system the source then subsumes (`xSubsumes_cons_slack_mid`), and
6b's argument prunes it there — the literal chain has a `Context-1` phase through `policyAll`
(`Lit.phase₁`), and the induction runs over any list closed under `Discard` steps. The input that
showed the gap — the key published and a never-published name asked for, where a second
`Context-1` adds the decryption rule again — is now `unsatisfiable` in under two seconds, where
the decision was stuck and the bounded search ran for minutes.

*Fourth step taken: `hadded` replaced by the clause.* The measure lemmas no longer ask that the
added rule be gone or old (`hadded`): they take the `Discard` run as a policy run at the cut
(`hpol : XPolicyRun (xFrameList Γ₁).length Δ Δ'`) and the rule at the cut as discardable once the
three first components agree (`hdisc`), and derive what `hadded` gave — along a pre-run that keeps
the first component the inserted rule stands at the block's cut, after as many frame items
(`xFrameList_of_preStar`, `exists_cut_frame_context₁`), the policy run removes it first, and the
rules left are the source's frame items substituted (`exists_rules_context₁_of_policy`; along a
unification-free run, their recipes under the record with the old values,
`exists_rules_context₁_of_policy_noUnif`), from which the fourth component's pullback
(`exists_pull_context₁`), the sixth component's rule reading (`xQadd_le_of_run`'s `hknow0`,
reshaped) and the size clause's "rule still there" case follow. The side bundle carries `hpol` and
`hdisc` (`XTermSide.context₁`, renamed by `xPolicyRun_ren` and `xDiscardable_ren`), the search
supplies them from `policyAll` and `policyCut` (`measT_lt_of_context₁Data`, `ctx₁End`), and
`addedTest` is gone: `stuck` is answered only where the clause names no rule at the cut.

What `stuck` then still covered was the thesis' claim (procedure.tex:7150–7217) that in the branch
where no component moved the added rule **is** discardable, by a recipe built from `Secr`, `ℓ` and
`lem:inv_deduc_local`, so that clause (3) names it.

*Last step taken: the claim proved, the verdict gone* (`PLAN-CH4.md`, findings 163 and
164). `hdisc` is spent under the equality of the **first three** components, before `nmatch` is
compared, where neither finding 162's unification-free pre-run nor §4.1's convention on the unifier
is in hand (finding 163); and the claim would be **false** with a closed right-hand side carrying a
private symbol, which gives a `Context-1` phase where the added rule is not discardable and the
measure rises (finding 164). `def:theorie_st` now asks every right-hand side to be a proper subterm of
its left-hand side (the former closed variant, and with it the `PubRhs` hypothesis the development
first took back from the first paper, are gone), and the claim is proved without the convention
(`exists_xDiscardable_context₁`, `Procedure/Discardable.lean`), by the following
argument, read at the pre-resolved `Δ` the phase reaches, where `A = M'ρ ▷ u` is the rule the step
added (`u = rμν`), `Δ⁻` is `Δ` without `A`, and the first and third equalities hold at `Δ` by
descent along the `Discard` run (`exists_xDiscardable_of_context₁Prem`).

* *Parameter-free recipes.* The invariant `XParFreePub` (`Procedure/ParFree.lean`): a rule whose
  recipe mentions no parameter has a closed public value in normal form. It holds at encoded inputs
  (every recipe is a parameter, `xParFreePub_ofCSystemW`), the pre-resolution rules and the four
  main rules that add no rule keep it (records never remove a parameter; a closed value is fixed by
  every unifier and is no redex for `Narrowing`), and `Context-1` keeps it because a parameter-free
  `M' = D[Mᵢ, Yⱼ, cst]` has parameter-free `Mᵢ`, hence closed public `tᵢ`, and `rμ ∈ st(lᵢμ) =
  st(tᵢ)` (`XParFreePub.mainStep`). It is
  carried by `SearchInv` (`pf`), with total stratification (`tot`, restored at every phase's end by
  `xTotStratSys_phase`).
* *Case `maxpar(M'ρ) = 0`.* Then `u` is a closed public term and the recipe `u` itself discards
  `A` (`xDed_closed_self`, `⪯` and openness trivial).
* *Case `k' = maxpar(M'ρ) ≥ 1`.* `A` is totally stratified at `Δ` (`xTotStratSys_context₁`), so
  `u` is visible at `Δ` at level `k'`, and `k' ≤ nPars Λ₁` (`A` is legal at its position,
  `maxpar_le_nPars_of_recipeOpen`). `lem:secrets` from `Σ` to `Δ⁻` along the `A`-free replay
  (`xSecrSet_subset_image_subst` with the composite transports) and the added rule's node
  (`xSecrSet_subset_of_rule_sub`) give `Secr(Δ) ⊆ Secr(Δ⁻) ⊆ Secr(Σ)μν` with every level `≤`, and
  the equality of `ℓ` makes the image **exact** with levels equal (`xLevel_eq_of_xLevelSum_eq`).
  Then, `u = rμν` sitting strictly inside `tᵢμν`, the value of the old rule's image
  `Mᵢρ ▷ tᵢμν` of `Δ⁻` (case A; case B, `r` closed, is discarded by the public `r` itself):
  - `u ∉ Secr(Δ⁻)`: clause (iii) of `Secr` at `Δ⁻` yields `N ⪯ Mᵢρ ⪯ M'ρ` deriving `u` over the
    facts of `Δ⁻`, which is `A`-free by construction.
  - `u ∈ Secr(Δ⁻)`: `u = q₀μν` with `q₀ ∈ Secr(Σ)` and `ℓ(Σ,q₀) = ℓ(Δ,u) ≤ k'`, so `q₀` is visible
    at `Σ` at `ℓ(Σ,q₀)` by some `N₀`; the **`A`-free replay** of `lem:inv_deduc_local`(1) along
    the phase carries `N₀ ▷ q₀` to `N₀ρ ▷ u` over the facts of `Δ⁻`, and `N₀ρ ⪯ M'ρ` by the bounds
    `maxar N₀ < k'`, `maxpar N₀ ≤ k'` and the record's (`XCutRun.xPrec_of_bounds`).
  In both, `XRecipeOpen Λ₁ N` is the position (`xRecipeOpen_cut_of_xPrec`): `N ⪯ M'ρ` puts `N`'s
  parameters within `k' ≤ nPars Λ₁` and its constraint variables either among `M'ρ`'s — declared
  before the cut, the rule being legal at its position (`XSysWF`) — or at arity `< k'`, hence before
  the cut; and `N` is public, as every derived recipe is (`pubTerm_of_xDed`).
* *The `A`-free replay* (`Procedure/CutReplay.lean`). `Project` never uses the added rule during
  the phase: `XAwayOk`, the phase's record of `cor:appl_context`'s second conclusion
  (`xAwayOk_context₁`, `xAwayOk_of_record`), puts every constraint the run resolves `⪯ M'ρ`, while
  `Project`'s rule is open at the constraint's position and does not mention it, which no recipe
  `⪰` the constraint's variable is (`project_rule_mem_eraseIdx`). So the derivations over the facts
  other than `A` — read by the frame index of the cut, `xFactsCut` and `xFactsNormCut` — replay step
  by step (`xDed_cut_of_resolveData`, `xDedNorm_cut_of_resolveData`, from the per-step bundle
  `XResolveData` of `exists_xPrecOf_xVnps_of_step`) and compose along the run (`XCutRun`,
  `exists_cutRun`) with the record's bounds, the order's transport and the normality pullback.

With that theorem `hdisc` stays the field of `XTermSide.context₁` but is no longer a hypothesis of
the search: `context₁Data_disc` derives it from `SearchInv` and `TermData.pubRhs`,
`measT_lt_of_context₁Data` takes only `policyPrune`'s failing, `ctx₁End` no longer has a
`policyCut = none` branch (`policyCut_eq_some_of_context₁Data`), `phaseFour` no longer tests the
rule count at run time (`xKnowSize_le_of_mem_mainSteps₄`), `decideSys` takes the start's
pre-resolvedness, total stratification and parameter-free invariant instead of testing the first
(`xPreResolved_ofCSystemW`, `xTotStratSys_ofCSystemW`, `xParFreePub_ofCSystemW`), and `Verdict` has
three constructors.

**6f · The total search — built** (`Compute/Decide.lean`, `Tool/Decide.lean`). `decideFrom`
recurses on `measT D.R D.Z D.Cst Γ default` with the termination data `D` (`TermData`: the renamed
rules, the witnesses, the closed constants, the avoided set, and the proofs the measure lemmas spend)
carried as an argument and never consulted at run time; the invariants (`SearchInv`: `XSysOk`,
pre-resolvedness, the avoided names absent, total stratification, the parameter-free invariant) are
erased proof arguments. A phase is one enumerated main step, the pre-resolution rules to saturation
(`preSat`) and `Discard` to saturation (`discardSat`), both by recursion on `prioMeas`; the stopping
condition is tested at the pre-resolved system (`measT_lt_of_phase_testedΔ`, for the four rules that
add no environment rule, `xKnowSize_le_of_mem_mainSteps₄`) and, for `Context-1`, at the cut as well
(`measT_lt_context₁_cut_renClosureInj`, from the step's data `stepContext₁Data`). The folds over
the enumerators' lists are **lazy** (`Ver.joinOver`, `Ver.joinThen`): the first resolved system
found ends the search, so a satisfiable input costs the derivations up to it — the Dolev–Yao
decryption with two ciphertexts published, which took minutes when every list was computed in full,
answers in seconds — and only an unsatisfiable one costs the whole space. The verdict is
`found Λ | unsat`, and soundness travels with it (`Ver`, `Good`): `found Λ`
carries the standard derivation and the resolvedness test's answer, so `Tool.sol_of_decideTool` is
`sol_of_searchFirst`'s claim for the decision and `Tool.canonSol_spec_decideTool` the printed
witness's. At the tool's signature the data is chosen from the input (`Tool/Decide.lean`): the rules
renamed into a block above every variable of the system and of the rules by an involution
(`swapRen`), the witness at the block's end, the supply `freshNatAbove` the block. Two of the
chapter's hypotheses are decided before the search runs — well-formedness (`sysWFTest`) and the
subterm property (`subtermPropertyTest`) — and the verdict names the failing one. That `unsat` says the system has no
solution is 6b (`Tool.not_sol_of_decideTool_unsat`).

**What this does not touch.** §4.6's polynomial bound (finding 120) is not needed here: the
decision is by exhaustion of a finite space, not by a bound on it — which is why the bound could
stay open while this layer was built, and why closing it (layer 8, done) changes nothing in the
decision's proof.

### 7 · S-equivalence as a decision — **done** (7a–7e)

The S-equivalence mode (5b) answers with a **bounded** search and claims only its refutations. A
decision answers `refuted` or `included`, and `included` has to be the theorem
`sol(Σ₀ ∪ test) ⊆ sol(Σ' ∪ test)`, under the chapter's hypotheses on `ℛ` and nothing else — the
S-equivalence of two systems being the two inclusions. Reading `prop:syst_resolus`(2), its proof
(procedure.tex:628–829), `lem:comp_std` (5876–5925) and what the development has, this is what it
takes.

**What inclusion needs.** Take `θ ⊨ Σ₀ ∪ test`. Completeness gives a standard derivation to a
resolved leaf `Λ` **that `θ` satisfies in `def:solutions_sce`'s sense** — `XSol … Y θ Λ`, clause (vi)
`XLinked` included — and the criterion's backward half (`sol_of_canonical_sol_avoiding`, every piece
proved) says that if the leaf's canonical solution satisfies `Σ'` and every equation of the leaf
holds in `Σ'`'s frame, then every such `θ` is a solution of `Σ'`. So a search that reaches every
leaf and finds the two tests passing at each has proved inclusion; and where a test fails the
forward half (5b) refutes it. Four facts this reading settled:

1. *Legality is the solution's own.* Chapter 3's `Runs.ded` carries `Recipe Γ (θ x)`, so the
   backward half's `hrec` is not a hypothesis once the two systems' constraints have the same
   arities at the variables `Σ'` reads — the test's two variables of maximal arity by `def:syst_particuliers` (`XStdArity`), and `𝒞₀`'s at their positions. **The half to instantiate is not
   `sol_of_canonical_sol`** (`PLAN-CH4.md`, finding 165): its `hlink` asks the equations under the
   solution's `λ` to hold in `Σ'`'s canonical frame, where the test gives their canonical
   instances, and its `hlevel` cannot be met. The half at the test is `sol_csRead_of_test`
   (`Procedure/Backward.lean`), whose hypotheses beyond the test are: the leaf well formed with
   its kinds separated (`SearchInv`), the carried assignment satisfying it, fixing its parameters
   and its binders and with recipes over the parameters, the link on the variables `Σ'` reads;
   the constants fresh for `Σ'`; `Σ'` positive and well formed, sharing the leaf's parameters;
   the leaf's binders fresh for `Σ'` and for the frame of `λ` read at it; and the two assignments'
   recipes legal at `Σ'`'s constraints (the arities, as above). `hinvert` and `hfix` are no longer
   hypotheses, the pairing being inside.
2. *Completeness has to keep `θ`.* The thesis' lemmas keep `θ` and change `λ` (`lem:comp_coalesce`:
   "il existe `λ'` … `θ, λ' ⊨ Σ'`"); the development's keep only `XSatBy rc' lv'`, the second-order
   assignment `rc'` being existential and unrelated to the one it started from — enough for
   satisfiability, not for inclusion. The invariant to add is `XLinked Y θ rc Θ` (`def:solutions_sce`(vi)) with `Y` the input's second-order variables, through every per-rule completeness lemma
   (`Procedure/PrePhase.lean`, `Procedure/Progress.lean`, `Procedure/ContextStep.lean`,
   `Procedure/Complete.lean`, `Compute/Enum.lean`). **Done** (`Procedure/LinkStep.lean`): the
   conjunct is `XLinkStep rc Γ rc' Δ` — the equations' identifications are carried, the new
   assignment is identified with the old one by the new equations on `xSoDom` (the thesis'
   `dom(λ)`, constrained or resolved variables), and that domain is kept — transitive along runs,
   and `XLinkStep.xSol` turns it into `XSol E R false Y θ Λ` at the leaf for any `Y ⊆ dom(λ)`
   (`exists_resolved_enum_sol`). The domain is not `intro(Σ)`: the trimming
   `exists_rcOff_of_satBy` moves the assignment on first-order variables the system binds but never
   reads. `Project`, `Imitate` and the trimming keep it by agreement where the system reads the
   assignment (`XRcDom`) and a record it absorbs; `Relate`, `Constrain`, `Narrowing` keep the
   equations as items; `Discard` and `Coalesce` identify the moved recipe with the old one by the
   equation recorded or by `exists_xSatBy_eqns_coalesce`'s family, both assignments avoiding the
   binders (`xLinkStep_of_eqv`). The `Context` rules were not monotone as first written here: the
   recorded equation identifies the reduct's recipe with the thesis' `C''` (the decomposition's
   context over the holes' own recipes), not with the redex's `C`, which may fill one hole with
   two recipes (`lem:comp_context`, "en général, `C` n'est pas présentable sous cette forme"). So
   `C''` is identified with `C` argument by argument through the equations the system already
   carried, the arguments being `R`-reduced (`exists_eqns_of_rSet_empty_on` at `Rfun = ∅`), and
   that identification survives the replacement because total stratification keeps those
   equations' variables below the hole's `maxpar`, where nothing moved (`xEqv_of_unmoved`, the
   thesis' `eq:sigma_tot_strat`). The two `Context` step lemmas now take `XTotStratEqns` and
   `Rfun = ∅` as hypotheses, both of which the phase had.
3. *Pruning and equations* — **the plan's first reading of this point was wrong**, and the
   corrected one changes what 7b is. The search prunes a phase whose pre-resolved end the source
   subsumes (`XSubsumes`, equations in the slack), and `θ ⊨ Σ'` does not travel backwards across
   that: a pruned end may carry equations the source has not (`Relate`'s `X₀ ⋈ M₀`, `Discard`'s
   `N ⋈ M₀`, a `Context` block's), and a `θ` linked to the assignment only through one of them is
   linked at no leaf the search explores. The first reading hoped the measure forbids this — that
   in the branch where every component is kept the recorded equations are already present, so the
   subsumption is exact (`Ψρ = Ψ'`, the thesis' `≥`). It does not: the development's sixth
   component counts addable equations as **items**, so an equation recorded with the two sides
   the other way round (`Discard` and `Relate` record `N ⋈ M₀`, clause (a) of `Qadd` lists
   `M₀ ⋈ N`) or with fresh binders in place of the measure's reserved names `Z` (every `Context`
   equation) never leaves `Qadd`, and `measT_lt_or_subsumes_relate` does end in subsumption with
   an equation recorded. The thesis has none of this because its `⋈` is commutative and its
   equations bind variables; repairing `Qadd` to count modulo orientation and binder names is the
   faithful fix, but it reaches into every `xQadd_le_*` lemma and asks, at each recording rule, that
   the recorded equation be an instance of the clause — days of work for one inequality.
   **The route taken instead keeps the pruning and carries what it loses.** When a phase from `Γ`
   is pruned because `Γ ≥ Δ`, the equations of `Δ` that are not `Γ`'s are over `Γ`'s unresolved
   variables (the renaming is the identity on `var*(Γ)` — the planks build it so, and
   `XSigmaOk.recipes` keeps resolved variables out of equations), so they are **pending equations**
   at `Γ`: the search carries them down every branch below `Γ` and tests them at every leaf there,
   instantiated by the leaf's canonical solution, beside the leaf's own equations. Nothing changes
   in the search's shape or termination; the inclusion verdict's completeness argument walks the
   completeness derivation through the search as `exists_ne_unsat_of_lit` does, with the
   invariant that every equation of the derivation's current system is an equation of the
   search's system or a pending one up to what the records absorb, and `lem:comp_std`'s replay
   (`xTrans_subN`, which is already stated at the identity renaming `XSubN`) keeps it; at the
   leaf, `θ ⊨ Λ` becomes `θ ⊨ Λ' ++ P` for the explored leaf `Λ'` and its pending `P`, with the
   same assignment, since the records it absorbs make the two equation sets read the same
   (`XLinkStep`'s `xLinkStep_of_eqv` is the shape of that transport). So the equivalence search
   prunes on `XSubN` — decided by item equality, no renaming to search for — and the planks are
   restated at `XSubN`, which is what they prove (`xSubsumes_of_dropSlack` at the identity).
   **What 7b took** (done — `Procedure/Pending.lean`, `Compute/Leaves.lean`,
   `Compute/Carry.lean`), five things the sketch above did not see:
   - *Renaming coherence.* The replay of a chain renames its end, and `XLinked V θ rc Λ` is read at
     the input's variables `V`, so the renaming must fix `V`. The coverings
     (`PreCovered`, `MainCovered₄`, `MainCovered₁`) now quantify over the set the renaming fixes
     — any `V ⊆ var(Σ)` — the old statement at `∅` being the instance; the renamed chain fixes
     `xKeep` (parameters, constrained and resolved variables), which every rule keeps.
   - *Tracking the equations a replay drops.* An equation of the richer end is one of the poorer
     twin or reads, under any assignment absorbing the records (`XAbsorbs`), as an equation the
     pruning dropped (`XEqnTrack`, one clause per replay lemma, composed along the chain and
     read backwards through what the records absorb).
   - *Binder hygiene.* A pending equation carried down a branch meets recipes and binders chosen
     after it; it is stored literally and α-renamed where it is read — at the leaf, in the proof
     (`AlphaEqn`, fresh variants, the assignment patched to the identity on their binders,
     `rcPatch`) as in the test.
   - *Pending equations are scoped to the path.* The replay continues from a system of the
     pruning node's own `Discard` run, so the pending equations a node carries are those of the
     nodes on the run's path to it (`discardTree`, `policyTree`), not of the whole run — which
     keeps every pruned twin above the leaves that test its equations, and is what the
     refutation at a pending equation needs (7d).
   - *The chain's nodes are open.* The search stops at every system passing the resolvedness
     test, and the solution is carried to the chain's end only, so no node before the end may pass
     it. Completeness has this — `exists_resolved_of_phase` stops at the first resolved system —
     but nothing recorded it, and it does not travel to a pruned twin for free: the twin has fewer
     normality conditions, so it may be resolved while the richer node is not, *unless* the richer
     node's conditions hold — which they do at its solution. So the derivations now record at each
     phase that it starts at an **open** system (`XOpen`: pre-resolved, normality conditions met,
     not resolved; `XStdSpec.stdPhase`, `XStdEnum`, `Lit`), and the record travels by
     `XOpen.of_subsumes`. The thesis has none of this: its standard derivations may continue past
     a resolved system (Definition of standard derivations, procedure.tex:1738–1754, says nothing
     of resolvedness) and its procedure collects every resolved system one reaches, whereas this
     search stops at the first on each branch, as the decision does, and the record is what makes
     that stopping complete.
   **What 7c took** (done — `Compute/Strip.lean`, `Tool/Alpha.lean`, `Tool/Include.lean`), beyond
   fact 1's list:
   - *The leaf's own binders.* The backward half asks every binder of the system it reads to be
     unbound in the other system and absent from its frame, and the leaf's own equations have
     binders the search chose — fresh for the system they were created in and nothing else, with
     no invariant recording where they lie. Rather than add one, the tool **strips** the leaf's
     equations (`xCore`) and renames them with the pending ones, so that every binder of the
     tested system comes from one renaming, above both systems. The strip costs nothing: the
     satisfaction, resolvedness, well-formedness and record substitution of a system are those of
     its non-equation items (`Compute/Strip.lean`), and the carried solution transfers
     (`CarryAt.strip`).
   - *The arity condition between the two systems.* `sol_csRead_of_test` asks the carried
     recipe at a constraint of `Σ'` to be legal at that constraint's position *in `Σ'`*. The two
     systems must have the same **shape** — the same parameters and constraints in the same
     order (`shapeTest`, which the thesis takes for granted in asking `Σ ⊆ Σ'` of systems over
     the same variables) — and then the constraint of `Σ'` sits at the same position in `Σ`, the
     recipe the search carries for it is legal at that position at the start
     (`xSoAt_of_dec`) and stays so along the derivation (`xKeepsSo_of_derivation`), which is what
     `recipeIn_of_xSoAt` reads at the leaf.
   - *Fresh constants for the other system.* The canonical solution's constants must be new in
     `Σ'`'s values as well, so the tool's bound takes an extra finite set of symbols
     (`bound Γ E X`), the one change to `Tool/Witness.lean`.
   - *The frame's variables.* A binder is absent from `Σ'`'s frame because that frame's values
     mention only `Σ'`'s own variables, the recipes' variables, and the variable itself
     (`fo_vars_cases`), all of them below the renaming's base.
   - *What the tool decides at the leaf*: §4.1's kinds (`kindsTest`), chapter 3's `Sol` clause by
     clause (`solTest?`) and the equations under the canonical solution in the other system's frame
     (`holdsTest?`), the three turning into `sol_csRead_of_test`'s `hc`, `hsol₀` and `hvalid₀`.
     The equations are tested **open**, their binders left as variables, which is what `hvalid₀`
     reads; the refutation (`Tool/Equiv.lean`) tests them closed, and the two agree where the
     binders are fresh for the frame.
4. *The leaf test has two halves.* `refutes` tests the equations only; (1) ⇒ (2) hands back
   either a bad equation **or** the canonical solution missing `Σ'` — in which case the canonical
   solution is itself the witness. So the leaf test is `canonSol ⊨ Σ'` (decidable: legality by
   `recipeTest`, the equalities by the oracle) **and** every equation holding, and the verdict
   `refuted` carries whichever failed.

**Steps, in order.** **7a** (done) `θ`-tracking completeness (fact 2). **7b** (done) the planks
restated at `XSubN`, the decidable `subNTest`, pending equations: their transport across `XSubN`
with the same `θ` (fact 3), and the completeness walk of the derivation through the pruned search
carrying them (`exists_leaf_carry`: a leaf of `leavesSys` that `θ` solves with its pending
equations). **7c** (done) the backward half at a leaf of the tool's run, every hypothesis
discharged (fact 1): `Tool/Include.lean`, `sol_of_includeTest`. **7d** (done) the leaf test
(fact 4) and its soundness both ways — the positive half is 7c's; the negative one is
`Tool/Refute.lean`: a leaf whose canonical solution misses the other system, or one of whose
equations fails there, refutes the inclusion (`exists_sol_not_sol_of_includeTest`,
`not_sEquiv_of_includeTest`), through the soundness of the procedure read at the leaf
(`XReach.sound`) and the `Φ₀`-correctness of the collected equations (`XReach.phiOk`) — finding
154's worry was the *normal-form* witness the forward half spends, not validity, which `prop:correction` carries. A **pending** equation is an equation of a pruned twin `Δ₁` of a node `z` above the
leaf, not of the leaf, so `phiOk` is read at `Δ₁` — without any replay: the leaf's claim names `z`
and `Δ₁` (`PendTwin`, `Compute/Leaves.lean`), the canonical solution is a weak solution of `z`
(`xStdStar_sound`, the `sound` half of `XReach.trans` relative to `z`) and, once the records `Δ₁`
has and `z` has not are given the values they record, of `Δ₁` (`exists_weak_of_subN`,
`Procedure/Twin.lean`); those records bind variables fresh for `z` — a well-formed system
introduces each variable once — and minted by the supply, which at the tool's supply lie above the
input's variables (`minted_not_mem_encoded`), so the input's frame reads the leaf's values
(`exists_sol_not_sol_of_holdsPend_false`). The leaf test reports `none` only when the oracle runs
dry, the kinds test being a theorem at every leaf (`kindsTest_of_wf`, `kindsTest_leaf`). **7e**
(done)
`decideEquiv` (`Tool/Refute.lean`): the inclusion test both ways, over the total search of the tree
7b prunes — a `Bool`: `true` is S-equivalence (`sEquiv_of_decideEquiv`,
through `sEquivAt_of_cEquiv_sTest`: one fresh pair is all S-equivalence asks), `false` its failure
(`not_sEquiv_of_decideEquiv`). The decision owes nothing: the
oracle is total and the kinds test is a theorem at every leaf. The test is **stated** as `List.all`
over the leaves (`includeTest`, which `sol_of_includeTest` reads) and **computed** with the leaf
test inside the search's own recursion (`inclFind?`, over `Compute.findSys?`), so it stops at the
first leaf that fails — the economy `Ver.joinOver` gives the satisfiability decision, and the same
answer by `findSys?_eq_none`/`findSys?_eq_some` (finding 175). The tool's second verdict branches on
`inclFail?`, the leaf the fused search stopped at, so each direction's search runs once
(`decideEquiv_eq_true_of_inclFail?`, `decideEquiv_eq_false_of_inclFail?`) and that leaf, with the
equation `leafFail?` finds inside it, is what the witness prints.
**7f**, optional — **closed, 19 October 2026, as not applicable.** It was to be the unconditional
forward half, `XEqnsVis` at `Context-2` with the normal-value demand (`PLAN-CH4.md`, findings
158–159), in order to retire the "another member of the class" branch of the refutation's report.
That report is `equivFind?`'s (layer 5b): where `dedNormTest?` or `recipeTest` answers no, the
witness it hands back separates the frames by a member of the equation's `⋈`-class rather than by
the recipe itself, and the mode's message says which way the tests went. **The executable prints no
such branch.** Its negative verdict is `not_sEquiv_of_decideEquiv` over `inclFail?`, which names the
leaf the search stopped at and the equation `leafFail?` found inside it, unconditionally — the
decision "owes nothing: the oracle is total and the kinds test is a theorem at every leaf". So
there is no report left to retire. Findings 158–159 remain a true observation about the superseded
route and no longer name any work the tool owes.

### 8 · The polynomial size bound (`cor:taille_poly`) — **proved**

§4.6 rests on the size bound: a polynomial `f` depending on `ℛ` alone with `|Σ|¹_st ≤ f(|Σ₀|)` for every
system a standard derivation reaches. Finding 120 says why §4.5's lexicographic measure cannot give
it: only `narr` and `c` are bounded by their values at `Σ₀`, the other components reset after every
drop of an earlier one to a value proportional to the *current* size, and the per-segment phase
counts then compound multiplicatively over the `narr(Σ₀)` segments. Read at the thesis' own cases
the cycle is explicit: a refining `Context` phase consumes a non-instance pair of `Nmatch`; the rule
it adds survives `Discard` only if `ℓ` drops and then contributes up to `|ℛ|_st` new pairs; each
refinement creates up to `|ℛ|_st` nodes, each a potential secret with `k₀ + 1` levels to lose. The
gain per round exceeds one, so no bound by the current size closes it. The components measure the
wrong objects — the current system's nodes rather than things fixed by `Σ₀` and `ℛ`.

**Step 1, done (16 October 2026): say where the dag can rise.** It rises only at a `Narrowing` and
at a `Context` step whose unifier binds a variable the system already had — a **refining** step,
`XRefines`: the step recorded a value variable of its source. A `Context` step whose unifier moves
only the rewrite rule's own variables adds no node, because then `lᵢμ = tᵢ` and the block's values
and the records are subterms of the `tᵢ` (`ncard_xStSys_le_context₂_of_fix`,
`ncard_xStSys_le_context₁_of_fix`, `Procedure/TermSize.lean`); `Relate`, `Constrain`, the
pre-resolution rules and `Discard` never raise it. A run read with its narrowing and its refining
phases counted (`XTermRunP`) gives `|Σ|¹_st ≤ |Σ₀|¹_st + (narr(Σ₀) + u)·|ℛ|_st`
(`ncard_xStSys_le_of_termRunP_narr`), the narrowings being paid from `narr(Σ₀)`
(`narrowings_le_of_termRunP`). **The size bound is a polynomial bound on `u`, the refining phases, and nothing
else.** The earlier idea of an invariant `st¹(Σ) ⊆ st(Σ₀σ)` is false as stated — `Narrowing`
rewrites inside a context, and `C'[rμ]` is no subterm of an instance of `C'[t₀]` — and this count
is what replaces it.

**And the counted run is one the procedure makes** (16 October 2026). `XTermRunP`'s phases are
`XTermPhaseAt`, §4.5's premise bundle, which no derivation was known to satisfy; what the reduction
has to speak of is a standard derivation respecting the stopping condition, which is
`XStdTermPhase` — a main rule of the procedure on a pre-resolved system, then the priority rules,
with §4.5's readings of the step and the two conventions §4.1 and §4.5 assume of the derivation.
`XStdTermStar` is a run of those: it extends an `XStdStar`, the relation soundness and completeness
are proved of (`XStdTermStar.toStdStar`), and the invariants travel along it
(`XSysOk.stdTermStar`). Every such run is a counted one (`exists_termRunP_of_stdTermStar`), the
classification being excluded middle on two readings of the phase — whether it drops `narr`, which
is all it can do (`xNarr_le_of_phaseAt`), and whether its step refines a variable of its source —
and `XTermRunP`'s three constructors cover the three cases. So the bound reads at the derivations
themselves (`ncard_xStSys_le_of_stdTermStar`): along a standard derivation respecting the stopping
condition, from a system the invariants hold of, `|Σ|¹_st ≤ |Σ₀|¹_st + (narr(Σ₀) + u)·|ℛ|_st` with
`u` the refining phases.

**Step 2, done: measure it.** `decide-constraints --stats <file> [depth] [phases]`
(`Tool/Stats.lean`) walks the bounded search level by level and reports, per number of phases, the
systems reached, the largest first-order dag, the largest numbers of environment rules and of
first-order variables, and the main steps the level's systems admit by rule, the refining ones
counted apart (`Tool.refines`, the computable twin of `XRefines`).

**What it showed (16 October 2026).** Two readings, and the difference between them is a finding of
its own. Read at the bounded search `stdReach` of `Compute/Search.lean` — which lets a `Discard` run
stop anywhere, so a main rule may fire with a redundant rule still in the frame — the family built
on `f(enc(enc(x,y),z)) → enc(x,y)` with the attacker's `x0` inside the frame value `enc(x0,n2)`
grows: dag `5, 7, 9` over three levels, one more first-order variable and one more environment rule
per level, with refining `Context-1` steps at every level (`2`, `56`, `113` among the sampled
systems). That is the refinement chain of Step 3's cycle: the kept rule `f(w1) ▷ enc(x,y)` exposes
the refined pattern, and the same `lᵢ` refines it again. Read at the thesis' own derivations — the
decision's phases with `Discard` run to **saturation**, which is what priority (1) demands since
`Discard` outranks every main rule (procedure.tex:1921–1933) — the chain is cut: the kept rule is
discardable (`X0 ▷? enc(x,y)` deduces its value with `X0 ⪯ f(w1)`) and goes, the dag reaches `7` and
the tree ends at depth two. The ground decryption chains `D1`–`D4` keep the input's dag at every
level under either reading, adding one environment rule per level and refining nothing; on the
thirteen examples the saturated trees are tiny (at most `8` systems a level, dag never above the
input's), where the bounded search has hundreds (`164` at two phases for `decrypt`).

Two consequences. For the size bound: on everything measured, under the thesis' priority order the dag never
rises above the input's plus a constant, and every refining step is followed by the `Discard` of the
rule that would expose its pattern — consistent with Step 3's lemma. For the tool: the decision
(`decideFrom`) explores every end of a `Discard` run (`discardAll`), as `XStdStar` allows, where the
thesis starts a phase only at a `Discard`-saturated system; the decision is sound and complete as
it stands, since the thesis' derivations are among those it explores, but it explores a far larger
space than the thesis' procedure does, and restricting it to saturated ends — a re-proof of
completeness and of the pruning's replay through saturated runs — is the one change that would make
the handshake examples answer in seconds rather than minutes. The slow examples (`guessing`, the two
handshakes) and the longer synthesized chains were still running when this was written.

**Step 3, begun (16 October 2026): bound `u`.** Call a **segment** a run of phases along which the
first three components `narr`, `c` and `ℓ` all stand still. Three planks of the route are now
proved, in `Procedure/TermRefine.lean`.

* **A refining phase of a segment drops the fourth or the fifth component**
  (`xNmatch_lt_or_xNres_lt_of_phaseAt`). This is the thesis' "une phase raffinante consomme un
  couple `(tᵢ, lᵢ)` de `Nmatch(Σ)`", with the escape its own proof needs and its remark omitted. It
  is the contrapositive of the branch data §4.5 already proves: were the fourth component equal too,
  every `tᵢ` would be an instance of `lᵢ` (`exists_matcher_context₂`, and at `Context-1`
  `exists_matcher_context₁` read at the phase's end through the pullback clause (3) of a standard
  derivation supplies, `exists_pull_context₁`), and finding 130's dichotomy — the one that replaced
  §4.5's convention on the unifier — then leaves two branches: either the support lies in the rewrite
  rule's own variables, which are fresh, so the unifier fixes every variable of the system and the
  step records none of them; or the fifth component drops, which is the branch where the step's
  problem forces two of the system's **own** variables together and no `Nmatch` pair pays. Reading
  `XRefines` off the records is `exists_mem_xs_of_xRefines`: a record at a value variable of the
  source cannot be one the source carried (§4.1's separation, `XSysOk.sep`) nor one the inserted
  block binds (the block binds only its own fresh `Ys`), so it is one the unifier wrote — and §4.1's
  separation at the **target** then says the unifier moves it (`ne_var_of_mem_xs_of_sep`).
  `Narrowing` and `Constrain` cannot refine inside a segment, each dropping a component the segment
  holds fixed, and `Relate` applies no unifier at all.
* **The fourth component never rises inside a segment** (`xNmatch_le_of_phaseAt`), so the phases of
  a segment that drop it are at most `nmatch(Σ)` read at its start.
* **And the fifth is paid for too.** It never rises at a phase that refines nothing
  (`xNres_le_of_phaseAt_keep`: such a phase has its unifier fixing the system, so every `tᵢ` is an
  instance of `lᵢ` by `ls_subst_eq_of_fix` and the support branch of finding 130's dichotomy gives
  `lem:subst_phiN`'s own bound), and it rises by at most `|ℛ|_st` at any phase of a segment
  (`xNres_le_add_of_phaseAt`). The rise is where §2.2's unifier earns its keep: the step's unifier
  is only *some* most general unifier of its problem, `exists_mgu` builds one whose support and
  images lie inside the problem's variables, and `ncard_varImg_le_of_mgu_oriented` counts the step's
  against it (`xNres_le_union_of_block_mgu`, `xNres_le_add_of_block_mgu`); the problem's variables
  are the `tᵢ`'s — already the system's — and the `lᵢ`'s, at most `|ℛ|_st` of them since a variable
  of `l` is a node of it (`ncard_varFinset_le_xStRules`). The thesis assumes
  `var(mgu(t₁,t₂)) ⊆ var(t₁,t₂)` of its algorithm (procedure.tex:1225–1232, with a footnote that the
  notion of mgu does not force it); the count here needs no such convention.
* **So a segment's refining phases are bounded by its starting system alone**: at most
  `nmatch(Σ) + nres(Σ) + nmatch(Σ)·|ℛ|_st`, with nothing left conditional. `XTermSeg` is a run
  inside a segment with the two counts, `nmatch_le_of_termSeg` and `nres_le_of_termSeg` pay for
  them, `refining_le_of_termSeg` is the bound and `XTermSeg.cons` the exhaustiveness of the
  three-way classification.
* **And boundaries of two of the three kinds are few**: `narr` and `c` never rise at any phase
  (`xNarr_le_of_phaseAt`, `cCount_le_of_phaseAt`), so a derivation has at most `narr(Σ₀)` boundaries
  of the first kind and `c(Σ₀)` of the second. The only other boundary is a drop of `ℓ`.

* **And the whole derivation.** A phase that keeps the first two components keeps or drops the
  third as well (`xLevelSum_le_of_phaseAt`, off `lem:secrets` and `lem:comp_ell` at `Relate` and the
  two `Context` rules — `Narrowing` and `Constrain` each drop a component the hypothesis fixes), so
  every phase either drops one of the first three — a **separator** — or stands inside a segment.
  `XTermRunS` is a run cut that way, `XTermRunS.snoc` extends one by a phase (opening a new segment
  only at a separator), `refining_le_of_termRunS` gives `u ≤ (s+1)·(P + Q + P·|ℛ|_st) + s` with `s`
  the separators and `P`, `Q` bounding the fourth and fifth components at the systems the segments
  start from, and `ncard_xStSys_le_of_termRunS` carries that to the dag through
  `XTermSeg.toRunP`/`XTermRunS.toRunP` and `XTermRunP.trans`. A standard derivation respecting the
  stopping condition is such a run (`exists_termRunS_of_stdTermStar`), so the whole thing reads at
  the procedure's own derivations: `exists_termRunS_ncard_le_of_stdTermStar`.

* **And `P` is a function of `Σ₀` and `s`, not of the current size.** A pair of `Nmatch` is the
  value of an environment rule together with a strict subterm of a left-hand side, so
  `nmatch(Σ) ≤ card(Φ)·|ℛ|_st` (`xNmatch_le_knowSize`, through `xRuleVals` and
  `ncard_xRuleVals_le`) — where the thesis' own reading, `xNmatchSet_subset`, lands in
  `xSt Γ i ×ˢ xStRules R` and so reads `P` off the *size*. And the frame does not grow inside a
  segment (`xKnowSize_le_of_phaseAt`): only `Context-1` adds a rule, and with the first three
  components standing still the rule it adds is discardable — `XTermSide.context₁`'s `hdisc`, which
  is §4.5's own `Context-1` case — so clause (3) has the phase's `Discard` run remove it first
  (`exists_cut_frame_context₁`, `XPolicyRun.2`). A phase adds at most one rule
  (`xKnowSize_le_succ_of_phaseAt`), so `card(Φ)` grows by at most one per separator along a run
  (`xKnowSize_le_of_termSeg`, `xKnowSize_le_of_termRunS`) and
  `nmatch ≤ (card(Φ₀) + s)·|ℛ|_st` at every system it reaches (`xNmatch_le_of_termRunS`).

* **And `Q` the same way.** The fifth component does not rise at a phase that refines nothing
  (`xNres_le_of_phaseAt_keep`) and rises by at most `|ℛ|_st` at **any** phase
  (`xNres_le_add_of_phaseAt`), `Narrowing` and `Constrain` included — the two cases §4.5 never needed,
  which go through `xNresSet_narrows` (the replacement's values mention only the old variables and
  the reduct's), `varFinset_subset_xNresSet_of_mem_xSt` (the redex is paid for by the system it fires
  in) and `ncard_varFinset_union_le_xStRules`. So along a run
  `nres ≤ nres(Σ₀) + ((σ+1)·P + σ)·|ℛ|_st` (`xNres_le_of_termRunS`).
* **And the separators are classified.** `XTermRunS` now carries `sn`, `sc`, `sl` — the separators
  that drop the first, the second, the third component — with `sn ≤ narr(Σ₀)`
  (`narr_le_of_termRunS`) and `sc ≤ c(Σ₀)` (`cCount_le_of_termRunS`), the two components never
  rising. The classification is exhaustive by `XTermRunS.snoc`.

**So the polynomial is exhibited and every link but one is proved**
(`ncard_xStSys_le_of_stdTermStar_of_resources`): along a standard derivation respecting the stopping
condition, with `σ = narr(Σ₀) + c(Σ₀) + sl`, `P = (card(Φ₀) + σ)·|ℛ|_st` and
`Q = nres(Σ₀) + ((σ+1)·P + σ)·|ℛ|_st`,

```
|Σ|¹_st ≤ |Σ₀|¹_st + (narr(Σ₀) + (σ+1)·(P + Q + P·|ℛ|_st) + σ)·|ℛ|_st
```

with every quantity read at the input except `sl`. The size bound is down to **one** number, and it is not a
size: `sl`, the phases that drop `ℓ`. The route to it is unchanged and is the one lemma everything
turns on; write `B := |Σ₀|¹_st + narr(Σ₀)·|ℛ|_st` for the number of
nodes that are not refinement pieces — the nodes of `Σ₀` and those the `narr(Σ₀)` narrowings create,
instantiation and rewriting never splitting a node in two.
* A kept `Context-1` rule `M' ▷ rσ₂` lowers the **level of its own value**: were `rσ₂` visible at
  level `maxpar(M'σ₂)` in the system without the rule, the recipe showing it would be `⪯ M'σ₂` by
  `def:ordering`, and `Discard` would apply — clause (3) then removes the rule first. Levels of nodes
  never rise along a derivation (`lem:inv_deduc_local` replays every deduction with a smaller
  recipe), so each kept rule spends one unit of a budget of `(k₀ + 1)` levels per node whose level
  can move.
* **The local half of the lemma was proved** (17 October 2026) **and removed with the route it
  served** (19 October 2026, `PLAN-CH4.md`'s finding 180). It was `Procedure/SecrPub.lean`: `XDedPrec`
  names the attacker's reach below a recipe — the values some `N ⪯ M₀` derives from `Φ^𝒩, 𝒞`, which
  is what clause (iii) of `Secr` denies — and it is closed under public application
  (`xDedPrec_app`) and contains every variable a constraint asks for (`xDedPrec_var_of_covers`, off
  pre-resolvedness: a constraint's value *is* a variable there). With `xPrec_of_xRuleOk` that gives
  two cases of the invariant outright: **no first-order variable is a secret**
  (`not_mem_xSecrSet_var`) and **no node built from public symbols alone is**
  (`not_mem_xSecrSet_of_pubTerm`, by induction on the term). So a secret carries a symbol outside
  `ℱpub` — a name — at a position the attacker cannot reach below the rule that exposes it. And the
  count comes back to the secrets themselves: `ℓ(Σ) ≤ card(Secr(Σ))·(k₀+1)`
  (`xLevelSum_le_ncard_xSecrSet`).
* **And the structural step is exact** (17 October 2026): a node is reachable below `M₀` as soon as
  the **opaque** nodes it contains are — `Opaque` being "the head is not in `ℱpub`" —
  (`xDedPrec_of_opaque`), so a secret contains an opaque node the attacker cannot reach
  (`not_mem_xSecrSet_of_opaque`, `exists_opaque_of_mem_xSecrSet`). That is what makes the pieces'
  case precise: a piece's head is a symbol of the rewrite rule, so what has to be reached are the
  **old** nodes at its leaves, and the public case above is the one where there are none.
* **And the two ways an opaque node is discharged are in place**: a constraint asks for it
  (`xDedPrec_of_ded` — the constraint is a fact of `𝒞`, so its variable is a recipe) or an
  environment rule of `Φ^𝒩` already has it as its value (`xDedPrec_of_rule`). Those are exactly
  what `Imitate` and `Project` leave behind, and `xDedPrec_of_opaque_met` /
  `not_mem_xSecrSet_of_opaque_met` compose them with the structural step: **a node whose opaque
  parts the phase has met is no secret**. That is the shape the derivation-level half has to prove
  of a refinement's pieces.
* **What is left is the derivation-level half**: a pattern piece whose head is *not* public. The
  constraint `X ▷? xμ` the refinement leaves is processed by the pre-resolution phase — `Imitate`
  splits it while the head is public, and on a non-public head either `Project` meets it with an
  environment rule, whose recipe is `⪯ X ⪯ M`, or the branch dies (`XStep.fail`, whose premise is
  exactly a constraint on a non-public head that no rule meets). That step is about the phase, not
  about one system, and it is the one thing the bound still waits on.
* **The lemma**: a node a refinement creates — a strict subterm of the pattern `xμ` substituted for a
* **And the other way out: make `ℓ` monotone (17 October 2026).** The last number is the `ℓ`-drops
  rather than `ℓ(Σ₀)` only because `ℓ` can rise — at a phase dropping the first component the
  thesis' own `Relate` remark lets `Secr` grow. Extending clause (ii) of `Secr` so that it reads the
  **records** of `σ` as well as the constraints of `𝒞` removes that: a node inside a record is no
  secret, permanently, records being substituted along and never removed. The load-bearing lemma is
  proved (`Procedure/TermSize.lean`, section `StImg`): **every node a substituting step leaves is an
  old node's image or sits inside a record it writes** — `xStImg` is that set,
  `subterms_subset_xStImg` closes it under subterms, `xStSys_subset_xStImg` reduces the inclusion to
  the step's own block, and the two `Context` rules discharge it with no condition on the unifier
  (`xStSys_subset_xStImg_context₂`, `xStSys_subset_xStImg_context₁`), the normality conditions being
  the images of the `tᵢ` by `lᵢμ = tᵢμ` (`ls_mem_xStImg`) and the constraints asking for the holes'
  variables inside them. `Context-1`'s reduct is the one hypothesis left (`block₁_mem_xStImg`): a
  node of some `lᵢ`, which is the subterm property, or a rule to be shown discardable. Then
  `sl ≤ ℓ(Σ₀) ≤ (nPars(Σ₀)+1)·|Σ₀|¹_st` and the size bound closes without the derivation-level half.
* **And the count that uses it is proved (17 October 2026).** `ℓ` is constant along a segment by
  construction, so it can only rise at a separator, and each `ℓ`-separator spends a unit of it:
  given a bound `B` on what **one phase** adds to `ℓ`,
  `sl ≤ ℓ(Σ₀) + (narr(Σ₀) + c(Σ₀))·B` (`levelDrops_le_of_termRunS`), and the whole bound is then
  read at the input (`ncard_xStSys_le_of_stdTermStar_of_rise`). So the size bound is down to **one per-phase
  inequality**, `ℓ(Σ') ≤ ℓ(Σ) + B`, and `xLevelSum_le_add` says what it needs: `lem:comp_ell` with
  a remainder, `ℓ(Σ') ≤ ℓ(Σ) + card(T)·(k₀+1)` where `T` is the set of secrets the phase adds. The
  nodes a phase creates are at most `|ℛ|_st` already (`lem:term_princ`'s last clause), so what has
  to be excluded is that an **old** node becomes a secret. Two things allow that today: a rule
  entering `Φ^𝒩` without having been in it — the case the proof of `lem:term_princ` points out,
  which disappears if `Secr`'s witnesses are read over `Φ` — and the pieces of a refinement
  pattern, which the record clause above excludes by construction.
* **And `k₀` is an invariant of the derivation**, so the per-phase bound is read at the input too:
  only a `pub` item publishes a parameter and no rule of the procedure writes one, so `nPars` is
  unchanged by a pre-resolution step, by `Discard`, by `Narrowing`'s replacement and by each of the
  five main rules (`nPars_of_prioStar`, `nPars_eq_of_side`, `nPars_eq_of_phaseAt`), hence along a
  segment and a whole run (`nPars_eq_of_termSeg`, `nPars_eq_of_termRunS`). With the rise read as
  `c` new secrets worth `k₀+1` levels each,
  `sl ≤ ℓ(Σ₀) + (narr(Σ₀)+c(Σ₀))·c·(nPars(Σ₀)+1)` (`levelDrops_le_of_termRunS_pars`), and the size bound is
  **exactly** the statement that a phase adds at most `c` secrets for some `c` read at `ℛ`
  (`ncard_xStSys_le_of_stdTermStar_of_secrets`).
* **And nothing else is read at the derivation (17 October 2026).** `P` and `Q` were still
  hypotheses about the systems the derivation passes through; they are now proved by a **bootstrap**
  along it: the run to the previous system bounds the frame by `card(Φ₀)+σ` and the unresolved
  variables by `nres(Σ₀)+((σ+1)P+σ)·|ℛ|_st`, and one phase more adds at most one rule and
  `|ℛ|_st` variables (`xKnowSize_le_succ_of_phaseAt`, `xNres_le_add_of_phaseAt`), which is the slack
  the two bounds carry. So the counted run exists outright
  (`exists_termRunS_of_stdTermStar_of_rise`) and the size bound reads
  `|Σ|¹_st ≤ |Σ₀|¹_st + (narr(Σ₀) + (σ+1)(P+Q+P|ℛ|_st) + σ)·|ℛ|_st` with every quantity read at
  `Σ₀` and `ℛ` (`ncard_xStSys_le_closed_of_stdTermStar`). **The one thing left is `c`: a phase adds
  at most `c` secrets.**
* **And the filter is gone (17 October 2026): `Secr` is read over `Φ`.** That was the first of the
  two things that let an *old* node become a secret, and it is now out of the definition
  (`xSecrSet`, `Procedure/TermMeasure.lean`): the witness rule need only be a rule of `Φ`, its value
  narrowable or not. What it cost is one new case of property (P′): the induction of `lem:secrets`
  walks down inside a value by **deducing** it, which only a rule of `Φ^𝒩` allows, so a rule of `Φ`
  is taken apart by hand (`xSecrCases_of_isProperSubterm_rule`) — a node of the substituted value is
  the image of a strict node of the value, which is clause (a) at the rule itself, or it lies inside
  a record, and then the constraint covering that variable (stratification, strict at a constraint
  by `xPrecS_of_xRule`) **is** a fact, so the old analysis applies to it and
  `XSecrCases.trans_xPrecS` carries its three cases back.
* **What it bought.** Hypothesis (4) of `lem:secrets` is now trivial — a rule of `Φμ` is a rule of
  `Φ` substituted (`mem_know_of_mem_xSubstFo`) — so `lem:subst_phiN` and the condition that `narr`
  has not moved both drop out of the third component: `xLevelSum_le_substFo` is unconditional, and
  `xLevelSum_le_project`, `xLevelSum_le_of_block`, `xLevelSum_le_context₂`,
  `xLevelSum_le_context₁`, `xLevelSum_le_relate` and `xLevelSum_le_of_block_rule` lose their
  `narr`-equality hypotheses, and with them the `xNarrSet` inclusions each had to supply. The replay
  case needs no case analysis at all (`xSecrSet_subset_of_replay`), `XSecrCases` and `XSecrWit` lose
  the normality conjunct, and the computable twin drops its `normBasedTest` (`ruleSecrets`,
  `Compute/LevelTest.lean`) — the thirteen examples answer as before.
* **§4.6's size bound is proved (18 October 2026).** The last case went in: a `Narrowing`
  carries the secrets along its own map — the replacement followed by the unifier — and
  `xSecrSet_narrowing_subset` says every secret of its target is the image of a secret of the
  source, up to two bounded sets: the nodes of `ℛ` the unifier instantiates, and the source nodes
  the replacement **moves**, which contain the redex and are therefore narrowable
  (`mem_xNarrSet_of_mem_subterms`), so at most `narr(Σ)` of them. The proof is the two analyses of a
  node of `(synRep(t₀ i))μ` (`subterms_subst_cases`, `subterms_synRep_cases`): the image of a strict
  node of the value — a secret of the source, its clause (ii) vacuous at a pre-resolved system and
  its clause (iii) the replay read backwards at the *same* recipe; a node of the reduct; or a node
  inside a record `μ z`, where either the replacement fixes the value, so `z` is one of its
  variables and stratification covers it by a constraint `X ▷? z` with `X ≺ M₀` whose image carries
  `μ z` — killing the secret by its own clause (ii), or by (iii) when the node *is* `μ z` — or the
  replacement moves the value, so the redex is a node of it and `MguClosed` puts the node at `pμ`
  for `p` a node of the redex or of `l`, which is a node of `ℛ`, or `lμ` through the unifier, or a
  strict node of the value again.
* **So the per-phase inequality holds with no condition**
  (`xLevelSum_le_add_of_phaseAt`): `ℓ(Σ') ≤ ℓ(Σ) + (|ℛ|_st + 2·narr(Σ))·(k₀+1)` at **every** phase,
  the other four main rules and the priority rules raising nothing. The chain then closes:
  `levelDrops_le_of_termRunS_le` (the drops are `ℓ(Σ₀) + narr(Σ₀)·B`),
  `separators_le_of_termRunS_closed`, `exists_termRunS_of_stdTermStar_closed` (the bootstrap for
  the frame and the variables) and **`ncard_xStSys_le_closed_of_stdTermStar`**, which is the size bound:
  ```
  |Σ|¹_st ≤ |Σ₀|¹_st + (narr(Σ₀) + (σ+1)(P + Q + P|ℛ|_st) + σ)·|ℛ|_st
  ```
  with `B = (|ℛ|_st + 2·narr(Σ₀))·(k₀+1)`, `σ = narr(Σ₀) + c(Σ₀) + ℓ(Σ₀) + narr(Σ₀)·B`,
  `P = (card(Φ₀)+σ+1)|ℛ|_st` and `Q = nres(Σ₀) + ((σ+1)P+σ)|ℛ|_st + |ℛ|_st`. Every quantity is read
  at the input system and at `ℛ`, and the only hypotheses left are the four arithmetic ones naming
  `B`, `σ`, `P` and `Q`. **Layer 8 is closed.**

**Step 4, done (18 October 2026): read the whole chain at the derivations the procedure makes.**
the size bound was proved of `XStdTermStar`, whose phases took their rules in `ℛ` *itself* — and §4.1's rules
ask the rule's variables to be fresh for the system (`XMainStep`'s `hlfresh`), so a fixed finite
`ℛ` is a restricted class of derivation and not the chapter's. The decoupling finding 144 made for
`prop:terminaison` is now made for the size side too: the chain's own relations — `XTermPhaseAt`,
`XTermRunP`, `XTermSeg`, `XTermRunS`, `XStdTermStar` — read their step at `renClosureInj ℛ` and
every quantity at the finite `ℛ`, so `ncard_xStSys_le_closed_of_stdTermStar` keeps its statement
and applies to a derivation of the procedure. Three mechanisms carry it and no proof was redone:
the measure-side reads are the equalities `section Closure` already proves
(`xNarrSet_renClosureInj`, `xLevelSum_renClosureInj`, `closedRed_renClosureInj_iff`); the fourth
component goes through the `exists_matcher_context₂/₁_renClosureInj` finding 144 left ready; and
the three bounds that count the step's *rule* — the dag it adds, the levels it adds, the variables
it imports — are applied at the **singleton** rule set holding the copy, which is all those
statements ask of a rule set, with `xStRules_singleton` and
`ncard_subterms_le_xStRules_of_mem_renClosureInj` turning the copy's own dag back into `|ℛ|_st`: a
renaming puts no node a rule does not have (`subterms_subst_of_isRen`).

With that, **`prop:resume`'s first clause is assembled** (`exists_xSatBy_bounded`,
`Procedure/Resume.lean`): the bound reads along a standard derivation
(`ncard_xStSys_le_closed_of_stdStar_renClosureInj`, the plank's opening `Discard` run lowering every
quantity it names), the witness half reads at the injective closure
(`exists_xSatBy_small_renClosureInj`), and the two compose into a solution whose dag is bounded by
an explicit polynomial in the input's own. None of this is on the tool's critical path — §4.6 is
the complexity section and the verdicts rest on §4.1–§4.5 — but it is what the chapter's own
`prop:resume` claims, and the bound is now evaluated rather than left at the system the derivation
reaches.

**And it asks a derivation two of the four conditions, not all four** (finding 166): the
reservations and the stopping condition are what `lem:term_princ` spends on the *measure*, and the
count never reads them, so the phase relation it runs on is `XSizePhase` and what is left to
deliver is `XCtxSideOwed` — the zone-end position the enumerators already cut at (6d) and
`Context-1`'s clause (3) — and that no phase takes `Discard` as its main rule, which the search
never does. Both are properties the enumerators were built to have (6d, 6e); the two conditions
that are *not* asked are the ones nothing has delivered yet, the reservations being a choice of
fresh names the semantic construction has still to make.

**And the enumerated derivations discharge the first for four of the five rules** (finding 167,
`Compute/Size.lean`): a step covered by one of the four that add no environment rule has §4.5's
readings at the derivation's own step, the covering read at the identity renaming and the reading
carried back along the covering's renaming. `Context-1` is blocked by two premises of
`XTermSide.context₁` that are **unconditional** where everything else about that rule is
conditional — a `Discard` step out of the phase's pre-resolved system and its position — which a
phase that dropped a component need not have, which is why 6e's measure lemma goes through the cut
reading instead, and which the size count never reads. So the count now reads exactly that weakening —
`XTermSideW`, `XTermSide` with those two premises dropped, kept by §4.5's measure proof and unused
by the count — and the size bound asks `XCtxSideOwedW`, which a step covered by one of the four discharges
outright (`xCtxSideOwedW_of_mainCovered₄`). `Context-1` closes **at the search's own derivation**
rather than at the construction's: `decideFrom` walks the enumerators' outputs, so the step is the
enumerated one, its cut is the split the reading is stated at, clause (3)'s run is at that cut and
the discardability is `context₁Data_disc` — every phase the search takes is a phase the count reads
(`xSizePhase_of_mainSteps₄`, `xSizePhase_of_context₁Data`). So the verdict's claim is now `GoodT`,
one `Discard` run and then phases of `XSizePhase` (`decideSys_foundT`; `Good` and the tool's
soundness are unchanged, through `GoodT.toGood`), and **the size bound applies to the system the decision
finds** (`ncard_xStSys_le_of_decideSys_found`). For the *construction's* derivations the case still
waits on the covering reporting the derivation's own cut, which the construction knows because it
moved the step to the zone end (6d).

**So `prop:resume`'s first clause is proved at the tool, unconditionally** (`Tool/Decide.lean`):
the size bound applies to the dag of the system a positive verdict exhibits
(`ncard_xStSys_le_of_decideTool`), §4.1.1's construction there is a solution of the input whose dag
is at most that plus a vertex per variable read (`small_sol_of_decideTool`), and with what `unsat`
means (6b) the two halves give the clause with no verdict in the statement and **nothing assumed of
any derivation** — a satisfiable input has a solution whose assignment uses only the alphabet the
clause allows and whose dag is bounded by an explicit polynomial
(`exists_small_sol_of_sol`). **And the same at any signature, with no tool in it**
(`exists_small_sol_of_sol_enum`): the construction's derivations have the count's phases too, since
a `Context-1` step now *reports* what the count needs (`XCtxOwed₁`, handed over by
`exists_context_step_covered` with the cut it made its block at and carried by
`XStdEnum.phaseCtx₁`), so finding 167 is closed and §4.6's first clause rests on `prop:completude`,
the size bound and §4.1.1's construction alone.

Clause (ii) of `Secr` and this lemma are the chapter's version of the replacement argument of
Rusinowitch and Turuani (a normal attack never decomposes a term the attacker built himself); theirs
is semantic, a minimal attack with a non-protocol subterm replaced by a constant, and bounds the
attack substitution directly by the protocol's dag, where the thesis bounds the procedure's systems
and derives the witness from them (`prop:resume`). If the lemma fails, the fallback is theirs: §4.6
needs only the solution-guided derivation of completeness, along which every node is a pattern of the
solution's values, together with an independent small-solution theorem.

**The thesis says all of this** (16 October 2026): `lem:term_raffine` states the no-rise cases and
names the refining phases, `prop:terminaison`'s second clause reads `|Σ|¹_st ≤ |Σ₀|¹_st +
(narr(Σ₀) + u)·|ℛ|_st`, and §4.6 reduces the size bound to a polynomial bound on `u`. The remark after the
proposition now carries Step 3 as well: it defines a segment, proves that a refining phase of one
drops the fourth or the fifth component — naming the second branch, which a quick reading passes
over — shows that the fourth never rises inside a segment and that the fifth rises by at most
`|ℛ|_st` and not at all at a phase that refines nothing, concludes that a segment has at most
`nmatch(Σ) + nres(Σ) + nmatch(Σ)·|ℛ|_st` refining phases with no conditional remainder, reads the
whole derivation as `u ≤ (σ+1)·(P + Q + P·|ℛ|_st) + σ`, splits the frontiers into their three kinds
with the first two at most `narr(Σ₀)` and `c(Σ₀)`, brings `P` and `Q` back to the input and to `σ`,
and states the explicit polynomial with `s_ℓ` as its only free quantity — which §4.6 now cites in
place of its old bound on the refining phases.

## What the algorithm rests on, and what it does not

§4.6 is the **complexity** section (`sec:algo_NP`, procedure.tex:7406). The algorithm needs nothing
from it. Both clauses of `prop:resume` are *wrappers*: clause 1 is "satisfiable, and the witness is
small", clause 2 is "not included, and the witness is small", and stripping the bounds leaves the
propositions below, all of them earlier in the chapter.

| what the tool does | what it rests on | where |
|---|---|---|
| answers `satisfiable` | Prop 4.5(1), a resolved system is satisfiable · Prop 4.12, correctness | §4.1 (`sec:proc_decision`) · §4.2 |
| answers `unsatisfiable` | Prop 4.30, completeness | §4.4 |
| terminates | `prop:terminaison`(1) at a computable measure (`measT`), the oracle by Prop 2.8 (`mu`) and the unifier by §2.2's measure — **done** | §4.5 · §2.2 |
| prints the witness | Prop 4.5(1)'s construction, `canonFrom` — **done** (`canonSol_spec`) | §4.1 |
| and §4.6's **second** clause | `prop:resume`(2)'s forward reading: non-inclusion gives a witness — weakly solving the first system with the test appended, of polynomially bounded dag, with the clause's own symbols, and satisfying its alternative — **done** (`exists_small_sol_alternative_of_not_incl`, finding 172, pinned), the three disjuncts being the three branches of the leaf test | §4.6 |
| and the witness is **small** | `prop:resume`(1): the size bound at the system the verdict exhibits and §4.1.1's construction there — **done** (`small_sol_of_decideTool`; with what `unsat` means, `exists_small_sol_of_sol`, and at any signature `Compute.exists_small_sol_of_sol_enum`), and with the polynomial **given** rather than named, a polynomial in the input's size alone (`exists_small_sol_of_sol_poly`, finding 170, pinned) | §4.6 |
| answers S-equivalence | Prop 4.5(**2**), the inclusion criterion — the **refuting** half (`Tool/Equiv.lean`, `Tool/Refute.lean`) and the **including** half (`Tool/Include.lean`), layer 7 | §4.1 |

`sol_iff_exists_resolved` is the one thing in `Criterion.lean` that looks like §4.6 content and
isn't: it formalises §4.6's *opening sentence*, and its proof calls completeness and
`sol_of_resolved_stdStarW` — `prop:completude`, `prop:syst_resolus`(1) and `prop:correction`. It is a convenient statement to
specify the tool against, never an ingredient.

So the **inclusion criterion the S-equivalence mode needs is `prop:syst_resolus`(2) = Prop 4.5(2)**,
which sits at procedure.tex:568, in the chapter's first section — not `prop:resume`(2). Findings
134–137 attach to Prop 4.5(2); `prop:resume`(2) is off the tool's critical path altogether, and so
was finding 120's polynomial bound until the verdicts started carrying it: the bound is still not
needed for a verdict to be *right*, but it is what makes the positive one say the witness is small
(the table's new row), which is `prop:resume`(1) and the half of §4.6 the tool can state.

**One test pair per sort.** Finding 136's coercions `h_τ : τ → τ*₀` exist to make a *single* test
pair adequate in a sorted signature. A tool that appends the test itself should append one pair
**per sort** and skip the chapter's condition (*) entirely: that is what chapter 3's `SEquiv`
already quantifies over, and it removes a hypothesis on the input signature instead of imposing
one.

**Three of the four assumed conditions are discharged by implementing — and layer 6 says what
each costs.** `exists_finite_cover_stdStar` assumes four things of a derivation. §4.1's
**reservations** are discharged by a fresh-name supply avoiding the reserved set and a names lemma
per enumerator (6c, done). The **stopping condition** is something the search *implements* (6a), with
`lem:comp_std` keeping it complete (6b, done). "No phase takes `Discard` as its main rule" holds because
the search never does. The `Context` rules' positional condition is the enumerators' cuts (6d,
done). `Context-1`'s `Discard` order is imposed as the thesis' clause (3) asks, the measure lemmas
spend it, and its claim that the rule such a phase adds is then discardable is proved, `def:theorie_st`'s subterm property excluding the closed right-hand sides that would break it (6e, done).

## The decisions taken

**Verified as you go, rule by rule.** Layers 0–2 are finished with their proofs, and then each rule's
enumerator is built together with its soundness proof before the next one starts. Nothing is
runnable until all ten are done, and no intermediate state has an untrusted gap.

**Both halves: satisfiability and S-equivalence.** The tool parses a problem file and decides
satisfiability; a second mode appends a test pair per sort and runs the inclusion criterion. The
second mode needs **Prop 4.5(2)** instantiated, which is independent of layers 0–4 and can be
finished alongside them.

So the order is: layer 0, layer 1, layer 2 — **all three done** — then the ten rules of layer 3 one at a time, then
layer 4 and the tool's satisfiability mode, with Prop 4.5(2)'s instantiation folded in wherever it
fits and the S-equivalence mode last.

## Sizes, and the two orders they can be built in

| layer | lines, executable only | lines, with the refinement proof |
|---|---|---|
| 0 Core | ~300 | 270 (actual) |
| 1 Rewrite | ~200 | 813 (actual) |
| 2 Unify | ~300 | 934 (actual) |
| 3 Steps | ~700 | ~3000 |
| 4 Search | ~200 | ~600 |
| 5 Tool | ~500 | ~500 |
| | **~2200** | **~6700** |

Layer 2 came in well under its estimate for the reason the fourth bullet above gives — two of the
four conventions were already theorems about most general unifiers, and the dependent matching was
confined to two helpers instead of being spread through the recursion. Layer 0 came in under the
estimate because the `noncomputable` markers were spurious and the
`Set`-level instances were abandoned rather than fought for; layer 1 came in over it because the
dependent cast at an `app`/`app` pair forces the list-of-equations shape, and because *nothing is
missed* — the half of each statement that a tool actually needs — costs as much as soundness.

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
