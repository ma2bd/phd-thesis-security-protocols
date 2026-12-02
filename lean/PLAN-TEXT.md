# Rewriting chapter 4 to describe the procedure

*Plan written 21 October 2026, after the user authorised the algorithm to diverge from the thesis'
rules and asked for the text to be brought onto the new algorithm. `PLAN-CH4.md` records what the
algorithm now **is** and carries the table of departures; this file is the plan for saying so in
`procedure.tex`.*

## The obstacle, and why it is smaller than it looks

The procedure needs **positions**: "the item in hand" is the head of `fresh`, and `Coalesce`'s
partner stands *behind the frontier*. The thesis has no positions. `def:SCE` makes a system a
**quintuple of finite sets**,

```
Σ = Φ ; Ψ ; 𝒞 ; 𝒩 ; σ
```

and the only order it carries is the *arity* of a constraint's variable — which is a number, so it
orders constraints only partially. The Lean, by contrast, has used an **ordered list of items** from
the start: one list, nine kinds of item (`pub`, `ded`, `eq`, `neq`, `know`, `eqn`, `norm`, `solFo`,
`solSo`), with `Φ`, `Ψ`, `𝒞`, `𝒩` and `σ` read off it as *projections* — `xFactsSyn`, `xEqv`,
`xDed`, `xNorms`, `xSolved`. So the representation the text would move to is not new: it is the one
the development's 4,221 `Procedure/` declarations are already phrased over, and the text is the only
place the quintuple survives.

The raw footprint looks forbidding — across 7,884 non-comment lines, `\Phi` 672, `\Psi` 383,
`\calC` 510, `\calN` 332, spread evenly over the five sections:

| section | lines | Φ | Ψ | 𝒞 | 𝒩 | total |
|---|---|---|---|---|---|---|
| 4.1 Decision procedure | 2025 | 176 | 113 | 115 | 75 | 479 |
| 4.2 Soundness | 2149 | 178 | 109 | 203 | 117 | 607 |
| 4.3 Completeness | 1896 | 120 | 111 | 46 | 30 | 307 |
| 4.4 Termination | 1936 | 183 | 46 | 140 | 107 | 476 |
| 4.5 NP algorithm | 402 | 15 | 4 | 6 | 3 | 28 |

**But almost none of those occurrences has to change.** If `Φ`, `Ψ`, `𝒞`, `𝒩`, `σ` are *defined as
projections* of the ordered list, then every sentence that reads a component — "`(M ▷ t) ∈ Φ`",
"`var¹(𝒞)`", "`t ∈ 𝒩`" — keeps its meaning verbatim. What has to change is only where a system is
**constructed** from five independent sets, or where their independence is used:

| site | count |
|---|---|
| bindings of a system to its components | **80**, all swept to `comp(Σ) = (Φ,Ψ,𝒞,𝒩,σ)` |
| `\var(Φ;Ψ;𝒞₀;𝒩;σ)` — `var` of a list of components, sometimes modified ones | 8, left alone: not the projections of any system |
| sites that **construct** a system from components | **10**, the substantive remainder: the ordered representation leaves them owing an order |

The bindings came in four shapes, and only the first was obvious: the bare
`Σ = Φ;Ψ;𝒞;𝒩;σ`; bindings with *specific* component values (`Σ₀ = Φ₀;∅;𝒞₀;∅;{}`); bindings
embedded in a derivation chain, where the binding sits mid-expression rather than filling its own
math span; and one whose separators were mixed. The last of these turned up a **pre-existing typo**
at line 686 — `Φ';∅;𝒞';∅,{}`, a comma for the fourth separator — which the sweep's own pattern is
what exposed.
| definitions | 15 |
| "finite set" of a component | 5 |

That is the real size of the job.

## Stages

Each is one commit, built and checked (294 pages, 0 errors, 0 overfull `\vbox`, 0 undefined refs,
overfull `\hbox` at 58), in this order.

1. **The system is an ordered list of items.** Rewrite `def:SCE`: one list, the nine kinds, and
   `Φ`, `Ψ`, `𝒞`, `𝒩`, `σ` as projections, named by `comp(·)`. State that the order is what gives a
   constraint its arity — agreeing with chapter 3's intrinsic `ar(X)`, not redefining it. Sweep the
   openings. **Done** (`db5733d`, `4522ef3`). The seven construction sites remain: a system built
   from five components does not determine the order, and each has to say where its new items go.
   That is where stage 3 will meet them, since they are mostly rule statements.
2. **The procedure.** A new subsubsection of §4.1: the three segments, what each claims, the moves,
   and the reading that `Σ` is their concatenation. The newness criterion — a new instance of a rule
   must read something new — with the census of §3c as its justification. **Done** (`d998c2e`).
   Placed after the **rule tables** and before "Standard derivations", not after "Principle of the
   procedure" as this plan first said: the newness remark speaks of the rules' premises, so the
   rules have to exist first.
3. **The rules, with one position.** In "Transformation rules": each pre-resolution rule's principal
   item is the item in hand, `Coalesce`'s partner behind the frontier. The *which-item* search
   disappears from the statements rather than being forbidden by a side condition.
4. **Phases and the algorithm.** Rewrite "Standard derivations": saturation is "nothing new in
   hand"; a phase ends when the middle segment empties; the two-phase shape — apply rules while any
   applies, then drain from a frontier reset — and the frontier reset is where every main rule is
   safe, `Narrowing` being safe nowhere else.
5. **What the frontier costs.** The three ways a rule can reach behind the frontier and the bound on
   each; and the remark that `Discard`'s clause (3) is fusable into `Context-1`.

Stages 1–2 are the ones everything else refers to. Stages 3–5 are local to §4.1's rule and
derivation material and do not touch §4.2–§4.5.

**All five stages are applied.** The chapter now carries the ordered representation, the procedure,
the one-position restriction, the two-phase algorithm and the fusion that retires clause (3).
294 → 298 pages; 0 errors, 0 overfull `\vbox`, 0 undefined refs throughout; overfull `\hbox`
58 → 62, all of it from stage 1's projection clause being wider than the abbreviation it
replaced.

What stage 3 chose, and why it matters for the rest: the rules were **restricted, not
restated**. `tab:proc_rules1` and `tab:proc_rules2` still define `⟹`, and a step at the item in hand is a step of it by
construction, which is why §4.2–§4.5 needed no revision at all — the same arrangement the
formalisation uses, where `XStep` is the chapter's relation and the one-position forms are
shown to be steps of it. Had the tables been rewritten into the positional form instead, every later
section would have had to follow.

## What this plan does *not* do

It does not re-prove anything in §4.2–§4.5 over the new representation. Those sections read the
components through the projections and are left as they stand; where a proof uses that the
components are *independent sets* rather than parts of one list, that is a place the stage-1 sweep
has to find, and the five "finite set" sites are where to start looking.

Nor did it originally state completeness, §3f having framed it as a comparison of leaf sets. That
framing was the user's correction: what matters is `prop:completude`, the *algorithm's*
completeness, and against that question the restriction costs nothing, because `retire` carries no
guard during the rules. `PLAN-CH4.md`'s §3r records the correction and §3s the proof
(`exists_inHandDeriv_of_stdStar`), and the text's remark after `prop:completude` now says so. So
there is nothing here to name as open: the chapter states soundness into its own relation, the
phases, the termination, and completeness as **inherited**.

## Terminology, settled

Three names went, each because it was doing no work.

| was | is | why |
|---|---|---|
| the **system with its position**, a triple whose concatenation is a system | the **system**, carrying two frontiers | two notions with a map between them, where one does |
| the **procedure** | the **procedure**, working on the **item in hand** | the content is the frontiers and the item in hand; the extra noun only had to be kept in step |
| `XInHandStep`, `XInHandStar`, `XInHandRun`, `XInHandDeriv`, `XSegLt`, `runAll` | `XInHandStep`, `XInHandStar`, `XInHandRun`, `XInHandDeriv`, `XSegLt`, `runAll` | so the formalisation says what the text says |

What **kept** its name: `XSeg`, `Procedure/Segments.lean`, `Compute/Segments.lean`,
`Tool/SegPins.lean`, `segPreSteps`. "Segment" is the text's own word — a system is cut into three
consecutive segments — so those names already agree with it. And the ordinary English uses of
"scan" elsewhere in the development stay: `Tool.scanDecls` scans declarations,
`Compute/Rewrite.lean` scans a list, `Tool/Witness.lean` and `Tool/Equiv.lean` scan a system. A
blind sweep would have renamed those too.

Three things the build caught rather than the author:

* `XSegLt` → `MeasLt` collided with the `MeasLt` of `Procedure/Progress.lean`; it is `XSegLt`.
* renaming `hscan` → `hrun` **shadowed** the `hrun` the induction already binds, in two proofs,
  which turned `XPreStar.trans` into nonsense; those are `hmv`.
* "procedure" is five characters longer than "scan", which pushed six lines past the column limit.

## Revision (28 November 2026): retiring the three segments for the pending set

Stages 1 and 5 stay — the ordered sequence of items with `comp(Σ)`, positional arities, the
two-level priority order, the localised stopping condition, the localised clause (3), and
`Context-1'`. Stages 2–4's three-segment presentation (`\segs{S}{F}{T}`, `push`/`retire`/`rewind`,
and the two-phase rules-then-drain algorithm) are replaced by **Design (A)'s pending set**
(`PLAN-CH4.md`, "Item 3, design (A) validated"):

* **`def:SCE`**: drop the frontiers paragraph (`\segs{S}{F}{T}`); keep the ordered sequence and
  `comp(Σ)`.
* **`subsec:inhand` & `def:step_inhand`**: state pre-resolution over `(Σ, P)` where `P` is the
  finite set of pending constraint variables — sweeping the leftmost pending constraint (`Coalesce`
  against any partner on the same term → `Imitate`/`Project`/`Fail` on an application → remove from
  `P` on a bare variable with no partner) — together with the single syntactic re-opening clause on
  unifying steps (`x ∈ supp(μ)` re-opens its constraint; newly created constraints are born
  pending). The invariant `I(Σ, P)` makes `P = ∅` coincide with `def:syst_particuliers`'s
  pre-resolvedness directly.
* **`subsec:algorithm`**: drop the drain, `\segs{\emptyset}{\Sigma_0}{\emptyset}`, and the
  `Narrowing`-at-reset remark; the executable (`decide-constraints`) runs this exact pending-set
  sweep.
* **`book/macros.sty`, `book/edition.tex`, `lean/doc/`**: remove `\segs`, update the edition note,
  and update `Doc/InHand.lean` and `Doc/Notation.lean` to match the pending-set declarations.

## Ledger

| commit | stage | what the text now says |
|---|---|---|
| `ef5cda4` | 11 | **Target-guided three-rule pruning and early refutation for solution inclusion.** Added a fourth item to the pruning remark in `subsec:algorithm` (`book/procedure.tex`) describing the heuristic conflict check against the target system `Σ₁'`: when the partial recipes `σ` or equations `Ψ ∪ P_eq` conflict with `Σ₁'`, invoking the 3-rule satisfiability procedure either produces an immediate sound refutation or prunes an unsatisfiable 5-rule subtree (complete because every intermediate system of `prop:completude` carries a strong solution). Updated `book/edition.tex`. Backed by `Procedure/{Resolved,Rename}.lean`, `Compute/{Enum,Prune,Leaves,Carry}.lean`, and `Tool/{Include,Main,Cli}.lean` (`--include`). |
| `54da266` | 10 | **Search-space prunings in `subsec:algorithm` and case 2 of `lem:comp_prio`.** Documented leftmost-equality restriction on `Constrain`, confluent early consistency pruning (`eqTest`/`neqTest`/normality), and cross-branch memoisation (`UnsatCache` for satisfiability, `FindCache` for solution inclusion / S-equivalence) in `book/procedure.tex` and `book/edition.tex`. Backed by `Compute/{Search,Decide,Prune,Leaves}.lean` and `Procedure/Complete.lean`. |
| `4a53770` | 9 | **Eliminate unbound variables from chapter 4 rule tables.** Replaced free component names (`Φ`, `Σ`) in `tab:proc_rules1` and `tab:proc_rules2` (`Project`, `Fail`, `Narrowing`, `Context-1`, `Context-2`, `Relate`, `Discard`) with explicit bindings on the sequence `Γ₁ Γ₂` / `Σ`, introducing the shorthand `𝒞_▷(Γ₁)` and `M ▷_Δ t` in §4.1. |
| `2916248` | 8 | **Full positional-arity refactoring across chapters 3 and 4.** Removed static arity from $\calX^2$ in `book/specification.tex` (`def:sci`, `def:sat`, `tab:sem_symb`, `tab:div_symb`, examples, proofs) and `book/procedure.tex` (`def:SCE`, `def:solutions_sce`, `def:ordering`, `tab:proc_rules1`, `tab:proc_rules2` with prefix-legality premises matching `XRecipeOpen`/`xCovered`, `def:syst_particuliers`, subsumption, $\sar(\Sigma)$, and all proof sites in §4.2–§4.4 including `lem:ordering`, `lem:phi_strat`, `lem:comp_project`, `lem:comp_fail`, `lem:preres_nounif`, and `lem:term_princ`), and updated `book/edition.tex`. Matches `Specification/{Constraints,Symbolic}.lean` and `Procedure/{Extended,Arity,Main,Rename,TermMeasure}.lean`. |
| `f8a8d1c` | 7 | **Pending-set pre-resolution `(Σ, P)` replaces the three segments and drain.** Dropped `\segs{S}{F}{T}` from `book/macros.sty` and `def:SCE`; rewrote `subsec:inhand`, `def:step_inhand`, and `subsec:algorithm` around `(Σ, P)` with invariant `I(Σ, P)`, leftmost-pending selection (`Coalesce` → settled-variable drop → `Imitate`/`Project`/`Fail`), syntactic re-opening on unifying steps, and direct pre-resolvedness at `P = ∅`; updated `book/edition.tex` and `lean/doc/Doc/{InHand,Notation}.lean`. Backed by `Procedure/PreSweep.lean`, `Compute/PreSweep.lean`, and `Tool/SweepPins.lean` (with `decide-constraints` running `pendSat` directly). |
| (this) | 6 | **The quintuple-shaped proof displays are licensed, and the correction to saying otherwise.** The previous commit's message said twelve of them "assert that the result is determined by its five components, which `def:SCE` no longer supports" --- wrong: §4.1's own abbreviations paragraph licenses exactly them, reading `(Φ;Ψ;𝒞;𝒩;σ)ρ` as the system those components project from. There are **61**, not 32, a first count having used a regex that stopped at a line break. What the rewrite *did* break is narrower and real: the rule tables now write `Coalesce`'s record `(X₂ ↦ X₁)` **in place of** the constraint, where the thesis' old table and its §4.3–§4.5 proofs both wrote `σ` unchanged --- internally consistent before, disagreeing after. One clause in the abbreviations paragraph covers all 61 sites instead of editing them, and `σ'` is what the proofs name where it matters. 298 pages, overfull `\hbox` unchanged at 64. |
| `8080c88` | 6 | **The separators now carry the algorithm.** `\segs{}` had four occurrences in the chapter: introduced, named, then unused, with everything that happens to the segments described in prose that said "behind the frontier" and never showed where the frontier was. Now 21. The four pre-resolution rules are **displayed** in segmented form, which is what makes the restriction legible rather than asserted; the three frontier moves get a display of their own, the point being that each leaves `S F T` alone; both phases name their states; the drain's check reads "`u` retires only if `S u` is still pre-resolved"; and the no-rewind argument says what it is about — *rewind* is used only at a phase boundary, where it empties `S` outright. Also fixed an imprecision the prose had hidden: the remark on `Narrowing` called two different states "a phase boundary", one with `S = ∅` and one with `S = Σ`. 298 pages, overfull `\hbox` unchanged at 64. |
| `c5f5754` | 5 | **Clause (3) is an ordering obligation.** Comparing the two `Context` rules' blocks shows it: `Context-1` is `Context-2` plus the rule it derives, `Discard` the converse. The text gives the fused rule `Context-1'`, sound because a step of it is `Context-1` then `Discard`, which leaves item (3) nothing to require. `Discard` stays. The rewind bounds this stage was also to carry are **deliberately not** in the text: the algorithm never returns the frontier, so they are not load-bearing. |
| `f6c0cc9` | 4 | **The algorithm, in two phases.** Run the rules while any applies, the frontier advancing and nothing claimed of the seen part; then drain from the frontier returned to the start, each item passing behind it once the check succeeds. The check asks nothing of a non-constraint and two local things of a constraint, both of which "no rule applies" gives — so in the drain every check succeeds and what it leaves is pre-resolved. Whence the procedure never returns the frontier, and the main rules go at the reset, where `Narrowing` is safe nowhere else. 296 → 298 pages. |
| `21041e2` | 3 | **The rules with one position, as a restriction.** `def:step_inhand` applies a rule of table 4.1 with the first item of `F` for the constraint it acts on, rather than restating the tables — which mirrors the formalisation, where `XStep` stays the chapter's relation. A step at the item in hand is a step of `⟹` by construction, so §4.2–§4.4 are untouched. The arity premises become positional. A remark separates `Coalesce`'s restriction (loses nothing) from `Project`'s rule search (cannot be restricted). |
| `d998c2e` | 2 | **The procedure.** The state is a triple `S \| F \| T` whose concatenation is a constraint system; `T` is unreached, `F` is new since the algorithm last passed, and `S` claims only that every instance of a rule reading it alone has been considered — not that its items are settled. None of the three moves changes the system. A remark carries the justification: of the 22 negative premises mentioning the system, 20 constrain a *name* and are immaterial up to renaming, and the two that remain are protected (`lem:inv_deduc_local`; `𝒩` only grows); `Discard` has none. Whence saturation as "`F` is empty". New macro `\segs`. 294 → 296 pages. |
| `89cf1eb` | 1 | **The rest of the bindings.** The first sweep matched only the bare shape; 24 further sites — specific component values, bindings embedded in a derivation chain, mixed separators — now name the projection too, seven reworded by hand. Fixed a pre-existing separator typo at line 686. What stays quintuple-shaped: 10 constructions (stage 3) and 8 `var(…)`-of-components. Overfull `\hbox` 58 → 62 across 87 reworded sentences. |
| `4522ef3` | 1 | **The openings name the projection.** `def:SCE` introduces `comp(Σ) = (Φ,Ψ,𝒞,𝒩,σ)` outright, and the 56 openings that used the `Σ = Φ;Ψ;𝒞;𝒩;σ` abbreviation say so. Two reworded by hand where the sentence had become a long inline run. The nine `var(…)`-of-components sites are a different idiom and left alone. Overfull `\hbox` 58 → 60: the clause is wider than the abbreviation. The tuple sits to the **right** of the operator, which typesets six hboxes better than the left. |
| `db5733d` | 1 | **A system is an ordered sequence of items**, nine kinds, with `Φ`, `Ψ`, `𝒞`, `𝒩`, `σ` named as its projections — which is what the Lean has always had. The order carries the arities: each parameter published once in index order, a constraint `X ▷? t` standing after exactly `ar(X)` of them, so chapter 3's intrinsic `ar(X)` is *agreed with* rather than redefined. The projection reading is what makes it cheap: every sentence that reads a component keeps its meaning, and so do the fifty remaining "let `Σ = Φ; Ψ; 𝒞; 𝒩; σ`" openings. New macro `\pubit`. |
