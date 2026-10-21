# Rewriting chapter 4 to describe the scan

*Plan written 21 October 2026, after the user authorised the algorithm to diverge from the thesis'
rules and asked for the text to be brought onto the new algorithm. `PLAN-CH4.md` records what the
algorithm now **is** and carries the table of departures; this file is the plan for saying so in
`procedure.tex`.*

## The obstacle, and why it is smaller than it looks

The scan needs **positions**: "the item in hand" is the head of `fresh`, and `Coalesce`'s partner
stands *behind the frontier*. The thesis has no positions. Definition 4.1 makes a system a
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

1. **The system is an ordered list of items.** Rewrite Definition 4.1: one list, the nine kinds, and
   `Φ`, `Ψ`, `𝒞`, `𝒩`, `σ` as projections, named by `comp(·)`. State that the order is what gives a
   constraint its arity — agreeing with chapter 3's intrinsic `ar(X)`, not redefining it. Sweep the
   openings. **Done** (`db5733d`, `4522ef3`). The seven construction sites remain: a system built
   from five components does not determine the order, and each has to say where its new items go.
   That is where stage 3 will meet them, since they are mostly rule statements.
2. **The scan.** A new subsubsection of §4.1: the three segments, what each claims, the moves, and
   the reading that `Σ` is their concatenation. The newness criterion — a new instance of a rule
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

## What this plan does *not* do

It does not re-prove anything in §4.2–§4.5 over the new representation. Those sections read the
components through the projections and are left as they stand; where a proof uses that the
components are *independent sets* rather than parts of one list, that is a place the stage-1 sweep
has to find, and the five "finite set" sites are where to start looking.

Nor does it state the completeness of the scan: `PLAN-CH4.md`'s §3f settled that the statement is
**semantic** — the scan reaches the same solutions, not the same systems — and §3q settled the
algorithm, but the theorem itself is not proved. The text should say what is proved (soundness into
the chapter's own relation, the phases, the termination) and name the rest as open, in the manner of
`doc/Doc/Open.lean`.

## Ledger

| commit | stage | what the text now says |
|---|---|---|
| `d998c2e` | 2 | **The scan.** A scan state is a triple `S \| F \| T` whose concatenation is a constraint system; `T` is unreached, `F` is new since the algorithm last passed, and `S` claims only that every instance of a rule reading it alone has been considered — not that its items are settled. None of the three moves changes the system. A remark carries the justification: of the 22 negative premises mentioning the system, 20 constrain a *name* and are immaterial up to renaming, and the two that remain are protected (`lem:inv_deduc_local`; `𝒩` only grows); `Discard` has none. Whence saturation as "`F` is empty". New macro `\scanst`. 294 → 296 pages. |
| `89cf1eb` | 1 | **The rest of the bindings.** The first sweep matched only the bare shape; 24 further sites — specific component values, bindings embedded in a derivation chain, mixed separators — now name the projection too, seven reworded by hand. Fixed a pre-existing separator typo at line 686. What stays quintuple-shaped: 10 constructions (stage 3) and 8 `var(…)`-of-components. Overfull `\hbox` 58 → 62 across 87 reworded sentences. |
| `4522ef3` | 1 | **The openings name the projection.** Definition 4.1 introduces `comp(Σ) = (Φ,Ψ,𝒞,𝒩,σ)` outright, and the 56 openings that used the `Σ = Φ;Ψ;𝒞;𝒩;σ` abbreviation say so. Two reworded by hand where the sentence had become a long inline run. The nine `var(…)`-of-components sites are a different idiom and left alone. Overfull `\hbox` 58 → 60: the clause is wider than the abbreviation. The tuple sits to the **right** of the operator, which typesets six hboxes better than the left. |
| `db5733d` | 1 | **A system is an ordered sequence of items**, nine kinds, with `Φ`, `Ψ`, `𝒞`, `𝒩`, `σ` named as its projections — which is what the Lean has always had. The order carries the arities: each parameter published once in index order, a constraint `X ▷? t` standing after exactly `ar(X)` of them, so chapter 3's intrinsic `ar(X)` is *agreed with* rather than redefined. The projection reading is what makes it cheap: every sentence that reads a component keeps its meaning, and so do the fifty remaining "let `Σ = Φ; Ψ; 𝒞; 𝒩; σ`" openings. New macro `\pubit`. |
