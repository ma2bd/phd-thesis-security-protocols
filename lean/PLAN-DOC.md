# The Verso manual: from reference to book

*Plan written 20 October 2026, after reading `doc/` end to end against the development. The manual
is accurate and it is navigable by search; what it is not is **readable in order**, and it stops at
chapter 4. This file is the plan for both. `PLAN-CH2.md` and `PLAN-CH4.md` are the per-file records
of what is proved; this one is only about the document.*

## What the manual is now

1,458 lines across thirteen files — `doc/Doc.lean` and twelve parts — carrying 191 `{docstring}`
references to **186 distinct declarations**, plus 28 names the *Notation* part cites in prose and
guards by name resolution.

| File | Covers | Entries | Lines |
|---|---|---|---|
| `doc/Doc.lean` | the spine: five libraries, the three build invariants, twelve `{include 0 …}` | — | 108 |
| `doc/Doc/Numbers.lean` | **the label-to-number index**, generated; 124 labels with their result, page and citation count | — | 160 |
| `doc/Doc/Notation.lean` | **the glyph glossary**: `Σ`, `Φ`, `Ψ`, `𝒞`, `𝒩`, `σ`, `▷`, `▷?`, `⋈`, `⊨` against the Lean names, plus the two naming conventions | — | 88 |
| `doc/Doc/Terms.lean` | §2.1–2.2, §2.3, dags, unification, `renClosure` | 19 | 94 |
| `doc/Doc/Questions.lean` | **the part of chapter 3 the procedure reads** | 18 | 93 |
| `doc/Doc/Structure.lean` | §4.1's extended systems, arities as positions, recipes and facts | 28 | 99 |
| `doc/Doc/Rules.lean` | `tab:proc_rules1` and `tab:proc_rules2`, the priority order, standard derivations, where a derivation stops | 16 | 89 |
| `doc/Doc/Solutions.lean` | what an item asks, the congruence `Ψ` generates, solutions assembled | 8 | 49 |
| `doc/Doc/Invariants.lean` | well-formedness, `prop:inv_strat`, §4.5's four conditions | 11 | 62 |
| `doc/Doc/Theorems.lean` | soundness, completeness, termination, §4.1's criterion | 15 | 87 |
| `doc/Doc/InHand.lean` | **the algorithm**: the three segments, the rules at one position, the two phases, the drain, why completeness is inherited | 39 | 198 |
| `doc/Doc/Tool.lean` | the search, the two modes, input format, the verdicts | 26 | 199 |
| `doc/Doc/Open.lean` | five things not covered, and two statements with no Lean proof | 11 | 127 |

Against a development of **7,773 declarations** — `Preliminaires` 504, `Specification` 1,534,
`Procedure` 4,221, `Compute` 1,130, `Tool` 384. The ratio is not the problem; a manual is not an
index. The problem is the shape.

## Why it does not read linearly

Five things, in the order they cost a reader.

1. **There is no example anywhere.** `grep -c example doc/Doc/*.lean` is zero. The manual is 186
   definitions and theorems with connective tissue, and nothing in it *does* anything until
   `Doc/Tool.lean`'s input format, eight parts in. A reader has no object in hand while reading
   about the rules that act on it.

2. **Reference rhythm, not prose rhythm.** Every section is heading → three to five lines → a run
   of `{docstring}` blocks. `Doc/Rules.lean` is 89 lines carrying 16 entries: five lines of prose
   each. And the docstrings are deliberately **self-contained** — the project's own convention,
   which is right for lookup and is exactly what makes a linear read repetitive, each entry
   re-establishing the context the paragraph above it just gave.

3. **The order is the dependency graph.** Objects → rules → solutions → invariants → theorems →
   tool is the order the libraries are built in. A reader wants the other order: here is the
   question, here is one instance of it, here is the machinery, here is the answer, here is it
   running.

4. **It is flat.** Ten parts, all siblings, all at depth 0 (`{include 0 …}`). No parts, no reading
   path, no statement of what to skip.

5. **It assumes the thesis is open on the desk.** Parts open with "`tab:proc_rules1`'s four rules act on the
   deduction constraints", "§4.4 needs that reading: saturation for all four is what gives
   `lem:comp_prio` its property (a)". Each is true and none is recalled.

## The work, in order

### 1. A spine, and two indices

Cheap, independent of everything else, and it is what makes the rest findable.

* Group the ten parts into three, with `{include 1 …}` under a part heading: **The objects and the
  questions** (Terms, Questions, Structure), **The procedure** (Rules, Solutions, Invariants,
  Theorems), **Running it** (InHand, Tool). `Doc/Open.lean` becomes an appendix.
* A *how to read this* after the overview: two paths, one for a reader who knows the thesis, one
  for a reader who wants to see it run first.
* Two or three orienting sentences at each part head — what the part is for, what it takes from the
  part before it.
* ~~**A thesis-number index**~~ **done**, in the other direction: the docstrings now cite the
  thesis by **label**, so what a reader with the PDF needs is label to number.
  `doc/gen-numbers.py` writes `doc/Doc/Numbers.lean` from `these/build/*.aux` and the `.tex`
  sources — all 124 labels the development cites, with the result each names, its page and its
  citation count.
* ~~**A notation glossary**~~ **done**: `doc/Doc/Notation.lean`, the first part, nine item kinds
  with the projection that collects each, the four relations, and the `x`-prefix and
  capitalisation conventions. It cites names in prose rather than in `{docstring}` blocks, so a
  `private def notationGuard : List Lean.Name` holds all 28 — the double-backquote syntax resolves
  at elaboration, so a rename fails the build. Verified by renaming one and watching it fail.
* Fold `Doc/Open.lean`'s five items back beside the material each one qualifies, leaving a short
  index behind. An open question is easiest to understand next to what it is open about.

### 2. One protocol, end to end

The largest readability gain per unit of effort, and **the content is proved already** — this is a
writing task, not a formalisation task.

| Step | What it is | Where it is proved |
|---|---|---|
| the protocol | Handshake as a bi-process, at a concrete signature | `Specification/Handshake.lean` (789 lines) |
| the attack | `ex:handshake_guessing`: `P₁* ≉diff P₂*`, the off-line dictionary attack on the shared key | same file |
| the symbolic run | the run that reaches it, and the constraint system it leaves | `Specification/HandshakeSymb.lean` (380) |
| the derivation | the procedure on that system | `Procedure/`, via the encoding of `Doc/Questions.lean` |
| the verdict | the same attack, from the command line | `examples/guessing.txt`, pinned in `expected.tsv` |

Placed second, directly after the overview, so that every later part has something to point back
at. Two notes:

* The thesis' own thread is the same one — `ex:handshake_guessing` is §3.2.3's dictionary attack and
  `examples/guessing.txt` is called "the thesis' own dictionary attack" in `Tool/Pins.lean`. The
  manual is the only place the thread is missing.
* **`examples/*.txt` is already written.** Sixteen inputs, each with a prose comment, and several of
  those comments are better book writing than anything in `doc/` — `nonconfluent.txt`'s is a worked
  critical-pair argument, `declared.txt`'s explains the signature discipline. None of it is visible
  to a reader of the manual. Quoting them, or rendering them, is nearly free.

### 3. Chapter 3, at the coarse density

Today `Doc/Questions.lean` carries **18 entries**, of which five are chapter 4's *encoding* of a
chapter-3 system; the overview says the rest of the library "is outside this report's subject". The
library is 1,534 declarations in 31 files, 26,900 lines, and it proves the whole chapter.

Mapped to the thesis, it falls into seven sections:

| Thesis | Files |
|---|---|
| §3.1.1–3.1.2 syntax, small-step semantics | `Processes`, `Contexts`, `Semantics`, `Reductions`, `Renaming` |
| §3.1.4–3.1.6 the four equivalences, **`th:equiv_incl`** | `Equivalences`, `Projection`, `Examples` |
| §3.2 security properties, **`lem:codage_surete`** | `SecurityProperties`, `Safety` |
| §3.2.3 dictionary attacks, **`lem:att_dict`**, **`prop:equiv_att_dict`** | `OpenDict`, `Handshake` |
| §3.3 open semantics, **`th:cc_sem_ouv`** | `Open`, `OpenSound`, `OpenComplete`, `OpenShape`, `Access`, `Replay`, `Publication` |
| §3.4 symbolic semantics, **`th:dec_sem_symb`**, **`th:dec_access`** | `Constraints`, `Symbolic`, `SymbSound`, `SymbComplete`, `SymbNames`, `SymbRename`, `HandshakeSymb` |
| §3.5 decidability, **`prop:sat_reduc_access`**, **`prop:3sat`** | `Positive`, `SatReduce`, `SymbSearch`, `Bounds`, `ThreeSat` |

**Coarse first**: one part, about thirty entries — the headline results in bold above, with the
objects each is about and nothing else. Roughly the size of two existing parts. It makes the
manual's claim about the development true without turning it into a second reference.

**Full** is seven sections at the current density, about a hundred entries: it doubles the manual
and absorbs `Doc/Questions.lean` into itself. Worth doing only if the manual is meant to be the
development's complete reference rather than the procedure's.

### 4. Full chapter-3 coverage

Only after 3 has been read and found wanting.

## One decision still open

**What the manual is about.** Its title is *Deciding Intruder Constraint Systems, Formalised* and
its first paragraph says it "describes a Lean 4 formalisation of the symbolic decision procedure of
chapter 4". Item 3 contradicts that. Either

* the title and overview widen to the two chapters — in which case `Doc/Questions.lean` is
  redundant and the chapter-3 part replaces it; or
* the manual stays the procedure's, and chapter 3 is covered as *context*, with the overview saying
  so and the chapter-3 part placed as an appendix.

The second is less work and less honest about what the development contains. Not decided.

## Ledger

| commit | item | what the manual now does |
|---|---|---|
| (this) | 1 (part) | **The thesis-number index, inverted.** Citations name a label now, so the table a reader needs is label to number: `doc/Doc/Numbers.lean`, generated by `doc/gen-numbers.py` from the `.aux` and the `.tex` sources — 124 labels with the result each names, its page and its citation count. One page rather than a heading per chapter, because an index is read with the browser's find. `doc/check-citations.py` is the companion that keeps the policy true. |
| (this) | 1 (part) | **The glyphs are written down.** `doc/Doc/Notation.lean`, placed first, maps the thesis' notation to the names the sources use: the nine item kinds with the projection that collects each, `⟹`/`⊨` to `XStep`/`XSatBy`, the three segments to `XSeg`'s fields, and the two conventions nobody states — an `x` prefix marks the extended-system counterpart of a chapter-3 notion, and a capitalised name is the `Prop`/`Set` whose lowercase twin is the computable `Bool`/`Option`/`List`. The glossary names things in prose, where `{docstring}` would be too heavy and would duplicate *Data structure*, so a `notationGuard` list holds all 28 names and the build resolves them. Two things the writing turned up: Verso registers neither `{lean}` nor `{name}` here (it is `{InlineLean.lean}`), and its markup inverts markdown's — `*` is bold, `_` is emphasis. |
| (this) | — | **It covers the algorithm.** Not one of the four items above: a gap this file did not record, because it was written while the item-3 work was still landing. A grep of `doc/Doc/*.lean` for `InHand`, `Segments`, "item in hand" or "frontier" returned **zero** — the manual described the relation `XStep` and everything proved along it, and said nothing about the thing that applies the rules. `Doc/InHand.lean` is 198 lines and 39 entries, placed between *Results* and *Executable*, which is also the reading order: here is what is proved of the relation, here is the algorithm that walks it, here is the executable. Two things it is careful to say rather than assume: that each restricted rule is a step of `XStep`, so nothing earlier is restated, and that completeness is **inherited** — `retire` is unguarded during the rules, so the algorithm can follow any standard derivation — rather than re-proved. 143 → 186 distinct declarations. |
