# A Lean 4 formalisation of the thesis' chapters 2–4

This directory holds a Lean 4 + Mathlib formalisation of three chapters of the thesis, and an
executable built on the last of them.

* **Chapter 2** (Preliminaries) — complete: terms, rewriting, equational theories, replacement and
  free symbols, subterm-convergent systems.
* **Chapter 3** (Specification of cryptographic protocols) — §3.1 and the provable content of
  §3.2, together with everything §3.5's decidability results rest on. The complexity *statements*
  are out of scope: there is no model of computation here.
* **Chapter 4** (the decision procedure) — the rules, soundness, the invariants, completeness,
  termination and §4.6's size bound, and on top of them a **decision procedure that runs**.

Nothing is `sorry`ed, and no declaration depends on an axiom beyond `propext`, `Classical.choice`
and `Quot.sound` (checked by `Audit.lean`, below).

**The report is `doc/`** — a Verso manual, self-contained, and the thing to read if you want to
know what has been proved and what the statements say (published online for
[`main`](https://ma2bd.github.io/phd-thesis-security-protocols/main/) and
[`experiment`](https://ma2bd.github.io/phd-thesis-security-protocols/experiment/), alongside
doc-gen4 API docs under `main/api/` and `experiment/api/`). This file only explains how to build
and run what is here.

## Build

```sh
lake exe cache get   # Mathlib olean cache
lake build Preliminaires Specification Procedure Compute Tool decide-constraints
```

**Name the targets.** `Tool` is not among `lakefile.toml`'s `defaultTargets`, so a bare
`lake build` reaches neither `Tool/Pins.lean` — where `#guard_msgs` pins run examples at compile
time, and which is the regression test for every layer at once — nor `Tool.olean`, which
`Audit.lean` imports. The toolchain and Mathlib version are pinned in `lean-toolchain` and
`lake-manifest.json`.

A warning is an error here: `lakefile.toml` sets `weak.warningAsError = true`, so the
zero-warning rule is enforced by the build and not by reading the log.

Two checks sit beside it:

```sh
lake env lean Audit.lean    # no axiom beyond propext/choice/Quot.sound
./examples/check.sh         # every example answers as examples/expected.tsv records
```

`check.sh --update` rewrites the expectations, which is what to run when a verdict's wording
changes on purpose.

## Running the decision procedure

```sh
./.lake/build/bin/decide-constraints examples/decrypt.txt    # or: lake exe decide-constraints
```

A file describes an intruder constraint system in the thesis' own notation, one item per line:
`fun f/2` declares a function symbol, `pub w0 <value>` publishes a frame value, `ded x1` asks the
attacker to build a value, `eq`/`neq` constrain, and `rule <term> <term>` gives a rewrite rule of
`ℛ`. A line of three dashes separates **two** systems, and then the question is S-equivalence
rather than satisfiability — or one-way S-inclusion from the first system to the second when
passed `--include <file>` (which requires positivity only on the second system). `examples/` has
sixteen inputs covering both questions, including §3.6's handshake protocol and the thesis' own
dictionary attack; `examples/declared.txt` explains the declaration syntax and `doc/` documents the
format in full.

The verdict names the theorem it rests on, and says what it assumes — which, of the rewrite
system, is nothing that is not tested.

`--stats <file>` reports the search's size level by level; it is instrumentation, not part of any
verdict.

## The report (`doc/`)

`doc/` is a **sibling Lake package** with its own Mathlib, so it builds separately:

```sh
cd doc
lake build
rm -rf _out && ./.lake/build/bin/doc        # renders into _out/html-multi
lake exe verso-serve _out/html-multi        # then open http://127.0.0.1:8000/
```

Render into a **clean** directory. The renderer writes the pages it has and does not remove the
ones it no longer has, so an incremental render keeps serving a section that was deleted — at its
old URL and in the search index.

Serve it over HTTP rather than opening `file://`, since the search index is fetched. `doc`'s own
options are `--output DIR` (default `_out`), `--with-html-single`, `--depth N`, `--verbose` and
`--with-word-count FILE`. Every `{docstring}` reference in the manual is checked against the
source at build time, so the manual cannot drift from the development.

Verso comes from `github.com/ma2bd/verso` at `mb/keyboard-page-navigation-v4.34.0` — upstream's
`v4.34.0` plus arrow-key page navigation and `verso.docstring.showPropDefs`/`showTypeDefs`,
back-ported to this toolchain.

## Layout

| Path | What it is |
|---|---|
| `Preliminaires/` | chapter 2: terms, rewriting, equational theories, replacement, free symbols, subterm convergence, and the critical pair lemma |
| `Specification/` | chapter 3: the applied-pi calculus, its semantics, equivalences, and the constraint systems chapter 4's questions are asked about |
| `Procedure/` | chapter 4 as a relation: the rules, soundness, the invariants, completeness, termination, the size bound |
| `Compute/` | the same, executable: decidable twins of the readings, the ten rule enumerators, the unifier, the oracle, the search |
| `Tool/` | the signature, the input parser and printer, the verdicts, and the compile-time pins |
| `examples/` | inputs for `decide-constraints`, each with a comment saying what it demonstrates |
| `doc/` | the Verso manual — the report |
| `Audit.lean` | the axiom check |

CI runs all of it from `.github/workflows/lean_action_ci.yml` at the **repository root**: this
directory is a subdirectory of the repository, so a workflow placed here would never run. It is two
jobs, and the split is about disk rather than ordering — a full `.lake` tree here is about 9 GB,
`doc/` brings its own, and the API documentation a third.

## Working notes

`PLAN-CH2.md`, `PLAN-CH3.md`, `PLAN-CH4.md`, `PLAN-TOOL.md` and `PLAN-LEAN-STYLE.md` are
**internal**: the plans, the per-file inventories, the numbered findings recording what the review
turned up and what each repair cost, and the Lean style guidelines. They are a working record, not
a deliverable — they contain superseded status, dated narrative and dead ends kept on purpose. The
report is `doc/`; read that instead.

## License

The Lean formalisation, executable, manual, and scripts in `lean/` are licensed under the
[MIT License](LICENSE). The thesis sources in `../book/` are separately licensed
([`../book/LICENSE`](../book/LICENSE), All Rights Reserved).
