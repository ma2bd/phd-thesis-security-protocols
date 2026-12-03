# Sécurité des protocoles cryptographiques : aspects logiques et calculatoires

[![Lean Action CI](https://github.com/ma2bd/phd-thesis-security-protocols/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/ma2bd/phd-thesis-security-protocols/actions/workflows/lean_action_ci.yml)
[![Thesis PDF](https://github.com/ma2bd/phd-thesis-security-protocols/actions/workflows/thesis_pdf.yml/badge.svg)](https://github.com/ma2bd/phd-thesis-security-protocols/actions/workflows/thesis_pdf.yml)

Mathieu Baudet's PhD thesis, *Security of cryptographic protocols: logical and computational
aspects*, defended on 16 January 2007 at the École Normale Supérieure de Cachan — together with a
Lean 4 formalisation of its decidability results.

The thesis has two parts. The first specifies security properties (secrecy, authentication,
resistance to dictionary attacks) in a process calculus close to the applied pi-calculus, equipped
with a symbolic semantics that works for any equational theory, and proves that for a bounded
number of sessions each of these properties is decidable in (co-)NP for the class of
*subterm-convergent* theories. The second studies the computational soundness of static
equivalence: when a logical proof that two messages are indistinguishable implies that they are
indistinguishable to a polynomial-time attacker.

## What is here

| Directory | Contents |
|---|---|
| [`book/`](book/) | The LaTeX sources of the thesis. `make` builds `book/build/main.pdf`; current builds are **[`main.pdf` (`pdf-main`)](https://github.com/ma2bd/phd-thesis-security-protocols/blob/pdf-main/main.pdf)** and **[`pdf-experiment`](https://github.com/ma2bd/phd-thesis-security-protocols/blob/pdf-experiment/main.pdf)**. |
| [`lean/`](lean/) | A Lean 4 + Mathlib formalisation of chapters 2–4, and an executable decision procedure built on it. Read the **[online Verso manual & API docs](https://ma2bd.github.io/phd-thesis-security-protocols/)** ([`main`](https://ma2bd.github.io/phd-thesis-security-protocols/main/) / [`experiment`](https://ma2bd.github.io/phd-thesis-security-protocols/experiment/)) or its [README](lean/README.md). |

The thesis has seven chapters: introduction; preliminaries on equational logic and rewriting;
specification of cryptographic protocols in a process algebra; solving intruder constraint systems;
comparing logical and cryptographic formalisms in the passive case; applications; conclusion. The
Lean development covers chapters 2 to 4, that is the whole first part up to the decision procedure
and its NP bound. Nothing in it is `sorry`ed, and no declaration depends on an axiom beyond
`propext`, `Classical.choice` and `Quot.sound`.

## This is not the text as defended

The thesis as defended is deposited on TEL, the French thesis archive, as
[tel-00140916](https://theses.hal.science/tel-00140916); that is the record of the defence. The
history of this repository begins with that text: the first commit imports the 2009 Subversion
working copy, whose 2008 build matches the deposit character for character, except for the spelling
of Kerckhoffs' name. Everything since is the work described here.

The text was set in English in October 2026; the cover page, the French résumé and the
acknowledgements stay in French, as the record of the defence. More importantly, the
formalisation found places in chapters 2–4 where a definition was imprecise, a case was missing or a
lemma did not say quite what its proof used, and the text has been **repaired** where that happened,
in the thesis' own voice and without erratum marks. The PDF opens with a *Note on this edition*
([`book/edition.tex`](book/edition.tex)) listing the repairs that change a statement, and the verso
of the cover names the branch and commit it was built from. Each repair is recorded, with the
finding that caused it and the Lean declarations that now back it, in the working notes
[`lean/PLAN-CH2.md`](lean/PLAN-CH2.md), [`lean/PLAN-CH3.md`](lean/PLAN-CH3.md) and
[`lean/PLAN-CH4.md`](lean/PLAN-CH4.md); the last ends with a commit-by-commit ledger of the changes
to chapter 4.

## How the two halves are tied together

Every Lean declaration that formalises a result of the thesis cites it by its LaTeX **label**
(`prop:completude`, `def:syst_particuliers`, …), never by its number, since a number moves whenever
a chapter gains a result. Two scripts in `lean/doc/` keep this honest:

- `check-citations.py` fails if the Lean sources or the working notes cite a label the `.tex`
  sources do not define;
- `gen-numbers.py` reads `book/build/*.aux` after a `make` and regenerates `lean/doc/Doc/Numbers.lean`,
  the page of the manual that lists every cited label with its current number and page.

So to find the Lean behind a result of the thesis, grep its label under `lean/`; to find the
thesis behind a Lean declaration, read its docstring. The Verso manual in
[`lean/doc/`](lean/doc/) is the report: it states, result by result, what has been proved, and
what is not covered. Both branches' manuals and API docs are published on GitHub Pages at
[ma2bd.github.io/phd-thesis-security-protocols](https://ma2bd.github.io/phd-thesis-security-protocols/)
([`main`](https://ma2bd.github.io/phd-thesis-security-protocols/main/),
[`experiment`](https://ma2bd.github.io/phd-thesis-security-protocols/experiment/)).

## Building the thesis

```sh
cd book && make
```

This needs a TeX Live with `latex`, `bibtex`, `dvips` and `ps2pdf`, and the PSTricks, minitoc,
hyperref, fancybox and framed packages among the usual ones (`breakurl.sty` is bundled). PSTricks is
why the route is DVI, `dvips` and `ps2pdf` rather than pdfLaTeX; the Makefile runs LaTeX, BibTeX,
then three more LaTeX passes. Everything lands in `book/build/`, which git ignores.

You do not need to build it to read it. The *Thesis PDF* workflow compiles the sources on every
push that touches `book/`, fails if the final log still reports an undefined or unstable reference,
and publishes the result as the single commit of an orphan branch named after the source branch,
rewritten each time: [`pdf-main`](https://github.com/ma2bd/phd-thesis-security-protocols/tree/pdf-main)
for `main`, [`pdf-experiment`](https://github.com/ma2bd/phd-thesis-security-protocols/tree/pdf-experiment)
for `experiment`. So the PDF on `pdf-main` is always the one built from the current `main`, each
branch has its own, and nothing else ever writes them.

## Branches

`main` follows the defended thesis' algorithm with only the repairs needed to make its proofs go
through ([PDF](https://github.com/ma2bd/phd-thesis-security-protocols/blob/pdf-main/main.pdf),
[Verso manual](https://ma2bd.github.io/phd-thesis-security-protocols/main/),
[API docs](https://ma2bd.github.io/phd-thesis-security-protocols/main/api/)).
`experiment` evolves both the Lean formalisation and the thesis text
([PDF](https://github.com/ma2bd/phd-thesis-security-protocols/blob/pdf-experiment/main.pdf),
[Verso manual](https://ma2bd.github.io/phd-thesis-security-protocols/experiment/),
[API docs](https://ma2bd.github.io/phd-thesis-security-protocols/experiment/api/))
together: positional arities across chapters 3 and 4, pending-set pre-resolution, three-rule
satisfiability completeness (omitting **Relate** and **Context-2**), leftmost-equality
**Constrain**, early consistency pruning, cross-branch memoisation, target-guided three-rule
pruning and early refutation for solution inclusion, and a `--include` CLI mode for one-way
S-inclusion — all kernel-verified in Lean 4 with the same zero-`sorry`, standard-axioms discipline.

## License

- [`lean/`](lean/) (the Lean 4 formalisation, executable, manual, and scripts) is licensed under the
  [MIT License](lean/LICENSE).
- [`book/`](book/) (the thesis text, LaTeX sources, and compiled PDF) is **All Rights Reserved**
  (see [`book/LICENSE`](book/LICENSE)).

See the top-level [`LICENSE`](LICENSE) file for the summary.
