import VersoManual
import Procedure.PreSweep
import Procedure.SatComplete
import Compute.PreSweep
import Compute.Enum
import Compute.Prune
import Compute.Leaves
import Tool.Include

open Verso.Genre Manual
open Preliminaires Specification Procedure Compute Tool

set_option pp.rawOnError true

#doc (Manual) "Pending-set pre-resolution" =>

Everything so far has been about the relation `XStep` and what holds along it. This part is about
the *algorithm*, which is a different thing: the pre-resolution rules of `tab:proc_rules1` are
stated as _patterns_ on a system — `Coalesce` reads it as two constraints on one term, `Imitate`
and `Project` as a constraint whose right-hand side is an application. Every such pattern carries
an existential choice of *which* constraint to act on, so an unrestricted enumerator (`preSteps`,
`preSat`) explores all `n!` orderings of `n` independent constraints. Here that choice goes away:
the pre-resolution sweep pairs the system `Σ` with a finite set `P ⊆ xDedVars Σ` of _pending_
constraints and always acts on the leftmost pending constraint.

Nothing in this part is a new relation. Every step of `pendStepsAt` is a step of `preSteps` (and
hence of `XStep`), so soundness, §4.4's invariants, and §4.5's termination hold without
restatement — and completeness is proved directly for the pending-set sweep (`PreSweepSpec`,
`exists_pendPrio_seq_policy`, `pendSat_complete`) and wired into the decision procedure
(`Compute/Decide.lean`, `Compute/Leaves.lean`, `Tool/Main.lean`).

# The pending set and its invariant

A state of the pre-resolution sweep is a pair `(Γ, P)` where `P : Finset (Sigma α)` is a subset of
`xDedVars Γ`. The invariant `XPendInv Γ P` says that every constraint outside `P` has a bare
variable as its right-hand side, and that no two distinct constraints outside `P` share the same
right-hand side.

{docstring xDedVars}

{docstring XPendInv}

When `P = xDedVars Γ`, `XPendInv` holds vacuously; when `P = ∅`, `XPendInv Γ ∅` is equivalent to
`XPreResolved Γ` (`def:syst_particuliers`).

{docstring xPendInv_all}

{docstring xPreResolved_of_xPendInv}

Across any pre-resolution step `Γ ⟹ Δ`, `XPendNext Γ Δ P P'` specifies that any constraint outside
`P'` was already present unchanged in `Γ` and outside `P` — so `XPendInv` is preserved
automatically by `XPendInv.of_next`, and `pendNext` computes the smallest such set.

{docstring XPendNext}

{docstring XPendInv.of_next}

{docstring pendNext}

{docstring xPendNext_pendNext}

# Selecting the leftmost pending constraint and its partner

At `(Γ, P)`, `findPending Γ P` locates the leftmost deduction constraint whose variable lies in
`P`. The trichotomy (`partner_trichotomy`) then classifies that constraint into three mutually
exclusive cases: a leftmost `Coalesce` partner to its left (`IsLeftPartner`), otherwise a leftmost
partner to its right (`IsRightPartner`), or no partner anywhere (`NoPartner`).

{docstring findPending}

{docstring IsLeftPartner}

{docstring IsRightPartner}

{docstring NoPartner}

{docstring partner_trichotomy}

When a bare-variable constraint has no partner, dropping it from `P` preserves `XPendInv`.

{docstring XPendInv.erase_of_noPartner}

# Completeness of the pending-set sweep

At a solution `(rc, lv)` of `Γ`, the leftmost pending constraint `X ▷? t` must itself be satisfied
by `(rc, lv)`. If it has a partner, the deterministic `Coalesce` step preserves the solution; if it
is a bare variable with no partner, dropping `X` from `P` preserves the solution and decreases
`P.card`; and if `t` is an application, the witness recipe yields an `Imitate` or `Project` step at
`X ▷? t`. `PreSweepSpec` abstracts the step covering so both `Procedure/Complete.lean` and
`Compute/Enum.lean` share the same completeness proof.

{docstring PreSweepSpec}

{docstring exists_pendResolved_of_single}

{docstring exists_pendPrio_seq_policy}

# The executable sweep `pendSat`

`pendStepsAt` enumerates the single-position steps at `findPending Γ P`, and `pendSat` runs the
sweep from `(Θ, xDedVars Θ)` to saturation, terminating lexicographically on `(prioMeas Γ, P.card)`.

{docstring pendStepsAt}

{docstring pendStepsAt_subset_preSteps}

{docstring pendSatGo}

{docstring pendSat}

{docstring pendSat_sound}

{docstring PendCovered}

{docstring XPendEnum}

{docstring pendSat_complete}

# Rewriting `Context-1` and `Discard`

The local lemma showing that a `Context-1` block whose rule is redundant is immediately followed by
a `Discard` step is kept here for reference alongside the sweep.

{docstring Decomp.block₁'}

{docstring xDiscardStep_block₁}

# Three-rule satisfiability completeness

When the decision question is satisfiability alone (rather than S-equivalence, which reads `Ψ`
modulo `XLinkStep`), both `Relate` and `Context-2` drop out: `Relate` exists solely to discharge
`rSet = ∅` for `XLinkStep`, and `Context-2` becomes a zero-step semantic move on the unchanged
system (`exists_sat_context_of_data`). The completeness proof (`Procedure/SatComplete.lean`)
runs on the two-component measure `(tMulti, cCount)` using only `Constrain`, `Narrowing`
(`Compute.mainStepsSat`), and `Context-1` as main rules (together with `pendSat` and `Discard`),
and is wired both into `Compute.decideSys` and `Tool.not_sol_of_decideTool_unsat` and — as
target-guided pruning and early refutation inside `Compute.leavesSys` — into S-inclusion and
S-equivalence (whose main search remains over `mainSteps₄`).

{docstring XSatOk}

{docstring exists_sat_context_of_data}

{docstring exists_satResolved_of_initial_renClosureInj_cov}

{docstring mainStepsSat}

{docstring exists_resolved_sat_enum}

# Search-space pruning, caching, and target-guided S-inclusion

On top of pending-set pre-resolution and three-rule satisfiability, the decision and inclusion
searches apply four kernel-verified prunings (documented in subsection 4.1.3 of the thesis):

* *Leftmost-equality `Constrain`*: `stepConstrain` branches only on the leftmost equality item
  (complete by case 2 of `lem:comp_prio`).
* *Early consistency pruning*: `eqTest` and `aliveTest` prune systems whose normality, disequality,
  or equality constraints are already inconsistent modulo a confluent `E`, before expanding
  `Discard` or main rules.
* *Cross-branch memoisation*: `UnsatCache` caches proved-unsatisfiable systems up to subsumption
  during three-rule satisfiability (`Compute/Decide.lean`, `Compute/Prune.lean`), and `FindCache`
  caches `(Γ, P)` leaf and `Discard`-tree subtrees that have already passed the inclusion test
  (`Compute/Leaves.lean`).
* *Target-guided three-rule pruning and early refutation*: during S-inclusion (`Compute/Leaves.lean`,
  `Tool/Include.lean`), `conflictTrigger` flags intermediate nodes `(Γ, P)` whose partial recipes
  or equations already conflict with the target system; invoking the three-rule `decideSys` on `Γ`
  then either yields an immediate sound refutation or prunes an unsatisfiable five-rule subtree
  (`decideSys_ne_unsat_of_satBy`).

{docstring eqTest}

{docstring aliveTest}

{docstring UnsatCache}

{docstring FindCache}

{docstring decideSys_ne_unsat_of_satBy}

{docstring conflictTrigger}
