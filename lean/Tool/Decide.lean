import Compute.Decide
import Compute.Size
import Compute.Prune
import Tool.Encode

/-!
# The decision at the tool's signature

`Compute.decideSys` is a total search whose recursion is justified by §4.5's measure read at data
the input determines: a renamed copy of the rules whose variables are reserved, the witnesses the
sixth component is read at, the closed constants, and a fresh-name supply avoiding all of them
(`Compute.TermData`, `PLAN-TOOL.md` layer 6f). This file chooses them for the tool's signature,
where the variables are the naturals.

**The reserved block.** The input's rules and system mention finitely many variables, all below
`offset`: the system's below `sysBound` — the encoding shifts a constraint's second-order name by
three times `maxVar`, so four times it bounds everything — and the rules' below `ruleBound`. The
rules are renamed by the involution that swaps `[0, ruleBound)` with
`[offset, offset + ruleBound)` (`swapRen`), so their variables land in the block
`[offset, offset + ruleBound]`, whose last number is the witness `Z` of every hole. The supply
`freshNatAbove` of that block never mints a number in it (`freshNatAbove_avoids`), and the encoded
system has none (`xAvoids_encoded`), so §4.1's reservations hold along the whole search.

**What the input must satisfy.** Three of the chapter's hypotheses on `ℛ` are decided here and
reported when they fail: the system's well-formedness (`sysWFTest`), the subterm property
(`subtermPropertyTest`) and that no rule mentions one of §3.1.1's public constants (`noPcTest`,
`noPc_of_test`). Two more need no test at all, being consequences of the subterm property: no rule
whose left side is a variable (`lhs_ne_var_of_subtermProperty`) and no rule inventing a variable on
its right (`rhs_varFinset_subset_of_subtermProperty`). So what is left assumed is **convergence of
`ℛ`** — confluence, termination following from the subterm property by Proposition 2.8 — of the
soundness theorem (`sol_of_decideTool`) as of `sol_of_searchFirst`, and of the completeness theorem
(`not_sol_of_decideTool_unsat`) as of `exists_searchFirst_of_sol`; soundness also asks that the
rules mention no symbol free for the theory, which is semantic.
-/

namespace Tool

open Preliminaires Specification Procedure Compute

/-! ## The bounds and the renaming -/

/-- **Whether the rules mention none of §3.1.1's public constants**, which is the condition
`sol_of_decideTool` carries as `hpc`: §4.1.1's construction invents those constants for the
variables a derivation leaves unconstrained, and they have to be free for the theory, which they
are as soon as no rule names them. The chapter asks it of every index at once; here it is one pass
over the symbols each rule mentions. -/
def Op.isPc : Op → Bool
  | .pc _ => true
  | _ => false

theorem ne_pc_of_isPc_eq_false {f : Op} (h : f.isPc = false) : ∀ i : ℕ, f ≠ Op.pc i := by
  intro i hc
  rw [hc] at h
  exact absurd h (by simp [Op.isPc])

def noPcTest (R₀ : List (Rule sig var)) : Bool :=
  R₀.all fun p => decide (∀ f ∈ opFinset p.2.1 ∪ opFinset p.2.2, f.isPc = false)

theorem noPc_of_test {R₀ : List (Rule sig var)} (h : noPcTest R₀ = true) :
    ∀ p ∈ R₀, ∀ i : ℕ, ¬ Occurs (Op.pc i) p.lhs ∧ ¬ Occurs (Op.pc i) p.rhs := by
  intro p hp i
  have h := List.all_eq_true.mp h p hp
  rw [decide_eq_true_eq] at h
  refine ⟨fun hocc => ?_, fun hocc => ?_⟩
  · exact ne_pc_of_isPc_eq_false
      (h _ (Finset.mem_union_left _ ((mem_opFinset (S := sig) (α := var)).mpr hocc))) i rfl
  · exact ne_pc_of_isPc_eq_false
      (h _ (Finset.mem_union_right _ ((mem_opFinset (S := sig) (α := var)).mpr hocc))) i rfl

/-- A bound above every variable the rules mention. -/
def ruleBound (R₀ : List (Rule sig var)) : ℕ :=
  (R₀.toFinset.sup fun p => (p.lhs.varFinset ∪ p.rhs.varFinset).sup fun q => q.2) + 1

theorem lt_ruleBound {R₀ : List (Rule sig var)} {p : Rule sig var} (hp : p ∈ R₀)
    {q : Sigma var} (hq : q ∈ p.lhs.varFinset ∪ p.rhs.varFinset) : (q.2 : ℕ) < ruleBound R₀ :=
  Nat.lt_succ_of_le (le_trans (Finset.le_sup (f := fun q : Sigma var => q.2) hq)
    (Finset.le_sup (f := fun p : Rule sig var => (p.lhs.varFinset ∪ p.rhs.varFinset).sup
      fun q => q.2) (List.mem_toFinset.mpr hp)))

/-- A bound above every variable of the encoded system. -/
def sysBound (Γ₀ : CSystem sig var Unit) : ℕ := 4 * maxVar Γ₀ + 1

theorem lt_sysBound {Γ₀ : CSystem sig var Unit} {p : Sigma var}
    (hp : p ∈ xVars (ofCSystemW (Wof Γ₀) Γ₀)) : (p.2 : ℕ) < sysBound Γ₀ := by
  rcases xVars_ofCSystemW_subset Γ₀ hp with h | ⟨q, hq, rfl⟩
  · have h₁ : (p.2 : ℕ) < maxVar Γ₀ := lt_maxVar h
    have h₂ : maxVar Γ₀ ≤ sysBound Γ₀ := by rw [sysBound]; omega
    exact lt_of_lt_of_le h₁ h₂
  · have h₁ : (q.2 : ℕ) < maxVar Γ₀ := lt_maxVar (csDed_subset_xVars hq)
    change (q.2 : ℕ) + (3 * maxVar Γ₀ + 1) < 4 * maxVar Γ₀ + 1
    calc (q.2 : ℕ) + (3 * maxVar Γ₀ + 1) < maxVar Γ₀ + (3 * maxVar Γ₀ + 1) :=
          Nat.add_lt_add_right h₁ _
      _ = 4 * maxVar Γ₀ + 1 := by omega

/-- The offset the rules' variables are moved by: above the system's and above their own. -/
def offset (R₀ : List (Rule sig var)) (Γ₀ : CSystem sig var Unit) : ℕ :=
  max (sysBound Γ₀) (ruleBound R₀)

/-- **The involution swapping `[0, n)` with `[off, off + n)`**, for `n ≤ off`. -/
def swap (n off : ℕ) (x : ℕ) : ℕ :=
  if x < n then x + off else if off ≤ x ∧ x < off + n then x - off else x

theorem swap_swap {n off : ℕ} (h : n ≤ off) (x : ℕ) : swap n off (swap n off x) = x := by
  simp only [swap]
  split_ifs <;> omega

/-- A number below `n` lands in `[off, off + n]`. -/
theorem swap_mem_of_lt {n off x : ℕ} (hx : x < n) :
    swap n off x ∈ Finset.Ico off (off + n + 1) := by
  simp only [Finset.mem_Ico, swap, hx, ite_true]
  omega

/-- The same, as a renaming of the tool's variables. -/
def swapRen (n off : ℕ) : Ren sig var := fun _ x => swap n off x

theorem swapRen_inv {n off : ℕ} (h : n ≤ off) : RenInv (swapRen n off) (swapRen n off) where
  left := fun _ x => swap_swap h x
  right := fun _ x => swap_swap h x

/-- The reserved block: the renamed rules' variables and the witness. -/
def reserved (R₀ : List (Rule sig var)) (Γ₀ : CSystem sig var Unit) : Finset ℕ :=
  Finset.Ico (offset R₀ Γ₀) (offset R₀ Γ₀ + ruleBound R₀ + 1)

/-- The names the supply avoids: those of the block. -/
def avoided (R₀ : List (Rule sig var)) (Γ₀ : CSystem sig var Unit) : Set (Sigma var) :=
  {p | p.2 ∈ reserved R₀ Γ₀}

/-- The rules the measure is read at: the input's, renamed into the block. -/
def toolRules (R₀ : List (Rule sig var)) (Γ₀ : CSystem sig var Unit) : Rules sig var :=
  rulesRen (swapRen (ruleBound R₀) (offset R₀ Γ₀)) (RuleList.toRules R₀)

/-- The witness of every hole: the block's last number. -/
def toolZ (R₀ : List (Rule sig var)) (Γ₀ : CSystem sig var Unit) :
    (q : Sigma (Hole sig var)) → var q.1 :=
  fun _ => offset R₀ Γ₀ + ruleBound R₀

theorem ruleBound_le_offset (R₀ : List (Rule sig var)) (Γ₀ : CSystem sig var Unit) :
    ruleBound R₀ ≤ offset R₀ Γ₀ := le_max_right _ _

/-- **The reserved names are in the block.** -/
theorem xResvdSet_subset_avoided (R₀ : List (Rule sig var)) (Γ₀ : CSystem sig var Unit) :
    xResvdSet (toolRules R₀ Γ₀) (toolZ R₀ Γ₀) ⊆ avoided R₀ Γ₀ := by
  rintro p (⟨q, rfl⟩ | ⟨rule, ⟨r, hr, rfl⟩, hp⟩)
  · change offset R₀ Γ₀ + ruleBound R₀ ∈ reserved R₀ Γ₀
    rw [reserved, Finset.mem_Ico]
    omega
  · have hin : ∀ {τ : sig.Srt} {t : Term sig var τ},
        (∀ q ∈ t.varFinset, (q.2 : ℕ) < ruleBound R₀) →
        ∀ q ∈ (t.subst (swapRen (ruleBound R₀) (offset R₀ Γ₀)).toSubst).varFinset,
          (q.2 : ℕ) ∈ reserved R₀ Γ₀ := by
      intro τ t ht q hq
      rw [Term.varFinset_subst, Finset.mem_biUnion] at hq
      obtain ⟨x, hx, hq⟩ := hq
      rw [Ren.toSubst_apply, Term.varFinset_var, Finset.mem_singleton] at hq
      subst hq
      have hlt : (x.2 : ℕ) < ruleBound R₀ := ht x hx
      change swap (ruleBound R₀) (offset R₀ Γ₀) x.2 ∈ reserved R₀ Γ₀
      exact swap_mem_of_lt hlt
    have hl : ∀ q ∈ r.lhs.varFinset, (q.2 : ℕ) < ruleBound R₀ := fun q hq =>
      lt_ruleBound (RuleList.mem_toRules.mp hr) (Finset.mem_union_left _ hq)
    have hrh : ∀ q ∈ r.rhs.varFinset, (q.2 : ℕ) < ruleBound R₀ := fun q hq =>
      lt_ruleBound (RuleList.mem_toRules.mp hr) (Finset.mem_union_right _ hq)
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hin hl p hp
    · exact hin hrh p hp

/-- **And the encoded system has none of them.** -/
theorem xAvoids_encoded (R₀ : List (Rule sig var)) (Γ₀ : CSystem sig var Unit) :
    XAvoids (avoided R₀ Γ₀) (ofCSystemW (Wof Γ₀) Γ₀) := by
  intro p hp hc
  have h₁ : (p.2 : ℕ) < sysBound Γ₀ := lt_sysBound hp
  have h₂ : sysBound Γ₀ ≤ offset R₀ Γ₀ := le_max_left _ _
  change (p.2 : ℕ) ∈ reserved R₀ Γ₀ at hc
  rw [reserved, Finset.mem_Ico] at hc
  exact absurd hc.1 (Nat.not_le.mpr (lt_of_lt_of_le h₁ h₂))

/-! ## The data, and the decision -/

/-- **The termination data at the tool's signature**, under the supply above the block. -/
def toolData (R₀ : List (Rule sig var)) (Γ₀ : CSystem sig var Unit)
    (hsub : SubtermProperty (RuleList.toRules R₀)) :
    letI : Fresh sig var := freshNatAbove (reserved R₀ Γ₀)
    TermData R₀ (avoided R₀ Γ₀) :=
  letI : Fresh sig var := freshNatAbove (reserved R₀ Γ₀)
  { R := toolRules R₀ Γ₀
    Z := toolZ R₀ Γ₀
    Cst := cstTerm sig var
    fin := rulesRen_finite _ (List.finite_toSet R₀)
    subt := subtermProperty_rulesRen hsub
    subt₀ := hsub
    cst := fun τ => varFinset_cstTerm τ
    clos := renClosureInj_rulesRen (swapRen_inv (ruleBound_le_offset R₀ Γ₀))
    resvd := xResvdSet_subset_avoided R₀ Γ₀
    avoid := freshNatAbove_avoids _ }

/-- **The decision**, once the two tests the input must pass have passed — well-formedness and the
subterm property: the total search from the encoding,
under the supply above the reserved block. The encoding is pre-resolved, totally stratified and
satisfies the parameter-free invariant, which the search carries along. -/
def decideTool (R₀ : List (Rule sig var)) (Γ₀ : CSystem sig var Unit)
    (hwf : sysWFTest Γ₀ = true) (hsub : subtermPropertyTest R₀ = true) :
    Verdict sig var Unit :=
  letI : Fresh sig var := freshNatAbove (reserved R₀ Γ₀)
  decideSys (toolData R₀ Γ₀ (subtermProperty_of_test hsub)) R₀ (subtermProperty_of_test hsub)
    (ofCSystemW (Wof Γ₀) Γ₀) (xSysOk_ofCSystemW (wfresh_Wof Γ₀) (sysWF_of_test hwf))
    (xAvoids_encoded R₀ Γ₀) (xPreResolved_ofCSystemW (wfresh_Wof Γ₀) (sysWF_of_test hwf))
    (xTotStratSys_ofCSystemW (xSysOk_ofCSystemW (wfresh_Wof Γ₀) (sysWF_of_test hwf)).wf)
    (xParFreePub_ofCSystemW Γ₀)

/-! ## What the verdicts mean -/

/-- **A system the decision exhibits is reached by a standard derivation and is resolved**, the
theory being confluent. -/
theorem good_of_decideTool {R₀ : List (Rule sig var)} {Γ₀ : CSystem sig var Unit}
    {hwf : sysWFTest Γ₀ = true} {hsub : subtermPropertyTest R₀ = true}
    (hconf : Confluent (RuleList.toRules R₀))
    {Λ : XSystem sig var Unit} (h : decideTool R₀ Γ₀ hwf hsub = .found Λ) :
    XStdStar (renClosureInj (RuleList.toRules R₀)) (ofCSystemW (Wof Γ₀) Γ₀) Λ ∧
      XResolved (RuleList.toRules R₀) (renClosureInj (RuleList.toRules R₀)) Λ := by
  let _ : Fresh sig var := freshNatAbove (reserved R₀ Γ₀)
  rw [decideTool] at h
  obtain ⟨hder, hres⟩ := decideSys_found _ _ _ _ _ _ _ h
  exact ⟨hder, xResolved_renClosureInj (resolved_of_test hconf hres)⟩

/-- **The tool's central claim, for the decision**: a positive verdict says the system the user
wrote has a solution — under the chapter's hypotheses on `ℛ` that no tool checks: confluence, and
that the rules mention none of the public constants §3.1.1's assumption is proved from. -/
theorem sol_of_decideTool {R₀ : List (Rule sig var)} {Γ₀ : CSystem sig var Unit}
    {hwf : sysWFTest Γ₀ = true} {hsub : subtermPropertyTest R₀ = true}
    (hconf : Confluent (RuleList.toRules R₀))
    (hpc : ∀ p ∈ R₀, ∀ i : ℕ, ¬ Occurs (Op.pc i) p.lhs ∧ ¬ Occurs (Op.pc i) p.rhs)
    (hRfree : ∀ p ∈ R₀, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs →
      ¬ FreeSem (RuleList.toRules R₀) f)
    {Λ : XSystem sig var Unit} (h : decideTool R₀ Γ₀ hwf hsub = .found Λ) :
    ∃ θ, Sol (RuleList.toRules R₀) Γ₀ θ := by
  obtain ⟨hder, hres⟩ := good_of_decideTool hconf h
  refine sol_of_resolved_stdStarW (freeConstsInfinite_sig hpc) ?_ ?_ (sysWF_of_test hwf)
    (wfresh_Wof Γ₀) hder hres
  · intro p hp f hf
    obtain ⟨q, hq, hfq⟩ := occurs_of_mem_renClosureInj hp hf
    exact hRfree q (RuleList.mem_toRules.mp hq) f hfq
  · exact conv_of_mem_renClosureInj fun p hp =>
      Relation.EqvGen.rel _ _ (Step.of_mem (RuleList.mem_toRules.mp hp))

/-- **And the solution the tool prints satisfies the system the tool prints**, as for the bounded
search (`canonSol_spec_searchFirst`). -/
theorem canonSol_spec_decideTool {R₀ : List (Rule sig var)}
    {Γ₀ : CSystem sig var Unit} {hwf : sysWFTest Γ₀ = true} {hsub : subtermPropertyTest R₀ = true}
    (hconf : Confluent (RuleList.toRules R₀))
    (hRfree : ∀ p ∈ R₀, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs →
      ¬ FreeSem (RuleList.toRules R₀) f)
    {Λ : XSystem sig var Unit} (h : decideTool R₀ Γ₀ hwf hsub = .found Λ)
    (hk : kindsTest Λ = true) :
    RcOk (canonSol Λ R₀ hk).1 Λ ∧
      XSatBy (RuleList.toRules R₀) (renClosureInj (RuleList.toRules R₀)) false
        (canonSol Λ R₀ hk).1 (canonSol Λ R₀ hk).2 Λ := by
  obtain ⟨hder, hres⟩ := good_of_decideTool hconf h
  have hW := wfresh_Wof Γ₀
  have hwf' := sysWF_of_test hwf
  refine canonSol_spec ?_ (xSysWF_of_derivation' (xSysWF_ofCSystemW hW hwf')
      (xNpsOk_ofCSystemW Γ₀) hder.toTransStar)
    (xSigmaOk_of_derivation' (xSysWF_ofCSystemW hW hwf') (xNpsOk_ofCSystemW Γ₀)
      (xValsOk_ofCSystemW Γ₀) hder.toTransStar) hres hk
  intro p hp f hf
  obtain ⟨q, hq, hfq⟩ := occurs_of_mem_renClosureInj hp hf
  exact hRfree q (RuleList.mem_toRules.mp hq) f hfq

/-! ## And the witness is small (`prop:resume`'s first clause, at the tool)

The verdict carries its derivation as §4.6's count reads it, so the size bound applies to the dag
of the system it exhibits by an explicit polynomial in the input's own
(`ncard_xStSys_le_of_decideSys_found`); and §4.1.1's construction at that system is a solution of
the input whose dag is at most that one plus a vertex per variable read
(`exists_xSatBy_small_of_derivation`). Composed, they are `prop:resume`'s first clause at what the
tool answers — with nothing assumed of the derivation, the search's own phases being the ones the
count reads. -/

/-- **The size bound at the system the tool exhibits**: the four hypotheses are the arithmetic
namings of `ncard_xStSys_le_closed_of_stdTermStar`, read at the encoding of the input and at the
input's rules. -/
theorem ncard_xStSys_le_of_decideTool {R₀ : List (Rule sig var)} {Γ₀ : CSystem sig var Unit}
    {hwf : sysWFTest Γ₀ = true} {hsub : subtermPropertyTest R₀ = true} {B σ P Q : ℕ}
    {Λ : XSystem sig var Unit} (h : decideTool R₀ Γ₀ hwf hsub = .found Λ)
    (hB : ((xStRules (RuleList.toRules R₀)).ncard
        + 2 * xNarr (RuleList.toRules R₀) (ofCSystemW (Wof Γ₀) Γ₀) default)
      * (nPars (ofCSystemW (Wof Γ₀) Γ₀) + 1) ≤ B)
    (hσ : xNarr (RuleList.toRules R₀) (ofCSystemW (Wof Γ₀) Γ₀) default
        + cCount (ofCSystemW (Wof Γ₀) Γ₀) + xLevelSum (RuleList.toRules R₀) (ofCSystemW (Wof Γ₀) Γ₀)
        + xNarr (RuleList.toRules R₀) (ofCSystemW (Wof Γ₀) Γ₀) default * B ≤ σ)
    (hPb : (xKnowSize (ofCSystemW (Wof Γ₀) Γ₀) + σ + 1)
      * (xStRules (RuleList.toRules R₀)).ncard ≤ P)
    (hQb : xNres (ofCSystemW (Wof Γ₀) Γ₀)
        + ((σ + 1) * P + σ) * (xStRules (RuleList.toRules R₀)).ncard
        + (xStRules (RuleList.toRules R₀)).ncard ≤ Q) :
    (xStSys Λ default).ncard ≤ (xStSys (ofCSystemW (Wof Γ₀) Γ₀) default).ncard
      + (xNarr (RuleList.toRules R₀) (ofCSystemW (Wof Γ₀) Γ₀) default
          + ((σ + 1) * (P + Q + P * (xStRules (RuleList.toRules R₀)).ncard) + σ))
        * (xStRules (RuleList.toRules R₀)).ncard := by
  let _ : Fresh sig var := freshNatAbove (reserved R₀ Γ₀)
  rw [decideTool] at h
  exact ncard_xStSys_le_of_decideSys_found _ _ _ _ _ _ _ h hB hσ hPb hQb

/-- **`prop:resume`'s first clause at the tool**: a positive verdict comes with a solution of the
input whose assignment uses only symbols the system or the rules have together with public
constants, and whose **dag is bounded by an explicit polynomial in the encoding's own**. Nothing is
assumed of any derivation: the search walks the enumerators' own steps, and those are the phases
§4.6's count reads. -/
theorem small_sol_of_decideTool {R₀ : List (Rule sig var)} {Γ₀ : CSystem sig var Unit}
    {hwf : sysWFTest Γ₀ = true} {hsub : subtermPropertyTest R₀ = true} {B σ P Q : ℕ}
    (hconf : Confluent (RuleList.toRules R₀))
    (hpc : ∀ p ∈ R₀, ∀ i : ℕ, ¬ Occurs (Op.pc i) p.lhs ∧ ¬ Occurs (Op.pc i) p.rhs)
    (hRfree : ∀ p ∈ R₀, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs →
      ¬ FreeSem (RuleList.toRules R₀) f)
    {Λ : XSystem sig var Unit} (h : decideTool R₀ Γ₀ hwf hsub = .found Λ)
    (hB : ((xStRules (RuleList.toRules R₀)).ncard
        + 2 * xNarr (RuleList.toRules R₀) (ofCSystemW (Wof Γ₀) Γ₀) default)
      * (nPars (ofCSystemW (Wof Γ₀) Γ₀) + 1) ≤ B)
    (hσ : xNarr (RuleList.toRules R₀) (ofCSystemW (Wof Γ₀) Γ₀) default
        + cCount (ofCSystemW (Wof Γ₀) Γ₀) + xLevelSum (RuleList.toRules R₀) (ofCSystemW (Wof Γ₀) Γ₀)
        + xNarr (RuleList.toRules R₀) (ofCSystemW (Wof Γ₀) Γ₀) default * B ≤ σ)
    (hPb : (xKnowSize (ofCSystemW (Wof Γ₀) Γ₀) + σ + 1)
      * (xStRules (RuleList.toRules R₀)).ncard ≤ P)
    (hQb : xNres (ofCSystemW (Wof Γ₀) Γ₀)
        + ((σ + 1) * P + σ) * (xStRules (RuleList.toRules R₀)).ncard
        + (xStRules (RuleList.toRules R₀)).ncard ≤ Q) :
    ∃ (rc : Subst sig var var) (lv : ∀ τ : sig.Srt, var τ → Val sig var Unit τ),
      RcOk rc (ofCSystem Γ₀) ∧
      XSatBy (RuleList.toRules R₀) (renClosureInj (RuleList.toRules R₀)) true rc lv
        (ofCSystem Γ₀) ∧
      (∀ f : sig.Op, (∃ (τ : sig.Srt) (x : var τ) (i : Unit), Occurs f (lv τ x i)) →
        xValOccursOp f (ofCSystem Γ₀) ∨
        (∃ rule ∈ RuleList.toRules R₀, Occurs f rule.lhs ∨ Occurs f rule.rhs) ∨
        (Kinds.Pub f ∧ sig.arity f = 0)) ∧
      ∀ V : Set (Sigma var), V.Finite →
        (xLvSt lv V default).ncard ≤ (xStSys (ofCSystemW (Wof Γ₀) Γ₀) default).ncard
          + (xNarr (RuleList.toRules R₀) (ofCSystemW (Wof Γ₀) Γ₀) default
              + ((σ + 1) * (P + Q + P * (xStRules (RuleList.toRules R₀)).ncard) + σ))
            * (xStRules (RuleList.toRules R₀)).ncard + V.ncard := by
  obtain ⟨hder, hres⟩ := good_of_decideTool hconf h
  have hRfree' : ∀ p ∈ RuleList.toRules R₀, ∀ f,
      Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem (RuleList.toRules R₀) f :=
    fun p hp f hf => hRfree p (RuleList.mem_toRules.mp hp) f hf
  obtain ⟨rc, lv, hrc, hsat, hsym, hsize⟩ :=
    exists_xSatBy_small_of_derivation (E := RuleList.toRules R₀) (R := RuleList.toRules R₀)
      (freeConstsInfinite_sig hpc) renClosureInj_subset_renClosure
      (fun p hp => Relation.EqvGen.rel _ _ (Step.of_mem (RuleList.mem_toRules.mp hp)))
      hRfree' (wfresh_Wof Γ₀) (sysWF_of_test hwf) hder hres
  refine ⟨rc, lv, hrc, hsat, hsym, fun V hV => le_trans (hsize V hV default) ?_⟩
  exact Nat.add_le_add_right (ncard_xStSys_le_of_decideTool h hB hσ hPb hQb) _

/-! ## And the negative verdict

`unsat` says the system has **no** solution. A solution would give, by Proposition 4.30 at the
enumerators' data (`exists_resolved_enum`), a standard derivation the enumerators make from the
encoding to a resolved system — and the completeness of the pruning
(`decideSys_unsat`, `lem:comp_std` at the search) says the search then does not answer `unsat`. The
hypotheses are the chapter's own conditions on `ℛ`, those `exists_searchFirst_of_sol` asks. -/

/-- **The tool's central claim, for the negative verdict**: `unsat` means the system the user wrote
has no solution, under **one** hypothesis on `ℛ`, that it is confluent. The subterm property and
the input's well-formedness are the two tests already passed; termination follows from the former
(Proposition 2.8), and so do the two conditions on the rules' shape that the chapter states apart
— no rule whose left side is a variable, no rule inventing a variable on its right — which is why
they are derived here rather than assumed. -/
theorem not_sol_of_decideTool_unsat {R₀ : List (Rule sig var)}
    {Γ₀ : CSystem sig var Unit} {hwf : sysWFTest Γ₀ = true} {hsub : subtermPropertyTest R₀ = true}
    (hconf : Confluent (RuleList.toRules R₀))
    (h : decideTool R₀ Γ₀ hwf hsub = .unsat) :
    ¬ ∃ θ, Sol (RuleList.toRules R₀) Γ₀ θ := by
  rintro ⟨θ, hsol⟩
  -- the two conditions on the rules' shape are Definition 2.2's, which `hsub` decides
  have hRvar := lhs_ne_var_of_subtermProperty (subtermProperty_of_test hsub)
  have hvars : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset := fun p hp =>
    rhs_varFinset_subset_of_subtermProperty (subtermProperty_of_test hsub) p
      (RuleList.mem_toRules.mpr hp)
  let _ : Fresh sig var := freshNatAbove (reserved R₀ Γ₀)
  obtain ⟨Λ, -, -, hstd, hres, -, -, -⟩ :=
    exists_resolved_enum (i₀ := ()) hvars (subtermProperty_of_test hsub)
      (fun p hp => Relation.EqvGen.rel _ _ (Step.of_mem hp))
      (fun p hp => Relation.EqvGen.rel _ _ (Step.of_mem hp)) hconf hRvar
      (fun _ => pubTerm_cstTerm trivial) (wfresh_Wof Γ₀) (sysWF_of_test hwf) hsol
  rw [decideTool] at h
  exact decideSys_unsat _ hvars hconf _ _ _ _ _ h hstd hres

/-! ## And the two halves together: a satisfiable system has a small solution

`prop:resume`'s first clause, with no verdict in the statement and nothing assumed of any
derivation: the decision answers one of two things, `unsat` says the system has none
(`not_sol_of_decideTool_unsat`), so a system that has a solution is answered `found`, and there the
witness is the bounded one above. The hypotheses are the chapter's own on `ℛ` — confluence, the
subterm property (tested), left sides that are no variables, right sides' variables among the left
sides', no free symbol of the theory in the rules, none of §3.1.1's public constants in them — and
the four arithmetic namings of the polynomial.
-/

/-- **`prop:resume`'s first clause, unconditionally**: a satisfiable input has a solution whose
assignment uses only symbols the system or the rules have together with public constants, and whose
dag is bounded by an explicit polynomial in the encoding's own. -/
theorem exists_small_sol_of_sol {R₀ : List (Rule sig var)} {Γ₀ : CSystem sig var Unit}
    {hwf : sysWFTest Γ₀ = true} {hsub : subtermPropertyTest R₀ = true} {B σ P Q : ℕ}
    (hconf : Confluent (RuleList.toRules R₀))
    (hpc : ∀ p ∈ R₀, ∀ i : ℕ, ¬ Occurs (Op.pc i) p.lhs ∧ ¬ Occurs (Op.pc i) p.rhs)
    (hRfree : ∀ p ∈ R₀, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs →
      ¬ FreeSem (RuleList.toRules R₀) f)
    (hsol : ∃ θ, Sol (RuleList.toRules R₀) Γ₀ θ)
    (hB : ((xStRules (RuleList.toRules R₀)).ncard
        + 2 * xNarr (RuleList.toRules R₀) (ofCSystemW (Wof Γ₀) Γ₀) default)
      * (nPars (ofCSystemW (Wof Γ₀) Γ₀) + 1) ≤ B)
    (hσ : xNarr (RuleList.toRules R₀) (ofCSystemW (Wof Γ₀) Γ₀) default
        + cCount (ofCSystemW (Wof Γ₀) Γ₀) + xLevelSum (RuleList.toRules R₀) (ofCSystemW (Wof Γ₀) Γ₀)
        + xNarr (RuleList.toRules R₀) (ofCSystemW (Wof Γ₀) Γ₀) default * B ≤ σ)
    (hPb : (xKnowSize (ofCSystemW (Wof Γ₀) Γ₀) + σ + 1)
      * (xStRules (RuleList.toRules R₀)).ncard ≤ P)
    (hQb : xNres (ofCSystemW (Wof Γ₀) Γ₀)
        + ((σ + 1) * P + σ) * (xStRules (RuleList.toRules R₀)).ncard
        + (xStRules (RuleList.toRules R₀)).ncard ≤ Q) :
    ∃ (rc : Subst sig var var) (lv : ∀ τ : sig.Srt, var τ → Val sig var Unit τ),
      RcOk rc (ofCSystem Γ₀) ∧
      XSatBy (RuleList.toRules R₀) (renClosureInj (RuleList.toRules R₀)) true rc lv
        (ofCSystem Γ₀) ∧
      (∀ f : sig.Op, (∃ (τ : sig.Srt) (x : var τ) (i : Unit), Occurs f (lv τ x i)) →
        xValOccursOp f (ofCSystem Γ₀) ∨
        (∃ rule ∈ RuleList.toRules R₀, Occurs f rule.lhs ∨ Occurs f rule.rhs) ∨
        (Kinds.Pub f ∧ sig.arity f = 0)) ∧
      ∀ V : Set (Sigma var), V.Finite →
        (xLvSt lv V default).ncard ≤ (xStSys (ofCSystemW (Wof Γ₀) Γ₀) default).ncard
          + (xNarr (RuleList.toRules R₀) (ofCSystemW (Wof Γ₀) Γ₀) default
              + ((σ + 1) * (P + Q + P * (xStRules (RuleList.toRules R₀)).ncard) + σ))
            * (xStRules (RuleList.toRules R₀)).ncard + V.ncard := by
  rcases hv : decideTool R₀ Γ₀ hwf hsub with Λ | _
  · exact small_sol_of_decideTool hconf hpc hRfree hv hB hσ hPb hQb
  · exact absurd hsol (not_sol_of_decideTool_unsat hconf hv)

/-- **And with the polynomial given**, which is `prop:resume`'s first clause as the thesis states
it: a satisfiable input has a solution whose assignment uses only the alphabet the clause allows and
whose dag is at most `resumeBound (2|Σ₀|) |ℛ|_st` plus one vertex per variable read — a polynomial
in the **input's** size whose coefficients depend on `ℛ` only through `|ℛ|_st`. The four arithmetic
hypotheses above are each a bound of `Procedure/Resume.lean`'s own section, the factor two is the
encoding's, so nothing of the polynomial is left to the caller. -/
theorem exists_small_sol_of_sol_poly {R₀ : List (Rule sig var)} {Γ₀ : CSystem sig var Unit}
    {hwf : sysWFTest Γ₀ = true} {hsub : subtermPropertyTest R₀ = true}
    (hconf : Confluent (RuleList.toRules R₀))
    (hpc : ∀ p ∈ R₀, ∀ i : ℕ, ¬ Occurs (Op.pc i) p.lhs ∧ ¬ Occurs (Op.pc i) p.rhs)
    (hRfree : ∀ p ∈ R₀, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs →
      ¬ FreeSem (RuleList.toRules R₀) f)
    (hsol : ∃ θ, Sol (RuleList.toRules R₀) Γ₀ θ) :
    ∃ (rc : Subst sig var var) (lv : ∀ τ : sig.Srt, var τ → Val sig var Unit τ),
      RcOk rc (ofCSystem Γ₀) ∧
      XSatBy (RuleList.toRules R₀) (renClosureInj (RuleList.toRules R₀)) true rc lv
        (ofCSystem Γ₀) ∧
      (∀ f : sig.Op, (∃ (τ : sig.Srt) (x : var τ) (i : Unit), Occurs f (lv τ x i)) →
        xValOccursOp f (ofCSystem Γ₀) ∨
        (∃ rule ∈ RuleList.toRules R₀, Occurs f rule.lhs ∨ Occurs f rule.rhs) ∨
        (Kinds.Pub f ∧ sig.arity f = 0)) ∧
      ∀ V : Set (Sigma var), V.Finite →
        (xLvSt lv V default).ncard
          ≤ resumeBound (2 * cSize Γ₀) (xStRules (RuleList.toRules R₀)).ncard + V.ncard := by
  set Γ := ofCSystemW (Wof Γ₀) Γ₀ with hΓ
  set R := RuleList.toRules R₀ with hR
  set n := xSize Γ (default : Unit) with hn
  set r := (xStRules R).ncard with hr
  have hnarr : xNarr R Γ default ≤ n := xNarr_le_xSize Γ default
  have hpars : nPars Γ ≤ n := nPars_le_xSize Γ default
  have hc : cCount Γ ≤ n := cCount_le_xSize Γ default
  have hknow : xKnowSize Γ ≤ n := xKnowSize_le_xSize Γ default
  have hnres : xNres Γ ≤ n := xNres_le_xSize Γ default
  have hlev : xLevelSum R Γ ≤ (n + 1) * n := xLevelSum_le_xSize Γ default
  have hB : (r + 2 * xNarr R Γ default) * (nPars Γ + 1) ≤ resumeB n r :=
    Nat.mul_le_mul (by omega) (by omega)
  have hσ : xNarr R Γ default + cCount Γ + xLevelSum R Γ + xNarr R Γ default * resumeB n r
      ≤ resumeSigma n r := by
    rw [resumeSigma]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hnarr hc) hlev)
      (Nat.mul_le_mul_right _ hnarr)
  have hPb : (xKnowSize Γ + resumeSigma n r + 1) * r ≤ resumeP n r :=
    Nat.mul_le_mul_right _ (by omega)
  have hQb : xNres Γ + ((resumeSigma n r + 1) * resumeP n r + resumeSigma n r) * r + r
      ≤ resumeQ n r := by
    rw [resumeQ]
    omega
  obtain ⟨rc, lv, hrc, hsat, hsym, hsize⟩ :=
    exists_small_sol_of_sol (hwf := hwf) (hsub := hsub) hconf hpc hRfree hsol
      hB hσ hPb hQb
  refine ⟨rc, lv, hrc, hsat, hsym, fun V hV => ?_⟩
  refine le_trans (le_trans (hsize V hV) ?_)
    (Nat.add_le_add_right (resumeBound_mono (xSize_ofCSystemW_le (Wof Γ₀) Γ₀ default)) V.ncard)
  rw [resumeBound]
  exact Nat.add_le_add_right
    (Nat.add_le_add (ncard_xStSys_le_xSize Γ default) (Nat.mul_le_mul_right _
      (Nat.add_le_add_right hnarr _))) _

end Tool
