import Compute.Decide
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

**What the input must satisfy.** Two of the chapter's hypotheses on `ℛ` are decided here and
reported when they fail: the system's well-formedness (`sysWFTest`) and the subterm property
(`subtermPropertyTest`). Convergence of `ℛ`, and that it mentions no public constant, remain
hypotheses of the soundness theorem (`sol_of_decideTool`), as they are of `sol_of_searchFirst`;
convergence, termination, no rule with a variable left side and no rule inventing a variable are
those of the completeness theorem (`not_sol_of_decideTool_unsat`), as they are of
`exists_searchFirst_of_sol`.
-/

namespace Tool

open Preliminaires Specification Procedure Compute

/-! ## The bounds and the renaming -/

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
    (hsub : SubtermProperty (RuleList.toRules R₀)) (hpub : PubRhs (RuleList.toRules R₀)) :
    letI : Fresh sig var := freshNatAbove (reserved R₀ Γ₀)
    TermData R₀ (avoided R₀ Γ₀) :=
  letI : Fresh sig var := freshNatAbove (reserved R₀ Γ₀)
  { R := toolRules R₀ Γ₀
    Z := toolZ R₀ Γ₀
    Cst := cstTerm sig var
    fin := rulesRen_finite _ (List.finite_toSet R₀)
    subt := subtermProperty_rulesRen (swapRen_inv (ruleBound_le_offset R₀ Γ₀)) hsub
    subt₀ := hsub
    pubRhs := hpub
    cst := fun τ => varFinset_cstTerm τ
    clos := renClosureInj_rulesRen (swapRen_inv (ruleBound_le_offset R₀ Γ₀))
    resvd := xResvdSet_subset_avoided R₀ Γ₀
    avoid := freshNatAbove_avoids _ }

/-- **The decision**, once the three tests the input must pass have passed — well-formedness, the
subterm property, and every closed right-hand side public: the total search from the encoding,
under the supply above the reserved block. The encoding is pre-resolved, totally stratified and
satisfies the parameter-free invariant, which the search carries along. -/
def decideTool (fuel : ℕ) (R₀ : List (Rule sig var)) (Γ₀ : CSystem sig var Unit)
    (hwf : sysWFTest Γ₀ = true) (hsub : subtermPropertyTest R₀ = true)
    (hpub : pubRhsTest R₀ = true) : Verdict sig var Unit :=
  letI : Fresh sig var := freshNatAbove (reserved R₀ Γ₀)
  decideSys (toolData R₀ Γ₀ (subtermProperty_of_test hsub) (pubRhs_of_test hpub)) R₀ fuel
    (ofCSystemW (Wof Γ₀) Γ₀) (xSysOk_ofCSystemW (wfresh_Wof Γ₀) (sysWF_of_test hwf))
    (xAvoids_encoded R₀ Γ₀) (xPreResolved_ofCSystemW (wfresh_Wof Γ₀) (sysWF_of_test hwf))
    (xTotStratSys_ofCSystemW (xSysOk_ofCSystemW (wfresh_Wof Γ₀) (sysWF_of_test hwf)).wf)
    (xParFreePub_ofCSystemW Γ₀)

/-! ## What the verdicts mean -/

/-- **A system the decision exhibits is reached by a standard derivation and is resolved**, the
theory being confluent. -/
theorem good_of_decideTool {fuel : ℕ} {R₀ : List (Rule sig var)} {Γ₀ : CSystem sig var Unit}
    {hwf : sysWFTest Γ₀ = true} {hsub : subtermPropertyTest R₀ = true}
    {hpub : pubRhsTest R₀ = true} (hconf : Confluent (RuleList.toRules R₀))
    {Λ : XSystem sig var Unit} (h : decideTool fuel R₀ Γ₀ hwf hsub hpub = .found Λ) :
    XStdStar (renClosureInj (RuleList.toRules R₀)) (ofCSystemW (Wof Γ₀) Γ₀) Λ ∧
      XResolved (RuleList.toRules R₀) (renClosureInj (RuleList.toRules R₀)) Λ := by
  let _ : Fresh sig var := freshNatAbove (reserved R₀ Γ₀)
  rw [decideTool] at h
  obtain ⟨hder, hres⟩ := decideSys_found _ _ _ _ _ _ _ h
  exact ⟨hder, xResolved_renClosureInj (resolved_of_test hconf hres)⟩

/-- **The tool's central claim, for the decision**: a positive verdict says the system the user
wrote has a solution — under the chapter's hypotheses on `ℛ` that no tool checks: confluence, and
that the rules mention none of the public constants §3.1.1's assumption is proved from. -/
theorem sol_of_decideTool {fuel : ℕ} {R₀ : List (Rule sig var)} {Γ₀ : CSystem sig var Unit}
    {hwf : sysWFTest Γ₀ = true} {hsub : subtermPropertyTest R₀ = true}
    {hpub : pubRhsTest R₀ = true} (hconf : Confluent (RuleList.toRules R₀))
    (hpc : ∀ p ∈ R₀, ∀ i : ℕ, ¬ Occurs (Op.pc i) p.lhs ∧ ¬ Occurs (Op.pc i) p.rhs)
    (hRfree : ∀ p ∈ R₀, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs →
      ¬ FreeSem (RuleList.toRules R₀) f)
    {Λ : XSystem sig var Unit} (h : decideTool fuel R₀ Γ₀ hwf hsub hpub = .found Λ) :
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
theorem canonSol_spec_decideTool {fuel : ℕ} {R₀ : List (Rule sig var)}
    {Γ₀ : CSystem sig var Unit} {hwf : sysWFTest Γ₀ = true} {hsub : subtermPropertyTest R₀ = true}
    {hpub : pubRhsTest R₀ = true} (hconf : Confluent (RuleList.toRules R₀))
    (hRfree : ∀ p ∈ R₀, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs →
      ¬ FreeSem (RuleList.toRules R₀) f)
    {Λ : XSystem sig var Unit} (h : decideTool fuel R₀ Γ₀ hwf hsub hpub = .found Λ)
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

/-! ## And the negative verdict

`unsat` says the system has **no** solution. A solution would give, by Proposition 4.30 at the
enumerators' data (`exists_resolved_enum`), a standard derivation the enumerators make from the
encoding to a resolved system, at every fuel from some point on — hence at the search's own fuel,
the enumerators not reading it (`xStdEnum_fuel`) — and the completeness of the pruning
(`decideSys_unsat`, `lem:comp_std` at the search) says the search then does not answer `unsat`. The
hypotheses are the chapter's own conditions on `ℛ`, those `exists_searchFirst_of_sol` asks. -/

/-- **The tool's central claim, for the negative verdict**: `unsat` means the system the user wrote
has no solution, under the chapter's hypotheses on `ℛ` — convergence, termination, no rule whose
left side is a variable, no rule inventing a variable — the subterm property, the publicity of the
closed right-hand sides and the input's well-formedness being the three tests already passed. -/
theorem not_sol_of_decideTool_unsat {fuel : ℕ} {R₀ : List (Rule sig var)}
    {Γ₀ : CSystem sig var Unit} {hwf : sysWFTest Γ₀ = true} {hsub : subtermPropertyTest R₀ = true}
    {hpub : pubRhsTest R₀ = true}
    (hconf : Confluent (RuleList.toRules R₀)) (hterm : Terminating (RuleList.toRules R₀))
    (hRvar : ∀ (υ : sig.Srt) (l r : Term sig var υ),
      (⟨υ, l, r⟩ : Rule sig var) ∈ RuleList.toRules R₀ → ∀ y : var υ, l ≠ Term.var y)
    (hvars : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    (h : decideTool fuel R₀ Γ₀ hwf hsub hpub = .unsat) :
    ¬ ∃ θ, Sol (RuleList.toRules R₀) Γ₀ θ := by
  rintro ⟨θ, hsol⟩
  let _ : Fresh sig var := freshNatAbove (reserved R₀ Γ₀)
  obtain ⟨Λ, -, -, hstd, hres, -, -, -⟩ :=
    exists_resolved_enum (i₀ := ()) hvars (subtermProperty_of_test hsub)
      (fun p hp => Relation.EqvGen.rel _ _ (Step.of_mem hp))
      (fun p hp => Relation.EqvGen.rel _ _ (Step.of_mem hp)) hconf hterm hRvar
      (fun _ => pubTerm_cstTerm trivial) (wfresh_Wof Γ₀) (sysWF_of_test hwf) hsol
  obtain ⟨N, hN⟩ := hstd
  rw [decideTool] at h
  exact decideSys_unsat _ hvars hconf _ _ _ _ _ h (xStdEnum_fuel (hN N le_rfl)) hres

end Tool
