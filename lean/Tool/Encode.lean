import Tool.Witness
import Compute.Search
import Compute.Enum
import Procedure.Criterion

/-!
# The input as the thesis' own system

The procedure runs on §4.1's *extended* systems, and a tool that reads one directly answers about
it: the verdict is then "a standard derivation reaches a resolved system", which is
`sol_iff_exists_resolved`'s right-hand side **only when the system it started from is the encoding
of a chapter-3 one**. That is a condition on the input, and the honest thing is to read the input as
the system the thesis' question is about — `Σ = Φ; 𝒞`, a frame and some constraints — and to
*encode* it.

The encoding is `ofCSystemW W Σ`, which turns `w ▷ t` into a parameter and an environment rule and
gives each constraint a second-order name `W τ x`. §4.1 asks those names to be fresh for the system
and distinct, which is `WFresh`; here they are `x` shifted above every index the system mentions, so
both hold by construction and the shift lands them in the residue the printer shows as `X…`.

What the verdict then means is `sol_of_resolved_stdStarW`: **the system the user wrote has a
solution**, in chapter 3's sense. What that still rests on is named in `sol_of_searchFirst` — the
rewrite rules' own conditions, which no tool can check, and `SysWF`, which is syntactic and which
`sysWFTest` decides.
-/

namespace Tool

open Preliminaires Specification Procedure Compute

/-! ## `SysWF`, decided

Two finite tests per item, read against the prefix: the variable it binds is new, and the variables
its values mention are ones the constraints before it ask for. The recursion carries the prefix,
because that is how `SysWF` is stated — one item at a time, on the right.
-/

/-- The two tests at one item, against the prefix. -/
def itemWFTest (Γ : CSystem sig var Unit) (it : Item sig var Unit) : Bool :=
  decide (∀ p, Item.bound it = some p → p ∉ csBoundFinset Γ) &&
    decide (∀ p ∈ Item.varSetFinset it, p ∈ csDedFinset Γ)

/-- **The test**, carrying the prefix it has checked. -/
def sysWFAux (Γ : CSystem sig var Unit) : CSystem sig var Unit → Bool
  | [] => true
  | it :: rest => itemWFTest Γ it && sysWFAux (Γ ++ [it]) rest

/-- **And its soundness**, which is `SysWF.snoc` applied along the list. -/
theorem sysWF_of_aux : ∀ (Γ Δ : CSystem sig var Unit), SysWF Γ → sysWFAux Γ Δ = true →
    SysWF (Γ ++ Δ)
  | Γ, [], hΓ, _ => by simpa using hΓ
  | Γ, it :: rest, hΓ, h => by
    rw [sysWFAux, Bool.and_eq_true] at h
    obtain ⟨hit, hrest⟩ := h
    rw [itemWFTest, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at hit
    have hstep : SysWF (Γ ++ [it]) :=
      SysWF.snoc hΓ (fun p hp hc => hit.1 p hp (mem_csBoundFinset.mpr hc))
        (fun p hp => mem_csDedFinset.mp (hit.2 p (Item.mem_varSetFinset.mpr hp)))
    have := sysWF_of_aux (Γ ++ [it]) rest hstep hrest
    rwa [List.append_assoc, List.singleton_append] at this

/-- **Whether the system the user wrote is well formed**, which is what the criterion asks of it. -/
def sysWFTest (Γ₀ : CSystem sig var Unit) : Bool := sysWFAux [] Γ₀

theorem sysWF_of_test {Γ₀ : CSystem sig var Unit} (h : sysWFTest Γ₀ = true) : SysWF Γ₀ := by
  have := sysWF_of_aux [] Γ₀ SysWF.nil h
  rwa [List.nil_append] at this

/-- **And the test is complete**: a system it rejects is not well formed. The two readings at one
item are exactly `SysWF.snoc`'s two premises, and a prefix of a well-formed system is well formed
(`SysWF.of_append_left`), so a failure at any item is a failure of the whole system. This is what
the tool's first verdict says, and without it that verdict would be a claim about the program
rather than about the input. -/
theorem not_sysWF_of_aux : ∀ (Γ Δ : CSystem sig var Unit), sysWFAux Γ Δ = false →
    ¬ SysWF (Γ ++ Δ)
  | Γ, [], h => by simp [sysWFAux] at h
  | Γ, it :: rest, h => by
    intro hwf
    rw [sysWFAux, Bool.and_eq_false_iff] at h
    rcases h with hit | hrest
    · have hpre : SysWF (Γ ++ [it]) := SysWF.of_append_left (Δ := rest) (by
        rwa [List.append_assoc, List.singleton_append])
      obtain ⟨-, hb, hv⟩ := hpre.snoc_inv
      rw [itemWFTest, Bool.and_eq_false_iff, decide_eq_false_iff_not,
        decide_eq_false_iff_not] at hit
      rcases hit with hit | hit
      · exact hit fun p hp hc => hb p hp (mem_csBoundFinset.mp hc)
      · exact hit fun p hp => mem_csDedFinset.mpr (hv (Item.mem_varSetFinset.mp hp))
    · refine not_sysWF_of_aux (Γ ++ [it]) rest hrest ?_
      rwa [List.append_assoc, List.singleton_append]

theorem not_sysWF_of_test {Γ₀ : CSystem sig var Unit} (h : sysWFTest Γ₀ = false) :
    ¬ SysWF Γ₀ := by
  have := not_sysWF_of_aux [] Γ₀ h
  rwa [List.nil_append] at this

/-! ## The second-order names -/

/-- A bound above every variable index the system mentions. -/
def maxVar (Γ₀ : CSystem sig var Unit) : ℕ :=
  ((xVarsFinset (ofCSystem Γ₀)).image fun p => p.2).sup id + 1

theorem lt_maxVar {Γ₀ : CSystem sig var Unit} {p : Sigma var}
    (hp : p ∈ xVars (ofCSystem Γ₀)) : p.2 < maxVar Γ₀ := by
  have h : p.2 ∈ (xVarsFinset (ofCSystem Γ₀)).image fun p => p.2 :=
    Finset.mem_image.mpr ⟨p, mem_xVarsFinset.mpr hp, rfl⟩
  have hle := Finset.le_sup (f := id) h
  simp only [id_eq] at hle
  exact Nat.lt_succ_of_le hle

/-- **The second-order names the encoding gives the constraints**: the variable shifted above
everything the system mentions, which makes them fresh and keeps them distinct — and the shift is
`1` more than a multiple of 3, so a constraint's own variable, which the input writes `x…`, gets a
name the printer writes `X…`. -/
def Wof (Γ₀ : CSystem sig var Unit) : ∀ τ : sig.Srt, var τ → var τ :=
  fun _ x => x + (3 * maxVar Γ₀ + 1)

/-- **And they are what §4.1 asks for.** -/
theorem wfresh_Wof (Γ₀ : CSystem sig var Unit) : WFresh (Wof Γ₀) Γ₀ where
  fresh := by
    intro τ x hc
    have h : Wof Γ₀ τ x < maxVar Γ₀ := lt_maxVar hc
    rw [Wof] at h
    refine absurd h (Nat.not_lt.mpr (le_trans ?_ (Nat.le_add_left (3 * maxVar Γ₀ + 1) x)))
    exact Nat.le_succ_of_le (Nat.le_mul_of_pos_left (maxVar Γ₀) (by norm_num))
  inj := by
    intro τ x y h
    rw [Wof] at h
    exact Nat.add_right_cancel h

/-! ## What the verdict means -/

/-- **The tool's central claim.** A positive answer of the search, run on the *encoding* of the
system the user wrote, says that system has a solution in chapter 3's sense. What it rests on is
here: the rewrite rules are convergent-and-agreeing in the two ways the criterion asks
(`hRfree`, `hRE`), they do not mention the public constants §3.1.1's assumption is proved from
(`hpc`, which is the **test** `noPcTest` rather than the chapter's quantified statement, spent
through `noPc_of_test`), and the system is well formed (`hwf`, which `sysWFTest` decides). -/
theorem sol_of_searchFirst {Γ₀ : CSystem sig var Unit} {E R₀ : List (Rule sig var)}
    {depth phases : ℕ} {hsub : SubtermProperty (RuleList.toRules E)} {Λ : XSystem sig var Unit}
    (hconf : Confluent (RuleList.toRules E))
    (hpc : noPcTest E = true)
    (hRfree : ∀ p ∈ R₀, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs →
      ¬ FreeSem (RuleList.toRules E) f)
    (hRE : ∀ p ∈ R₀, Conv (RuleList.toRules E) p.lhs p.rhs)
    (hwf : SysWF Γ₀)
    (h : searchFirst? depth phases E R₀ hsub (ofCSystemW (Wof Γ₀) Γ₀) = some Λ) :
    ∃ θ, Sol (RuleList.toRules E) Γ₀ θ := by
  obtain ⟨hder, hres⟩ := searchFirst?_sound hconf h
  refine sol_of_resolved_stdStarW (freeConstsInfinite_sig (noPc_of_test hpc)) ?_ ?_ hwf
    (wfresh_Wof Γ₀) hder hres
  · intro p hp f hf
    obtain ⟨q, hq, hfq⟩ := occurs_of_mem_renClosureInj hp hf
    exact hRfree q (RuleList.mem_toRules.mp hq) f hfq
  · exact conv_of_mem_renClosureInj fun p hp => hRE p (RuleList.mem_toRules.mp hp)


/-- **And the solution the tool prints satisfies the system the tool prints.** `canonSol_spec` asks
three things of that system beyond `kindsTest`, and all three are properties of what the search
reaches: it is resolved (`searchFirst?_sound`), and well-formedness and `σ` being a substitution
travel along a derivation from an encoded system (`xSysWF_of_derivation'`,
`xSigmaOk_of_derivation'`). So the second half of the positive verdict — the assignment it displays
— is a claim about the printed system and not a pointer to a theorem about some other one. -/
theorem canonSol_spec_searchFirst {Γ₀ : CSystem sig var Unit} {E R₀ : List (Rule sig var)}
    {depth phases : ℕ} {hsub : SubtermProperty (RuleList.toRules E)} {Λ : XSystem sig var Unit}
    (hconf : Confluent (RuleList.toRules E))
    (hRfree : ∀ p ∈ R₀, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs →
      ¬ FreeSem (RuleList.toRules E) f)
    (hwf : SysWF Γ₀)
    (h : searchFirst? depth phases E R₀ hsub (ofCSystemW (Wof Γ₀) Γ₀) = some Λ)
    (hk : kindsTest Λ = true) :
    RcOk (canonSol Λ E hk).1 Λ ∧
      XSatBy (RuleList.toRules E) (renClosureInj (RuleList.toRules R₀)) false
        (canonSol Λ E hk).1 (canonSol Λ E hk).2 Λ := by
  obtain ⟨hder, hres⟩ := searchFirst?_sound hconf h
  have hW := wfresh_Wof Γ₀
  refine canonSol_spec ?_ (xSysWF_of_derivation' (xSysWF_ofCSystemW hW hwf)
      (xNpsOk_ofCSystemW Γ₀) hder.toTransStar)
    (xSigmaOk_of_derivation' (xSysWF_ofCSystemW hW hwf) (xNpsOk_ofCSystemW Γ₀)
      (xValsOk_ofCSystemW Γ₀) hder.toTransStar) hres hk
  intro p hp f hf
  obtain ⟨q, hq, hfq⟩ := occurs_of_mem_renClosureInj hp hf
  exact hRfree q (RuleList.mem_toRules.mp hq) f hfq

/-- **And the claim the other way round.** If the system the user wrote has a solution, then the
search *finds* a resolved system — at some depth and number of phases.

Nothing is assumed here beyond the chapter's own hypotheses about `ℛ`. The standard derivation
`prop:completude` builds is **one the enumerators make** (`exists_resolved_enum`): every choice the
ten rules leave free is settled the enumeration's way — the record list each of the six rules that
unify keeps is §2.2's own answer, the decomposition the two `Context` rules read is the one
`decompList` lists, and the cut their block goes at is one of `cuts` — so no renaming and no
re-derivation stands between the chapter's derivation and the search's.

There is no fuel anywhere: the unifier and the normaliser are well-founded recursions, and the
resolved endpoint passes the test outright (`test_of_resolved`).

The rest is the chapter's: `ℛ` confluent — termination following from the subterm property,
`prop:term_theorie_st` — and the input well formed, which `sysWFTest` decides; and, as everywhere
here, `ℛ` read as both the theory and the rewrite system, so the two agreement conditions hold of
themselves. The two conditions on the rules' *shape* — no rule whose left side is a variable, no
rule inventing a variable on its right — are not assumed: both follow from the subterm property,
which is `def:theorie_st` (`lhs_ne_var_of_subtermProperty`,
`rhs_varFinset_subset_of_subtermProperty`). -/
theorem exists_searchFirst_of_sol {Γ₀ : CSystem sig var Unit} {R₀ : List (Rule sig var)}
    (hsub : SubtermProperty (RuleList.toRules R₀)) (hconf : Confluent (RuleList.toRules R₀))
    (hwf : SysWF Γ₀) (hsol : ∃ θ, Sol (RuleList.toRules R₀) Γ₀ θ) :
    ∃ (depth phases : ℕ) (Λ : XSystem sig var Unit),
      searchFirst? depth phases R₀ R₀ hsub (ofCSystemW (Wof Γ₀) Γ₀) = some Λ := by
  -- the two conditions on the rules' shape are `def:theorie_st`'s, which `hsub` is
  have hRvar := lhs_ne_var_of_subtermProperty hsub
  have hvars : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset := fun p hp =>
    rhs_varFinset_subset_of_subtermProperty hsub p (RuleList.mem_toRules.mpr hp)
  obtain ⟨θ, hsol⟩ := hsol
  obtain ⟨Λ, -, -, hstd, hres, -, -, -⟩ :=
    exists_resolved_enum (i₀ := ()) hvars hsub
      (fun p hp => Relation.EqvGen.rel _ _ (Step.of_mem hp))
      (fun p hp => Relation.EqvGen.rel _ _ (Step.of_mem hp)) hconf hRvar
      (fun _ => pubTerm_cstTerm trivial) (wfresh_Wof Γ₀) hwf hsol
  obtain ⟨depth, phases, hsearch⟩ := search_complete hvars hvars hstd
    (test_of_resolved (hsub := hsub) hconf hres.of_renClosureInj)
  obtain ⟨Λ', hfind⟩ := searchFirst?_isSome hsearch
  exact ⟨depth, phases, Λ', hfind⟩

end Tool
