import Tool.Include
import Procedure.Twin

/-!
# The second mode's negative verdict at a leaf: refutation

`Tool/Include.lean` reads a positive answer of the leaf test as inclusion. This file reads a
**negative** one: the canonical solution of the tested system, read as a solution of the other
system, does not solve it (`solTest` answers `false`), or one of the equations fails under it in
the other system's frame (`holdsTest` answers `false`, at one of the leaf's own equations or at a
pending one). Either is a refutation of the inclusion — a solution of the first system with the
test appended that does not solve the second with the test appended
(`Tool.exists_sol_not_sol_of_leafIncl_false`).

The refutations share their first step, which is the soundness of the procedure read at the tool's
leaf: the canonical solution of the tested system is a solution of the leaf's strip
(`canonSol_spec`, the appended equations costing nothing), hence of the leaf
(`xSatBy_of_xCore`), hence — by Proposition 4.12's invariant carried along the derivation
(`XReach.sound`) — of the encoding of the first system, and so, read at the constraints' own names,
a chapter-3 solution of it (`sol_csRead_canonSol`). For the first refutation that solution is the
witness as it stands. For the others the witness re-points the test pair to the two sides of the
failing equation: they compute the same value in the first system's frame, because every equation a
derivation collects is `Φ₀`-correct (`XReach.phiOk`, read at the canonical solution patched to the
renamed binders), and different values in the second's, which is what the test said.

A **pending** equation is not an equation of the leaf but of the pruned twin of a phase from a
node above the leaf (`PendTwin`, `Compute/Leaves.lean`), so its `Φ₀`-correctness is read at the
twin: the leaf's canonical solution is a weak solution of that node (`xStdStar_sound`), hence — the
records the twin has and the node has not given the values they record — of the twin
(`exists_weak_of_subN`, `Procedure/Twin.lean`), where Proposition 4.12 applies. The twin's own
records bind variables fresh for the node, minted by the supply, which at the tool's supply lie
above every variable of the input (`minted_not_mem_encoded`), so the first system's frame does not
see the change.
-/

namespace Tool

open Preliminaires Specification Procedure Compute

/-! ## The solution test, complete -/

theorem not_itemOk_of_itemTest_false {E : List (Rule sig var)}
    {hsub : SubtermProperty (RuleList.toRules E)} (hconf : Confluent (RuleList.toRules E))
    {θ : Subst sig var var} {pre : CSystem sig var Unit} {it : Item sig var Unit}
    (h : itemTest E hsub θ pre it = false) : ¬ ItemOk (RuleList.toRules E) θ pre it := by
  cases it with
  | pub w t => simp [itemTest] at h
  | ded x =>
    simp only [itemTest] at h
    intro hok
    have : recipeTestCS pre (θ () x) = true := by
      rw [recipeTestCS, Bool.and_eq_true]
      exact ⟨decide_eq_true hok.1, decide_eq_true fun p hp => hok.2 (Finset.mem_coe.mpr hp)⟩
    rw [h] at this
    exact Bool.false_ne_true this
  | eq u v =>
    intro hok
    exact (convDec_eq_false hconf).mp h (hok ())
  | neq u v =>
    intro hok
    simp only [itemTest, Bool.not_eq_false'] at h
    exact hok () ((convDec_eq_true hconf).mp h)

theorem not_sol_of_solTestFrom_false {E : List (Rule sig var)}
    {hsub : SubtermProperty (RuleList.toRules E)} (hconf : Confluent (RuleList.toRules E))
    {θ : Subst sig var var} :
    ∀ (pre rest : CSystem sig var Unit), solTestFrom E hsub θ pre rest = false →
      ¬ Sol (RuleList.toRules E) (pre ++ rest) θ
  | _, [], h, _ => by simp [solTestFrom] at h
  | pre, it :: rest, h, hsol => by
    rw [solTestFrom, Bool.and_eq_false_iff] at h
    rcases h with hit | h
    · have hsol' : Sol (RuleList.toRules E) (pre ++ [it]) θ :=
        Sol_of_append (by rwa [List.append_assoc, List.singleton_append])
      exact not_itemOk_of_itemTest_false hconf hit (Sol_snoc.mp hsol').2
    · rw [← List.singleton_append, ← List.append_assoc] at hsol
      exact not_sol_of_solTestFrom_false hconf (pre ++ [it]) rest h hsol

/-- **`θ ⊭ Σ`, decided.** -/
theorem not_sol_of_solTest_false {E : List (Rule sig var)}
    {hsub : SubtermProperty (RuleList.toRules E)} (hconf : Confluent (RuleList.toRules E))
    {θ : Subst sig var var} {Γ : CSystem sig var Unit} (h : solTest E hsub θ Γ = false) :
    ¬ Sol (RuleList.toRules E) Γ θ := by
  have := not_sol_of_solTestFrom_false hconf [] Γ h
  simpa using this

/-- **And an equation test that fails names a failing equation.** -/
theorem exists_fail_of_holdsTest_false {E : List (Rule sig var)}
    {hsub : SubtermProperty (RuleList.toRules E)} (hconf : Confluent (RuleList.toRules E))
    {Γ' : CSystem sig var Unit} {W : ∀ τ : sig.Srt, var τ → var τ} {σ : Subst sig var var}
    {Λ : XSystem sig var Unit} (h : holdsTest E hsub Γ' W σ Λ = false) :
    ∃ (Zs : List (Sigma var)) (M N : Term sig var ()), XItem.eqn Zs M N ∈ Λ ∧
      ¬ Val.Eqv (RuleList.toRules E) (dsubst (fo (csRead W Γ' σ) Γ') (M.subst σ))
        (dsubst (fo (csRead W Γ' σ) Γ') (N.subst σ)) := by
  obtain ⟨q, hq, hf⟩ := exists_eq_false_of_all_eq_false h
  obtain ⟨Zs, M, N⟩ := q
  exact ⟨Zs, M, N, mem_eqnPairs hq, fun hc => (convDec_eq_false hconf).mp hf (hc ())⟩

/-! ## Satisfaction and the strip, back

`Compute/Strip.lean` says the stripped leaf is satisfied by every assignment satisfying the leaf;
the refutation needs the converse, the equations costing an assignment nothing, and that a
satisfying assignment of the tested system satisfies the strip it starts with.
-/

section Back

variable {S : Signature} {α : S.Srt → Type} {ι : Type} [Kinds S] [DecidableEq (Sigma α)]
  {E R : Rules S α} {weak : Bool} {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

theorem xItemOk_of_xCore {Γ pre : XSystem S α ι} {it : XItem S α ι}
    (h : XItemOk E R weak rc lv (xCore Γ) (xCore pre) it) : XItemOk E R weak rc lv Γ pre it := by
  cases it with
  | ded X t =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨by rw [XRecipe, xPars_xCore] at h1; exact h1, ?_⟩
    rw [xFacts_xCore] at h2
    exact h2
  | _ => exact h

theorem xRunsFrom_of_xCore {Γ : XSystem S α ι} :
    ∀ {pre rest : XSystem S α ι},
      XRunsFrom E R weak rc lv (xCore Γ) (xCore pre) (xCore rest) →
        XRunsFrom E R weak rc lv Γ pre rest
  | _, [], _ => trivial
  | pre, it :: rest, h => by
    by_cases he : XItem.IsEqn it
    · rw [xCore_cons_of_eqn he] at h
      refine ⟨?_, xRunsFrom_of_xCore (pre := pre ++ [it]) (by
        rw [xCore_append, xCore_singleton_of_eqn he, List.append_nil]; exact h)⟩
      obtain ⟨Zs, τ, A, B, rfl⟩ := he.exists
      trivial
    · rw [xCore_cons_of_not_eqn he] at h
      obtain ⟨hit, hrest⟩ := h
      refine ⟨xItemOk_of_xCore hit, xRunsFrom_of_xCore (pre := pre ++ [it]) ?_⟩
      rw [xCore_append, xCore_singleton_of_not_eqn he]
      exact hrest

/-- **An assignment satisfying the strip satisfies the leaf.** -/
theorem xSatBy_of_xCore {Γ : XSystem S α ι} (h : XSatBy E R weak rc lv (xCore Γ)) :
    XSatBy E R weak rc lv Γ :=
  xRunsFrom_of_xCore (pre := []) h

end Back

section Back₀

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-- Equations contribute no fact. -/
theorem xFacts_eqns {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Q : XSystem S α ι}
    (hQ : ∀ e ∈ Q, XItem.IsEqn e) : xFacts rc lv Q = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun F hF => ?_
  obtain ⟨e, he, hf⟩ := List.mem_map.mp hF
  obtain ⟨Zs, τ, A, B, rfl⟩ := (hQ e he).exists
  cases hf

/-- Nor resolve a first-order variable. -/
theorem not_mem_xSolvedFo_eqns {Q : XSystem S α ι} (hQ : ∀ e ∈ Q, XItem.IsEqn e) (q : Sigma α) :
    q ∉ xSolvedFo Q := fun hq => by
  obtain ⟨e, he, hf⟩ := List.mem_map.mp hq
  obtain ⟨Zs, τ, A, B, rfl⟩ := (hQ e he).exists
  cases hf

variable [DecidableEq (Sigma α)]

/-- **The values invariant survives the strip** -/
theorem xValsOk_xCore {Γ : XSystem S α ι} (h : XValsOk Γ) : XValsOk (xCore Γ) := by
  intro it hit p hp hc
  exact h it (mem_xCore.mp hit).1 p hp (mem_map_xCore (fun e he => by
    obtain ⟨_, _, _, _, rfl⟩ := he.exists
    rfl) |>.mp hc)

/-- **and equations appended.** -/
theorem xValsOk_append_eqns {Λ Q : XSystem S α ι} (hQ : ∀ e ∈ Q, XItem.IsEqn e)
    (h : XValsOk Λ) : XValsOk (Λ ++ Q) := by
  intro it hit p hp hc
  have hc' : p ∈ xSolvedFo Λ := by
    obtain ⟨e, he, hf⟩ := List.mem_map.mp hc
    rcases List.mem_append.mp he with he | he
    · exact List.mem_map.mpr ⟨e, he, hf⟩
    · exact absurd (List.mem_map.mpr ⟨e, he, hf⟩) (not_mem_xSolvedFo_eqns hQ p)
  rcases List.mem_append.mp hit with hit | hit
  · exact h it hit p hp hc'
  · obtain ⟨Zs, τ, A, B, rfl⟩ := (hQ it hit).exists
    exact hp

/-- The facts read the recipes of the rules only. -/
theorem xFacts_congr_know {rc rc' : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    {Γ : XSystem S α ι}
    (h : ∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), XItem.know M t ∈ Γ →
      ∀ p ∈ M.varFinset, rc' p.1 p.2 = rc p.1 p.2) :
    xFacts rc' lv Γ = xFacts rc lv Γ := by
  have hitem : ∀ it ∈ Γ, XItem.fact rc' lv it = XItem.fact rc lv it := by
    intro it hit
    cases it with
    | know M t =>
      have hM : M.subst rc' = M.subst rc := Term.subst_congr fun p hp => h _ M t hit p hp
      rw [XItem.fact, XItem.fact, hM]
    | _ => rfl
  ext F
  constructor
  · intro hF
    obtain ⟨it, hit, hf⟩ := List.mem_map.mp hF
    exact List.mem_map.mpr ⟨it, hit, by rw [← hitem it hit]; exact hf⟩
  · intro hF
    obtain ⟨it, hit, hf⟩ := List.mem_map.mp hF
    exact List.mem_map.mpr ⟨it, hit, by rw [hitem it hit]; exact hf⟩

end Back₀

section Back₁

variable {S : Signature} {α : S.Srt → Type} {ι : Type} [Kinds S] [DecidableEq (Sigma α)]
  {E R : Rules S α} {weak : Bool} {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **An assignment satisfying a system with equations appended satisfies the system.** -/
theorem xSatBy_of_append_eqns {Λ Q : XSystem S α ι} (hQ : ∀ e ∈ Q, XItem.IsEqn e)
    (h : XSatBy E R weak rc lv (Λ ++ Q)) : XSatBy E R weak rc lv Λ := by
  have h1 := ((XRunsFrom_append _ _ _ _).mp h).1
  exact xRunsFrom_congr_facts (by rw [xFacts_append, xFacts_eqns hQ, Set.union_empty]) _ _ h1

end Back₁


/-! ## An assignment patched at an equation's binders

The validity of an equation a derivation collects (`XPhiOk`) is read under any weak solution of the
system, and the refutation reads it under the canonical solution of the *tested* system, whose
binders are the renamed ones. So the canonical solution is patched at the original binders to what
it gives the renamed ones; it still solves the leaf, the binders occurring in no constraint, record
or rule.
-/

section Patch

variable {S : Signature} {α : S.Srt → Type} {ι : Type} [Kinds S] [DecidableEq (Sigma α)]
  {E R : Rules S α} {weak : Bool} {rc rc' : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **A rule's or a record's recipe mentions no binder** of a well-formed system. -/
theorem not_mem_binders_of_recipeOpen {Γ : XSystem S α ι} (hwf : XSysWF Γ)
    {Zs : List (Sigma α)} (hZs : Zs ∈ xBinders Γ) {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt}
    {M : Term S α τ} (hdec : Γ = Γ₁ ++ Γ₂) (hM : XRecipeOpen Γ₁ M) {p : Sigma α}
    (hp : p ∈ M.varFinset) : p ∉ Zs := by
  intro hpZ
  rcases hM.2 (Finset.mem_coe.mpr hp) with h | h
  · exact not_mem_xPars_of_binder hwf hZs hpZ (by rw [hdec, xPars_append]; exact Or.inl h)
  · exact not_mem_xDed_of_binder hwf hZs hpZ (by rw [hdec, xDed_append]; exact Or.inl h)

theorem xItemOk_patch {Γ pre : XSystem S α ι} (hwf : XSysWF Γ) {Zs : List (Sigma α)}
    (hZs : Zs ∈ xBinders Γ) (hagree : ∀ p : Sigma α, p ∉ Zs → rc' p.1 p.2 = rc p.1 p.2)
    {it : XItem S α ι} (hit : it ∈ Γ) (hok : XItemOk E R weak rc lv Γ pre it) :
    XItemOk E R weak rc' lv Γ pre it := by
  have hfacts : xFacts rc' lv Γ = xFacts rc lv Γ := xFacts_congr_know fun τ M t hkn p hp => by
    obtain ⟨Γ₁, Γ₂, hdec⟩ := List.append_of_mem hkn
    exact hagree p (not_mem_binders_of_recipeOpen hwf hZs hdec (hwf.recipesOk_of_eq hdec) hp)
  cases it with
  | ded X t =>
    have hX : rc' _ X = rc _ X := hagree _ (not_mem_xDed_of_binder hwf hZs ·
      (List.mem_map.mpr ⟨_, hit, rfl⟩))
    simp only [XItemOk] at hok ⊢
    rw [hX, hfacts]
    exact hok
  | solSo X M =>
    have hX : rc' _ X = rc _ X := hagree _ (not_mem_xSolvedSo_of_binder hwf hZs ·
      (List.mem_map.mpr ⟨_, hit, rfl⟩))
    obtain ⟨Γ₁, Γ₂, hdec⟩ := List.append_of_mem hit
    have hM : M.subst rc' = M.subst rc := Term.subst_congr fun p hp =>
      hagree p (not_mem_binders_of_recipeOpen hwf hZs hdec (hwf.recipesOk_of_eq hdec) hp)
    simp only [XItemOk] at hok ⊢
    rw [hX, hM]
    exact hok
  | pub w => exact trivial
  | know M t => exact trivial
  | eqn Zs M N => exact trivial
  | eq u v => exact hok
  | neq u v => exact hok
  | norm t => exact hok
  | solFo x t => exact hok

/-- **An assignment patched at an equation's binders still satisfies the system.** -/
theorem xSatBy_patch {Γ : XSystem S α ι} (hwf : XSysWF Γ) {Zs : List (Sigma α)}
    (hZs : Zs ∈ xBinders Γ) (hagree : ∀ p : Sigma α, p ∉ Zs → rc' p.1 p.2 = rc p.1 p.2)
    (hsat : XSatBy E R weak rc lv Γ) : XSatBy E R weak rc' lv Γ := by
  have key : ∀ (Δ pre : XSystem S α ι), (∀ it ∈ Δ, it ∈ Γ) →
      XRunsFrom E R weak rc lv Γ pre Δ → XRunsFrom E R weak rc' lv Γ pre Δ := by
    intro Δ
    induction Δ with
    | nil => intro _ _ _; exact trivial
    | cons it rest ih =>
      intro pre hmem hrun
      exact ⟨xItemOk_patch hwf hZs hagree (hmem it (List.mem_cons_self ..)) hrun.1,
        ih _ (fun jt hjt => hmem jt (List.mem_cons_of_mem _ hjt)) hrun.2⟩
  exact key Γ [] (fun _ hit => hit) hsat

end Patch

/-! ## The canonical solution of the tested system, read at the first system -/

section Canonical

variable {R₀ : List (Rule sig var)} {hsubR : SubtermProperty (RuleList.toRules R₀)}
  {Γ₀ Γ₂ : CSystem sig var Unit} {Λ P : XSystem sig var Unit}

/-- The chapter's hypothesis on the rules, read at the closure. -/
theorem hRfree_renClosureInj
    (hRfree : ∀ p ∈ R₀, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem (RuleList.toRules R₀) f) :
    ∀ p ∈ renClosureInj (RuleList.toRules R₀), ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs →
      ¬ FreeSem (RuleList.toRules R₀) f := by
  intro p hp f hf
  obtain ⟨q, hq, hfq⟩ := occurs_of_mem_renClosureInj hp hf
  exact hRfree q (RuleList.mem_toRules.mp hq) f hfq

/-- **The canonical solution of the tested system satisfies the leaf**, with its recipes legal
there. -/
theorem canonSol_leaf_spec (hwf : sysWFTest Γ₀ = true) (hconf : Confluent (RuleList.toRules R₀))
    (hRfree : ∀ p ∈ R₀, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem (RuleList.toRules R₀) f)
    (hder : XStdStar (renClosureInj (RuleList.toRules R₀)) (encodedTest (inclN Γ₀ Γ₂) Γ₀) Λ)
    (htest : resolvedTest R₀ R₀ hsubR Λ = true) (hPok : ∀ e ∈ P, PendOk Λ e)
    (hk : kindsTest (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) = true) :
    RcOk (canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
        (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).1 Λ ∧
      XSatBy (RuleList.toRules R₀) (renClosureInj (RuleList.toRules R₀)) false
        (canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
          (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).1
        (canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
          (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).2 Λ ∧
      XSatBy (RuleList.toRules R₀) (renClosureInj (RuleList.toRules R₀)) false
        (canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
          (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).1
        (canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
          (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).2 (xCore Λ) := by
  have hokΛ : XSysOk Λ := (inclOk Γ₀ Γ₂ hwf).stdStar hder
  have hwfΛ : XSysWF Λ := hokΛ.wf
  have hPeqn : ∀ e ∈ P, XItem.IsEqn e := fun e he => (hPok e he).isEqn
  have hresΛ : XResolved (RuleList.toRules R₀) (renClosureInj (RuleList.toRules R₀)) Λ :=
    xResolved_renClosureInj (resolved_of_test hconf htest)
  have hwfΛf := xSysWF_leafSys (Γ' := withTestCS (inclN Γ₀ Γ₂) Γ₂) hPeqn hwfΛ hPok
  have hvalsΛ : XValsOk Λ := xValsOk_of_derivation' (xValsOk_ofCSystemW _) hder.toTransStar
  have hvalsΛf : XValsOk (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) :=
    xValsOk_append_eqns (fun _ he => isEqn_of_mem_leafSys_eqns hPeqn he) (xValsOk_xCore hvalsΛ)
  obtain ⟨hrc₀, hsat₀⟩ := canonSol_spec (hRfree_renClosureInj hRfree) hwfΛf
    (xSigmaOk_of_vals hwfΛf hvalsΛf) (xResolved_leafSys hPeqn hresΛ) hk
    (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))
  have hsatc := xSatBy_of_append_eqns (fun _ he => isEqn_of_mem_leafSys_eqns hPeqn he) hsat₀
  refine ⟨fun p hp => hrc₀ p ?_, xSatBy_of_xCore hsatc, hsatc⟩
  rw [xPars_leafSys hPeqn]
  exact hp

/-- **And its symbols are the clause's** — `prop:resume`(2)'s third bullet at the leaf: a symbol of
the solution's values is one of the input's own values, one of the rules', or a public constant of
arity zero, those being §4.1.1's own. The chain is `occurs_canonFrom_lv` — a symbol comes from the
construction's constants or from a value of the system it is taken of — with the tested system's
values being the leaf's (`xValOccursOp_leafSys`) and the leaf's the input's or the rules'
(`xOpsFrom_of_derivation`). -/
theorem occurs_canonSol_leaf [Fresh sig var] {f : sig.Op}
    (hgood : LeafGood R₀ R₀ hsubR (encodedTest (inclN Γ₀ Γ₂) Γ₀) [] (Λ, P))
    (hk : kindsTest (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) = true)
    (hf : ∃ (τ : sig.Srt) (y : var τ) (i : Unit),
      Occurs f ((canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
        (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).2 τ y i)) :
    xValOccursOp f (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₀)) ∨
      (∃ rule ∈ RuleList.toRules R₀, Occurs f rule.lhs ∨ Occurs f rule.rhs) ∨
      (Kinds.Pub f ∧ sig.arity f = 0) := by
  have hPeqn : ∀ e ∈ P, XItem.IsEqn e := fun e he => ((hgood.2 e he).1).isEqn
  rw [canonSol] at hf
  rcases occurs_canonFrom_lv hf with ⟨υ, y, j, h'⟩ | h'
  · obtain rfl := eq_c_of_occurs_lv₀ _ h'
    exact Or.inr (Or.inr ⟨FreshConsts.pub _ υ y, FreshConsts.arity _ υ y⟩)
  · rcases xOpsFrom_of_derivation hgood.1.toGood.1.toTransStar
      (xValOccursOp_leafSys hPeqn h') with h'' | ⟨rule, hrule, hfr⟩
    · exact Or.inl (xValOccursOp_ofCSystemW h'')
    · obtain ⟨q, hq, hfq⟩ := occurs_of_mem_renClosureInj hrule hfr
      exact Or.inr (Or.inl ⟨q, RuleList.mem_toRules.mp hq, hfq⟩)

/-- **And it is small** — `prop:resume`(2)'s second bullet at the leaf the equivalence search
reaches. The system the verdict tests the solution at is the leaf stripped of its equations with
those put back (`leafSys`), and an equation records no value, so its records are the leaf's
(`xSolVals_leafSys_subset`); §4.1.1's construction gives each resolved variable its record with
constants at the variables it mentions and every other variable a constant of its own
(`ncard_xLvSt_canonFrom_le`), and the leaf's dag is bounded by the polynomial
(`ncard_xStSys_le_poly_of_leafGood`). -/
theorem ncard_xLvSt_canonSol_le [Fresh sig var] (hwf : sysWFTest Γ₀ = true)
    (hgood : LeafGood R₀ R₀ hsubR (encodedTest (inclN Γ₀ Γ₂) Γ₀) [] (Λ, P))
    (hk : kindsTest (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) = true)
    {V : Set (Sigma var)} (hV : V.Finite) :
    (xLvSt (canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
        (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).2 V default).ncard
      ≤ resumeBound (2 * cSize (withTestCS (inclN Γ₀ Γ₂) Γ₀))
          (xStRules (RuleList.toRules R₀)).ncard + V.ncard := by
  have hder := hgood.1.toGood.1
  have hPok : ∀ e ∈ P, PendOk Λ e := fun e he => (hgood.2 e he).1
  have hPeqn : ∀ e ∈ P, XItem.IsEqn e := fun e he => (hPok e he).isEqn
  have hwfΛ : XSysWF Λ := ((inclOk Γ₀ Γ₂ hwf).stdStar hder).wf
  have hwfΛf := xSysWF_leafSys (Γ' := withTestCS (inclN Γ₀ Γ₂) Γ₂) hPeqn hwfΛ hPok
  have hvalsΛ : XValsOk Λ := xValsOk_of_derivation' (xValsOk_ofCSystemW _) hder.toTransStar
  have hvalsΛf : XValsOk (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) :=
    xValsOk_append_eqns (fun _ he => isEqn_of_mem_leafSys_eqns hPeqn he) (xValsOk_xCore hvalsΛ)
  have hsol := ncard_xLvSt_canonFrom_le (xSigmaOk_of_vals hwfΛf hvalsΛf)
    (freshConstsOf (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
      (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))) (default : Unit) hV
  rw [canonSol]
  refine le_trans hsol (Nat.add_le_add_right (le_trans ?_
    (ncard_xStSys_le_poly_of_leafGood R₀ Γ₀ Γ₂ hwf hgood)) _)
  exact Set.ncard_le_ncard
    (fun q hq => xStSol_subset_xStSys Λ default
      (Set.biUnion_subset_biUnion_left (xSolVals_leafSys_subset hPeqn) hq))
    (xStSys_finite Λ default)

/-- **It is a weak solution of the first system**, read at that system's own names: Proposition
4.12 carries it back along the derivation (`XReach.sound`) and the encoding's reflection reads it at
chapter 3's second-order names (`xSatBy_ofCSystem_of_W`). This is `prop:resume`(2)'s first bullet,
`θ,λ₁ ⊨♯ Σ₁`, at the leaf the equivalence search reaches. -/
theorem xSatBy_csRead_canonSol (hwf : sysWFTest Γ₀ = true)
    (hconf : Confluent (RuleList.toRules R₀))
    (hRfree : ∀ p ∈ R₀, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem (RuleList.toRules R₀) f)
    (hder : XStdStar (renClosureInj (RuleList.toRules R₀)) (encodedTest (inclN Γ₀ Γ₂) Γ₀) Λ)
    (htest : resolvedTest R₀ R₀ hsubR Λ = true) (hPok : ∀ e ∈ P, PendOk Λ e)
    (hk : kindsTest (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) = true) :
    XSatBy (RuleList.toRules R₀) (renClosureInj (RuleList.toRules R₀)) true
      (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₀)
        (canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
          (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).1)
      (canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
        (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).2
      (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₀)) := by
  obtain ⟨hrcΛ, hsatΛ, -⟩ := canonSol_leaf_spec hwf hconf hRfree hder htest hPok hk
  generalize (canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
    (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).1 = σ₀ at hrcΛ hsatΛ ⊢
  generalize (canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
    (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).2 = lv₀ at hsatΛ ⊢
  have hwfS : SysWF (withTestCS (inclN Γ₀ Γ₂) Γ₀) := inclWF Γ₀ Γ₂ hwf
  have hRE' : ∀ p ∈ renClosureInj (RuleList.toRules R₀),
      Conv (RuleList.toRules R₀) p.lhs p.rhs :=
    conv_of_mem_renClosureInj fun p hp => Relation.EqvGen.rel _ _ (Step.of_mem hp)
  have hreach := xReach_of_derivation' hRE' (xReach_ofCSystemW hwfS) hder.toTransStar
  have hsatx := hreach.sound _ _ hrcΛ hsatΛ.weaken
  have hrcx : RcOk _ (encodedTest (inclN Γ₀ Γ₂) Γ₀) :=
    RcOk.mono (by rw [xPars_eq_of_derivation' hder.toTransStar]) hrcΛ
  exact xSatBy_ofCSystem_of_W (W := testW (inclN Γ₀ Γ₂) Γ₀)
    (rc := csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₀) σ₀)
    (fun τ x hx => (csRead_of_not_mem (hwfS.csDed_not_csPars _ hx)).symm)
    (fun p hp => csRead_of_mem hp)
    (fun p hp => hrcx p (by rw [encodedTest, xPars_ofCSystemW]; exact hp)) hsatx

/-- **And read at the first system's constraints, it solves the first system** — the weak solution
above, read in chapter 3's sense (`sol_of_xSatBy`). -/
theorem sol_csRead_canonSol (hwf : sysWFTest Γ₀ = true) (hconf : Confluent (RuleList.toRules R₀))
    (hRfree : ∀ p ∈ R₀, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem (RuleList.toRules R₀) f)
    (hder : XStdStar (renClosureInj (RuleList.toRules R₀)) (encodedTest (inclN Γ₀ Γ₂) Γ₀) Λ)
    (htest : resolvedTest R₀ R₀ hsubR Λ = true) (hPok : ∀ e ∈ P, PendOk Λ e)
    (hk : kindsTest (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) = true) :
    Sol (RuleList.toRules R₀) (withTestCS (inclN Γ₀ Γ₂) Γ₀)
      (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₀)
        (canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
          (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).1) ∧
    ∀ p ∈ csDed (withTestCS (inclN Γ₀ Γ₂) Γ₀),
      Val.Eqv (RuleList.toRules R₀)
        ((canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
          (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).2 p.1 p.2)
        (fo (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₀)
          (canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
            (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).1)
          (withTestCS (inclN Γ₀ Γ₂) Γ₀) p.1 p.2) := by
  have hsatS := xSatBy_csRead_canonSol hwf hconf hRfree hder htest hPok hk
  generalize (canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
    (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).1 = σ₀ at hsatS ⊢
  have hwfS : SysWF (withTestCS (inclN Γ₀ Γ₂) Γ₀) := inclWF Γ₀ Γ₂ hwf
  have hrcS : RcOk (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₀) σ₀)
      (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₀)) :=
    fun p hp => csRead_of_mem (rc := σ₀) (by rwa [xPars_ofCSystem] at hp)
  exact sol_and_eqv_of_xSatBy hwfS hrcS hsatS _ [] (List.append_nil _).symm

end Canonical

/-! ## The two refutations -/

section Refutation

/-- The test publishes no parameter. -/
theorem csPars_sTest {S : Signature} {α : S.Srt → Type} {ι : Type} {τ : S.Srt} (x y : α τ) :
    csPars (sTest x y : CSystem S α ι) = ∅ := by
  ext p
  simp [sTest, csPars, Item.par]

variable {R₀ : List (Rule sig var)} {hsubR : SubtermProperty (RuleList.toRules R₀)}
  {Γ₀ Γ₂ : CSystem sig var Unit} {Λ P : XSystem sig var Unit}

/-- **The solution test failing refutes the inclusion**: the canonical solution, read at the first
system, solves it and not the second. -/
theorem exists_sol_not_sol_of_solTest_false (hwf : sysWFTest Γ₀ = true)
    (hwf₂ : sysWFTest Γ₂ = true) (hconf : Confluent (RuleList.toRules R₀))
    (hRfree : ∀ p ∈ R₀, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem (RuleList.toRules R₀) f)
    (hshape : shapeTest Γ₀ Γ₂ = true)
    (hder : XStdStar (renClosureInj (RuleList.toRules R₀)) (encodedTest (inclN Γ₀ Γ₂) Γ₀) Λ)
    (htest : resolvedTest R₀ R₀ hsubR Λ = true) (hPok : ∀ e ∈ P, PendOk Λ e)
    (hk : kindsTest (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) = true)
    (hfalse : solTest R₀ hsubR
      (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂)
        (canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
          (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).1)
      (withTestCS (inclN Γ₀ Γ₂) Γ₂) = false) :
    ∃ θ : Subst sig var var, Sol (RuleList.toRules R₀) (withTestCS (inclN Γ₀ Γ₂) Γ₀) θ ∧
      ¬ Sol (RuleList.toRules R₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂) θ := by
  have hwfS : SysWF (withTestCS (inclN Γ₀ Γ₂) Γ₀) := inclWF Γ₀ Γ₂ hwf
  have hwfΓ' : SysWF (withTestCS (inclN Γ₀ Γ₂) Γ₂) :=
    sysWF_withTestCS (sysWF_of_test hwf₂) (le_max_right _ _)
  have hshape' : csShape (withTestCS (inclN Γ₀ Γ₂) Γ₀) = csShape (withTestCS (inclN Γ₀ Γ₂) Γ₂) := by
    rw [withTestCS, withTestCS, csShape_append, csShape_append, csShape_eq_of_shapeTest hshape]
  have hded' := csDed_eq_of_csShape hshape'
  refine ⟨_, (sol_csRead_canonSol hwf hconf hRfree hder htest hPok hk).1, fun hs => ?_⟩
  refine not_sol_of_solTest_false hconf hfalse ((Sol_congr fun τ z hz => ?_).mp hs)
  rw [csRead_of_not_mem (hwfS.csDed_not_csPars _ (by rwa [hded'])),
    csRead_of_not_mem (hwfΓ'.csDed_not_csPars _ hz)]


/-- **Condition (b) of `prop:resume`(2) at the leaf**: when one of the leaf's own equations fails
the test, its two sides — closed off at their binders and read under the canonical solution — are
legal recipes of the first system that compute the same value in its frame and different values in
the second's. The first half is the `Φ₀`-correctness of `Ψ` (`XReach.phiOk`) carried to the frame of
the canonical read (`eqv_xEval_dsubst`); the second is what the oracle answered. -/
theorem exists_sep_of_holdsOwn_false (hwf : sysWFTest Γ₀ = true)
    (hwf₂ : sysWFTest Γ₂ = true) (hconf : Confluent (RuleList.toRules R₀))
    (hRfree : ∀ p ∈ R₀, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem (RuleList.toRules R₀) f)
    (hshape : shapeTest Γ₀ Γ₂ = true)
    (hder : XStdStar (renClosureInj (RuleList.toRules R₀)) (encodedTest (inclN Γ₀ Γ₂) Γ₀) Λ)
    (htest : resolvedTest R₀ R₀ hsubR Λ = true) (hPok : ∀ e ∈ P, PendOk Λ e)
    (hk : kindsTest (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) = true)
    (hfalse : holdsTest R₀ hsubR (withTestCS (inclN Γ₀ Γ₂) Γ₂) (testW (inclN Γ₀ Γ₂) Γ₀)
      (canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
        (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).1
      (leafOwn Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) = false) :
    ∃ A B : Term sig var (),
      Recipe (withTestCS (inclN Γ₀ Γ₂) Γ₀) A ∧ Recipe (withTestCS (inclN Γ₀ Γ₂) Γ₀) B ∧
      Val.Eqv (RuleList.toRules R₀)
        (dsubst (fo (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₀)
          (canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
          (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).1)
          (withTestCS (inclN Γ₀ Γ₂) Γ₀)) A)
        (dsubst (fo (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₀)
          (canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
          (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).1)
          (withTestCS (inclN Γ₀ Γ₂) Γ₀)) B) ∧
      ¬ Val.Eqv (RuleList.toRules R₀)
        (dsubst (fo (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂)
          (canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
          (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).1)
          (withTestCS (inclN Γ₀ Γ₂) Γ₂)) A)
        (dsubst (fo (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂)
          (canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
          (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).1)
          (withTestCS (inclN Γ₀ Γ₂) Γ₂)) B) := by
  -- the frames and the shape
  have hn₀ : maxVar Γ₀ ≤ inclN Γ₀ Γ₂ := le_max_left _ _
  have hn₂ : maxVar Γ₂ ≤ inclN Γ₀ Γ₂ := le_max_right _ _
  have hwfS : SysWF (withTestCS (inclN Γ₀ Γ₂) Γ₀) := inclWF Γ₀ Γ₂ hwf
  have hwfΓ' : SysWF (withTestCS (inclN Γ₀ Γ₂) Γ₂) :=
    sysWF_withTestCS (sysWF_of_test hwf₂) hn₂
  have hshape' : csShape (withTestCS (inclN Γ₀ Γ₂) Γ₀) = csShape (withTestCS (inclN Γ₀ Γ₂) Γ₂) := by
    rw [withTestCS, withTestCS, csShape_append, csShape_append, csShape_eq_of_shapeTest hshape]
  have hpars' := csPars_eq_of_csShape hshape'
  have hded' := csDed_eq_of_csShape hshape'
  have hpars₀ : csPars (withTestCS (inclN Γ₀ Γ₂) Γ₀) = csPars Γ₀ := by
    rw [withTestCS, csPars_append, csPars_sTest, Set.union_empty]
  have hpars₂ : csPars (withTestCS (inclN Γ₀ Γ₂) Γ₂) = csPars Γ₂ := by
    rw [withTestCS, csPars_append, csPars_sTest, Set.union_empty]
  have hpars₀₂ : csPars Γ₀ = csPars Γ₂ := by rw [← hpars₀, ← hpars₂, hpars']
  -- the leaf
  have hokΛ : XSysOk Λ := (inclOk Γ₀ Γ₂ hwf).stdStar hder
  have hwfΛ : XSysWF Λ := hokΛ.wf
  have hPeqn : ∀ e ∈ P, XItem.IsEqn e := fun e he => (hPok e he).isEqn
  have hparsΛ : xPars Λ = csPars (withTestCS (inclN Γ₀ Γ₂) Γ₀) := by
    rw [xPars_eq_of_derivation' hder.toTransStar, encodedTest, xPars_ofCSystemW]
  have hRE' : ∀ p ∈ renClosureInj (RuleList.toRules R₀),
      Conv (RuleList.toRules R₀) p.lhs p.rhs :=
    conv_of_mem_renClosureInj fun p hp => Relation.EqvGen.rel _ _ (Step.of_mem hp)
  have hreach := xReach_of_derivation' hRE' (xReach_ofCSystemW hwfS) hder.toTransStar
  -- the canonical solution and what it does at the leaf
  obtain ⟨hrcΛ, hsatΛ, hsatc⟩ := canonSol_leaf_spec hwf hconf hRfree hder htest hPok hk
  obtain ⟨hsolS, heqvS⟩ := sol_csRead_canonSol hwf hconf hRfree hder htest hPok hk
  have hconst : ∀ (υ : sig.Srt) (y : var υ), (⟨υ, y⟩ : Sigma var) ∉ xVars Λ →
      PubTerm ((canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
        (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).1 υ y) ∧
      ((canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
        (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).1 υ y).varFinset = ∅ := by
    intro υ y hy
    have hsol : (⟨υ, y⟩ : Sigma var) ∉ xSolvedSo (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) := by
      rw [leafSys, mem_xSolvedSo_append, xSolvedSo_eqns (fun _ he => isEqn_of_mem_leafSys_eqns
        hPeqn he), xSolvedSo_xCore]
      rintro (h | h)
      · exact hy (xSoDom_subset_xVars Λ (Or.inr h))
      · exact h
    have hpar : (⟨υ, y⟩ : Sigma var) ∉ xPars (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) := by
      rw [xPars_leafSys hPeqn]
      exact fun h => hy (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xPars_subset_xBound _ h)))
    rw [canonSol, canonFrom_rc_of_not_mem hsol, FreshConsts.rc₀_of_not_mem _ hpar]
    exact ⟨pubTerm_constTerm _ (FreshConsts.pub _ _ _) _, varFinset_constTerm _ _⟩
  generalize hσ : (canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
    (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).1 = σ₀
    at hrcΛ hsatΛ hsatc hsolS heqvS hfalse hconst
  generalize (canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
    (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).2 = lv₀ at hsatΛ hsatc heqvS
  -- the failing equation, a variant of one of the leaf's own
  obtain ⟨Zs', M', N', hmem', hne⟩ := exists_fail_of_holdsTest_false hconf hfalse
  obtain ⟨M₁, N₁, hmem₁, rfl, rfl⟩ := exists_eqn_of_mem_xSubstSo hmem'
  obtain ⟨e₀, he₀, hα⟩ := forall₂_mem_right
    (forall₂_alphaListFrom _ (fun _ he => isEqn_of_mem_xEqns he)
      (belowBase_own (P := P) (Γ' := withTestCS (inclN Γ₀ Γ₂) Γ₂))) _ hmem₁
  obtain ⟨hmem₀, heqn₀⟩ := mem_xEqns.mp he₀
  obtain ⟨Zs, τ, M, N, rfl⟩ := heqn₀.exists
  obtain ⟨Zs₁, τ₁, M₂, N₂, ζ, ζ', heq, -, hfix, hren⟩ := hα
  cases heq
  change XItem.eqn Zs' M₁ N₁ =
    XItem.eqn (Zs.map fun p : Sigma var => (⟨p.1, ζ p.1 p.2⟩ : Sigma var))
      (M.subst ζ.toSubst) (N.subst ζ.toSubst) at hren
  cases hren
  have hbind' : ∀ z ∈ Zs.map (fun p : Sigma var => (⟨p.1, ζ p.1 p.2⟩ : Sigma var)),
      z ∉ xVars Λ := fun z hz hc => by
    have hge := alphaListFrom_binders_ge _ (fun _ he => isEqn_of_mem_xEqns he) _ hmem₁ _ rfl z hz
    exact absurd (lt_leafBase_of_mem_leaf (P := P) (Γ' := withTestCS (inclN Γ₀ Γ₂) Γ₂) hc)
      (Nat.not_lt.mpr hge)
  -- the records are absorbed: the tested instances are the renamed equation under σ₀
  have habs : ∀ T : Term sig var (), (T.subst (recSubst (xCore Λ))).subst σ₀ = T.subst σ₀ :=
    fun T => by
      rw [Term.subst_subst]
      exact Term.subst_congr fun p _ => recSubst_absorb hsatc p.1 p.2
  rw [habs, habs] at hne
  -- the equation at its position in the leaf, and its recipes
  obtain ⟨Λ₁, Λ₂, hdec⟩ := List.append_of_mem hmem₀
  have hok := hwfΛ.recipesOk_of_eq hdec
  have hZs : Zs ∈ xBinders Λ := ⟨_, M, N, hmem₀⟩
  -- the two sides under σ₀ are legal recipes of the first system
  have hrecipe : ∀ T : Term sig var (),
      RecipeIn (xPars Λ₁ ∪ xDed Λ₁ ∪ {p | p ∈ Zs}) T →
        (∀ q ∈ T.varFinset, q ∉ Zs → ζ q.1 q.2 = q.2) →
        Recipe (withTestCS (inclN Γ₀ Γ₂) Γ₀) ((T.subst ζ.toSubst).subst σ₀) := by
    intro T hT hTfix
    have hvar : ∀ q ∈ T.varFinset,
        PubTerm (σ₀ q.1 (ζ q.1 q.2)) ∧
          ∀ r ∈ (σ₀ q.1 (ζ q.1 q.2)).varFinset, r ∈ csPars (withTestCS (inclN Γ₀ Γ₂) Γ₀) := by
      intro q hq
      by_cases hqZ : q ∈ Zs
      · obtain ⟨hpub, hvars⟩ := hconst q.1 (ζ q.1 q.2)
          (hbind' _ (List.mem_map.mpr ⟨q, hqZ, rfl⟩))
        refine ⟨hpub, fun r hr => ?_⟩
        rw [hvars] at hr
        exact absurd hr (Finset.notMem_empty _)
      · rw [hTfix q hq hqZ]
        rcases hT.2 (Finset.mem_coe.mpr hq) with (h | h) | h
        · have hq' : q ∈ xPars Λ := by rw [hdec, xPars_append]; exact Or.inl h
          rw [hrcΛ q hq']
          refine ⟨Specification.pubTerm_var _, fun r hr => ?_⟩
          rw [Term.varFinset_var, Finset.mem_singleton] at hr
          rw [hr, ← hparsΛ]
          exact hq'
        · obtain ⟨it, hit, hdv⟩ := List.mem_map.mp h
          have hitΛ : it ∈ Λ := by rw [hdec]; exact List.mem_append_left _ hit
          obtain ⟨Δ₁, Δ₂, hdec'⟩ := List.append_of_mem hitΛ
          have hrec := xRecipe_of_soVar hwfΛ hrcΛ hsatΛ hdec' (XItem.soVar_of_dedVar hdv)
          refine ⟨hrec.1, fun r hr => ?_⟩
          have := hrec.2 (Finset.mem_coe.mpr hr)
          rw [← hparsΛ, hdec', xPars_append]
          exact Or.inl this
        · exact absurd h hqZ
    refine ⟨pubTerm_subst_of_varFinset (pubTerm_ren ζ hT.1) fun p hp => ?_, fun r hr => ?_⟩
    · rw [Term.varFinset_subst, Finset.mem_biUnion] at hp
      obtain ⟨q, hq, hp⟩ := hp
      rw [Ren.toSubst_apply, Term.varFinset_var, Finset.mem_singleton] at hp
      subst hp
      exact (hvar q hq).1
    · rw [Finset.mem_coe, Term.varFinset_subst, Finset.mem_biUnion] at hr
      obtain ⟨p, hp, hr⟩ := hr
      rw [Term.varFinset_subst, Finset.mem_biUnion] at hp
      obtain ⟨q, hq, hp⟩ := hp
      rw [Ren.toSubst_apply, Term.varFinset_var, Finset.mem_singleton] at hp
      subst hp
      exact (hvar q hq).2 r hr
  have hrecA := hrecipe M hok.1 fun q hq hqZ => hfix q ⟨Or.inl (Finset.mem_coe.mpr hq), hqZ⟩
  have hrecB := hrecipe N hok.2 fun q hq hqZ => hfix q ⟨Or.inr (Finset.mem_coe.mpr hq), hqZ⟩
  -- the equation holds in the first system's frame, under σ₀ patched to the renamed binders
  let rc₁ : Subst sig var var := fun υ y =>
    if (⟨υ, y⟩ : Sigma var) ∈ Zs then σ₀ υ (ζ υ y) else σ₀ υ y
  have hagree : ∀ p : Sigma var, p ∉ Zs → rc₁ p.1 p.2 = σ₀ p.1 p.2 := fun p hp => by
    simp only [rc₁, hp, ↓reduceIte]
  have hsat₁ : XSatBy (RuleList.toRules R₀) (renClosureInj (RuleList.toRules R₀)) false rc₁ lv₀ Λ :=
    xSatBy_patch hwfΛ hZs hagree hsatΛ
  have hrc₁ : RcOk rc₁ Λ := fun p hp => by
    rw [hagree p (not_mem_xPars_of_binder hwfΛ hZs · hp)]
    exact hrcΛ p hp
  have hsubst₁ : ∀ T : Term sig var (), (∀ q ∈ T.varFinset, q ∉ Zs → ζ q.1 q.2 = q.2) →
      T.subst rc₁ = (T.subst ζ.toSubst).subst σ₀ := fun T hTfix => by
    rw [Term.subst_subst]
    refine Term.subst_congr fun p hp => ?_
    rw [Ren.toSubst_apply, Term.subst_var]
    by_cases hpZ : p ∈ Zs
    · simp only [rc₁, hpZ, ↓reduceIte]
    · rw [hagree p hpZ, hTfix p hp hpZ]
  have hval := (hreach.phiOk rc₁ lv₀ hrc₁ hsat₁.weaken).2 Zs () (M.subst rc₁) (N.subst rc₁)
    (List.mem_map.mpr ⟨XItem.eqn Zs M N, hmem₀, rfl⟩)
  rw [hsubst₁ M fun q hq hqZ => hfix q ⟨Or.inl (Finset.mem_coe.mpr hq), hqZ⟩,
    hsubst₁ N fun q hq hqZ => hfix q ⟨Or.inr (Finset.mem_coe.mpr hq), hqZ⟩] at hval
  have hbridge : ∀ T : Term sig var (), Recipe (withTestCS (inclN Γ₀ Γ₂) Γ₀) T →
      Val.Eqv (RuleList.toRules R₀) (xEval (encodedTest (inclN Γ₀ Γ₂) Γ₀) lv₀ T)
        (dsubst (fo (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₀) σ₀)
          (withTestCS (inclN Γ₀ Γ₂) Γ₀)) T) := fun T hT => by
    have h := eqv_xEval_dsubst hwfS (List.append_nil _).symm heqvS hT
    rw [xEval, encodedTest, xFrame_ofCSystemW]
    rw [xEval] at h
    exact h
  have hvalS := ((hbridge _ hrecA).symm.trans hval).trans (hbridge _ hrecB)
  exact ⟨_, _, hrecA, hrecB, hvalS, hne⟩

/-- **One of the leaf's own equations failing refutes the inclusion**: the test pair is re-pointed
to the two sides of the equation under the canonical solution, which compute the same value in the
first system's frame (`XReach.phiOk`) and different values in the second's. -/
theorem exists_sol_not_sol_of_holdsOwn_false (hwf : sysWFTest Γ₀ = true)
    (hwf₂ : sysWFTest Γ₂ = true) (hconf : Confluent (RuleList.toRules R₀))
    (hRfree : ∀ p ∈ R₀, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem (RuleList.toRules R₀) f)
    (hshape : shapeTest Γ₀ Γ₂ = true)
    (hder : XStdStar (renClosureInj (RuleList.toRules R₀)) (encodedTest (inclN Γ₀ Γ₂) Γ₀) Λ)
    (htest : resolvedTest R₀ R₀ hsubR Λ = true) (hPok : ∀ e ∈ P, PendOk Λ e)
    (hk : kindsTest (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) = true)
    (hfalse : holdsTest R₀ hsubR (withTestCS (inclN Γ₀ Γ₂) Γ₂) (testW (inclN Γ₀ Γ₂) Γ₀)
      (canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
        (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).1
      (leafOwn Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) = false) :
    ∃ θ : Subst sig var var, Sol (RuleList.toRules R₀) (withTestCS (inclN Γ₀ Γ₂) Γ₀) θ ∧
      ¬ Sol (RuleList.toRules R₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂) θ := by
  obtain ⟨A, B, hrecA, hrecB, hvalS, hne⟩ :=
    exists_sep_of_holdsOwn_false hwf hwf₂ hconf hRfree hshape hder htest hPok hk hfalse
  have hn₀ : maxVar Γ₀ ≤ inclN Γ₀ Γ₂ := le_max_left _ _
  have hn₂ : maxVar Γ₂ ≤ inclN Γ₀ Γ₂ := le_max_right _ _
  have hwfS : SysWF (withTestCS (inclN Γ₀ Γ₂) Γ₀) := inclWF Γ₀ Γ₂ hwf
  have hwfΓ' : SysWF (withTestCS (inclN Γ₀ Γ₂) Γ₂) :=
    sysWF_withTestCS (sysWF_of_test hwf₂) hn₂
  have hshape' : csShape (withTestCS (inclN Γ₀ Γ₂) Γ₀) = csShape (withTestCS (inclN Γ₀ Γ₂) Γ₂) := by
    rw [withTestCS, withTestCS, csShape_append, csShape_append, csShape_eq_of_shapeTest hshape]
  have hpars' := csPars_eq_of_csShape hshape'
  have hded' := csDed_eq_of_csShape hshape'
  have hpars₀ : csPars (withTestCS (inclN Γ₀ Γ₂) Γ₀) = csPars Γ₀ := by
    rw [withTestCS, csPars_append, csPars_sTest, Set.union_empty]
  have hpars₂ : csPars (withTestCS (inclN Γ₀ Γ₂) Γ₂) = csPars Γ₂ := by
    rw [withTestCS, csPars_append, csPars_sTest, Set.union_empty]
  have hpars₀₂ : csPars Γ₀ = csPars Γ₂ := by rw [← hpars₀, ← hpars₂, hpars']
  obtain ⟨hsolS, heqvS⟩ := sol_csRead_canonSol hwf hconf hRfree hder htest hPok hk
  generalize hσ : (canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
    (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).1 = σ₀
    at hsolS heqvS hrecA hrecB hvalS hne
  -- the witness: the test pair re-pointed to the two sides
  have hxy : (⟨(), (testFo (inclN Γ₀ Γ₂)).1⟩ : Sigma var) ≠ ⟨(), (testFo (inclN Γ₀ Γ₂)).2⟩ := by
    simp only [ne_eq, Sigma.mk.injEq, heq_eq_eq, true_and]
    exact testFo_ne _
  have hx₀ : (⟨(), (testFo (inclN Γ₀ Γ₂)).1⟩ : Sigma var) ∉ csBound Γ₀ := fun hc =>
    absurd (lt_maxVar (csBound_subset_xVars hc)) (by simpa using not_lt_testFo_fst hn₀)
  have hy₀ : (⟨(), (testFo (inclN Γ₀ Γ₂)).2⟩ : Sigma var) ∉ csBound Γ₀ := fun hc =>
    absurd (lt_maxVar (csBound_subset_xVars hc)) (by simpa using not_lt_testFo_snd hn₀)
  have hx₂ : (⟨(), (testFo (inclN Γ₀ Γ₂)).1⟩ : Sigma var) ∉ csBound Γ₂ := fun hc =>
    absurd (lt_maxVar (csBound_subset_xVars hc)) (by simpa using not_lt_testFo_fst hn₂)
  have hy₂ : (⟨(), (testFo (inclN Γ₀ Γ₂)).2⟩ : Sigma var) ∉ csBound Γ₂ := fun hc =>
    absurd (lt_maxVar (csBound_subset_xVars hc)) (by simpa using not_lt_testFo_snd hn₂)
  let θ' : Subst sig var var :=
    updRecipe (updRecipe (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₀) σ₀)
      (testFo (inclN Γ₀ Γ₂)).1 (A))
      (testFo (inclN Γ₀ Γ₂)).2 (B)
  have hθ'x : θ' () (testFo (inclN Γ₀ Γ₂)).1 = A := by
    simp only [θ']
    rw [updRecipe_of_ne _ _ _ _ hxy, updRecipe_self]
  have hθ'y : θ' () (testFo (inclN Γ₀ Γ₂)).2 = B := by
    simp only [θ']
    rw [updRecipe_self]
  have hagree' : ∀ (Γ : CSystem sig var Unit),
      (⟨(), (testFo (inclN Γ₀ Γ₂)).1⟩ : Sigma var) ∉ csBound Γ →
      (⟨(), (testFo (inclN Γ₀ Γ₂)).2⟩ : Sigma var) ∉ csBound Γ →
      ∀ (υ : sig.Srt) (z : var υ), (⟨υ, z⟩ : Sigma var) ∈ csDed Γ →
        csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₀) σ₀ υ z = θ' υ z := by
    intro Γ hxΓ hyΓ υ z hz
    have hzy : (⟨υ, z⟩ : Sigma var) ≠ ⟨(), (testFo (inclN Γ₀ Γ₂)).2⟩ := fun he =>
      not_mem_csDed_of_not_mem_csBound hyΓ (he ▸ hz)
    have hzx : (⟨υ, z⟩ : Sigma var) ≠ ⟨(), (testFo (inclN Γ₀ Γ₂)).1⟩ := fun he =>
      not_mem_csDed_of_not_mem_csBound hxΓ (he ▸ hz)
    simp only [θ']
    rw [updRecipe_of_ne _ _ _ _ hzy, updRecipe_of_ne _ _ _ _ hzx]
  have hvarsA : ∀ p ∈ (A).varFinset, p ∈ csPars Γ₀ := fun p hp => by
    rw [← hpars₀]
    exact hrecA.2 (Finset.mem_coe.mpr hp)
  have hvarsB : ∀ p ∈ (B).varFinset, p ∈ csPars Γ₀ := fun p hp => by
    rw [← hpars₀]
    exact hrecB.2 (Finset.mem_coe.mpr hp)
  refine ⟨θ', ?_, ?_⟩
  · refine (Sol_append_sTest hxy hx₀).mpr
      ⟨(Sol_congr (hagree' Γ₀ hx₀ hy₀)).mp (Sol_of_append hsolS), ?_, ?_, ?_⟩
    · rw [hθ'x]
      exact ⟨hrecA.1, fun p hp => hvarsA p (Finset.mem_coe.mp hp)⟩
    · rw [hθ'y]
      exact ⟨hrecB.1, fun p hp => hvarsB p (Finset.mem_coe.mp hp)⟩
    · rw [hθ'x, hθ'y, ← fo_congr (hagree' Γ₀ hx₀ hy₀)]
      intro i
      rw [← dsubst_fo_prefix_vars hwfS (fun p hp => Or.inl (hvarsA p hp)) i,
        ← dsubst_fo_prefix_vars hwfS (fun p hp => Or.inl (hvarsB p hp)) i]
      exact hvalS i
  · intro hs
    have h4 := ((Sol_append_sTest hxy hx₂).mp hs).2.2.2
    rw [hθ'x, hθ'y] at h4
    refine hne fun i => ?_
    have hfo : fo (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂) σ₀) Γ₂ =
        fo θ' Γ₂ := fo_congr fun υ z hz => by
      have hzΓ' : (⟨υ, z⟩ : Sigma var) ∈ csDed (withTestCS (inclN Γ₀ Γ₂) Γ₂) := by
        rw [withTestCS, csDed_append]
        exact Or.inl hz
      rw [csRead_of_not_mem (hwfΓ'.csDed_not_csPars _ hzΓ'), ← hagree' Γ₂ hx₂ hy₂ υ z hz,
        csRead_of_not_mem (hwfS.csDed_not_csPars _ (by rwa [hded']))]
    have hA'' : ∀ j : Unit, dsubst (fo (csRead (testW (inclN Γ₀ Γ₂) Γ₀)
        (withTestCS (inclN Γ₀ Γ₂) Γ₂) σ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂))
          (A) j =
        dsubst (fo (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂) σ₀) Γ₂)
          (A) j :=
      dsubst_fo_prefix_vars hwfΓ' fun p hp => Or.inl (by rw [← hpars₀₂]; exact hvarsA p hp)
    have hB'' : ∀ j : Unit, dsubst (fo (csRead (testW (inclN Γ₀ Γ₂) Γ₀)
        (withTestCS (inclN Γ₀ Γ₂) Γ₂) σ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂))
          (B) j =
        dsubst (fo (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂) σ₀) Γ₂)
          (B) j :=
      dsubst_fo_prefix_vars hwfΓ' fun p hp => Or.inl (by rw [← hpars₀₂]; exact hvarsB p hp)
    rw [hA'' i, hB'' i, hfo]
    exact h4 i


/-- **At the tool's supply, a minted name lies above every variable of the encoded system**: the
supply mints above the reserved block, which starts above the system's bound. -/
theorem minted_not_mem_encoded (R₀ : List (Rule sig var)) (Γ₀ : CSystem sig var Unit) :
    letI : Fresh sig var := freshNatAbove (reserved R₀ Γ₀)
    ∀ p : Sigma var, Minted p → p ∉ xVars (ofCSystemW (Wof Γ₀) Γ₀) := by
  intro p hp hmem
  obtain ⟨V, hV⟩ := hp
  have h₁ : (p.2 : ℕ) < sysBound Γ₀ := lt_sysBound hmem
  have h₂ : sysBound Γ₀ ≤ offset R₀ Γ₀ := le_max_left _ _
  have hoff : offset R₀ Γ₀ ∈ reserved R₀ Γ₀ := by
    rw [reserved, Finset.mem_Ico]
    omega
  have hle : offset R₀ Γ₀ ≤ (reserved R₀ Γ₀ ∪ V.image fun q : Sigma var => q.2).sup id :=
    Finset.le_sup (f := id) (Finset.mem_union_left _ hoff)
  have hV' : ((reserved R₀ Γ₀ ∪ V.image fun q : Sigma var => q.2).sup id + 1 : ℕ) = (p.2 : ℕ) :=
    hV
  have h3 : offset R₀ Γ₀ + 1 ≤ (p.2 : ℕ) := by
    rw [← hV']
    exact Nat.succ_le_succ hle
  exact absurd (Nat.le_of_succ_le h3) (Nat.not_le.mpr (lt_of_lt_of_le h₁ h₂))

/-- **Condition (b) at a *pending* equation**: the same two recipes, for one of the equations the
pruning dropped. Its correctness at the first system comes from the twin the leaf's solution reaches
(`PendTwin`), which is what `Procedure/Twin.lean` is for; everything else is as at the leaf's own
equations. -/
theorem exists_sep_of_holdsPend_false [Fresh sig var] (hwf : sysWFTest Γ₀ = true)
    (hwf₂ : sysWFTest Γ₂ = true) (hconf : Confluent (RuleList.toRules R₀))
    (hRfree : ∀ p ∈ R₀, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem (RuleList.toRules R₀) f)
    (hshape : shapeTest Γ₀ Γ₂ = true)
    (hmint : ∀ p : Sigma var, Minted p → p ∉ xVars (encodedTest (inclN Γ₀ Γ₂) Γ₀))
    (hder : XStdStar (renClosureInj (RuleList.toRules R₀)) (encodedTest (inclN Γ₀ Γ₂) Γ₀) Λ)
    (htest : resolvedTest R₀ R₀ hsubR Λ = true) (hPok : ∀ e ∈ P, PendOk Λ e)
    (hPtw : ∀ e ∈ P, PendTwin R₀ (encodedTest (inclN Γ₀ Γ₂) Γ₀) Λ e)
    (hk : kindsTest (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) = true)
    (hfalse : holdsTest R₀ hsubR (withTestCS (inclN Γ₀ Γ₂) Γ₂) (testW (inclN Γ₀ Γ₂) Γ₀)
      (canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
        (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).1
      (leafPend Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) = false) :
    ∃ A B : Term sig var (),
      Recipe (withTestCS (inclN Γ₀ Γ₂) Γ₀) A ∧ Recipe (withTestCS (inclN Γ₀ Γ₂) Γ₀) B ∧
      Val.Eqv (RuleList.toRules R₀)
        (dsubst (fo (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₀)
          (canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
          (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).1)
          (withTestCS (inclN Γ₀ Γ₂) Γ₀)) A)
        (dsubst (fo (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₀)
          (canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
          (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).1)
          (withTestCS (inclN Γ₀ Γ₂) Γ₀)) B) ∧
      ¬ Val.Eqv (RuleList.toRules R₀)
        (dsubst (fo (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂)
          (canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
          (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).1)
          (withTestCS (inclN Γ₀ Γ₂) Γ₂)) A)
        (dsubst (fo (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂)
          (canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
          (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).1)
          (withTestCS (inclN Γ₀ Γ₂) Γ₂)) B) := by
  -- the frames and the shape
  have hn₀ : maxVar Γ₀ ≤ inclN Γ₀ Γ₂ := le_max_left _ _
  have hn₂ : maxVar Γ₂ ≤ inclN Γ₀ Γ₂ := le_max_right _ _
  have hwfS : SysWF (withTestCS (inclN Γ₀ Γ₂) Γ₀) := inclWF Γ₀ Γ₂ hwf
  have hwfΓ' : SysWF (withTestCS (inclN Γ₀ Γ₂) Γ₂) :=
    sysWF_withTestCS (sysWF_of_test hwf₂) hn₂
  have hshape' : csShape (withTestCS (inclN Γ₀ Γ₂) Γ₀) = csShape (withTestCS (inclN Γ₀ Γ₂) Γ₂) := by
    rw [withTestCS, withTestCS, csShape_append, csShape_append, csShape_eq_of_shapeTest hshape]
  have hpars' := csPars_eq_of_csShape hshape'
  have hded' := csDed_eq_of_csShape hshape'
  have hpars₀ : csPars (withTestCS (inclN Γ₀ Γ₂) Γ₀) = csPars Γ₀ := by
    rw [withTestCS, csPars_append, csPars_sTest, Set.union_empty]
  have hpars₂ : csPars (withTestCS (inclN Γ₀ Γ₂) Γ₂) = csPars Γ₂ := by
    rw [withTestCS, csPars_append, csPars_sTest, Set.union_empty]
  have hpars₀₂ : csPars Γ₀ = csPars Γ₂ := by rw [← hpars₀, ← hpars₂, hpars']
  -- the leaf
  have hokΛ : XSysOk Λ := (inclOk Γ₀ Γ₂ hwf).stdStar hder
  have hwfΛ : XSysWF Λ := hokΛ.wf
  have hPeqn : ∀ e ∈ P, XItem.IsEqn e := fun e he => (hPok e he).isEqn
  have hparsΛ : xPars Λ = csPars (withTestCS (inclN Γ₀ Γ₂) Γ₀) := by
    rw [xPars_eq_of_derivation' hder.toTransStar, encodedTest, xPars_ofCSystemW]
  have hRE' : ∀ p ∈ renClosureInj (RuleList.toRules R₀),
      Conv (RuleList.toRules R₀) p.lhs p.rhs :=
    conv_of_mem_renClosureInj fun p hp => Relation.EqvGen.rel _ _ (Step.of_mem hp)
  -- the canonical solution and what it does at the leaf
  obtain ⟨hrcΛ, hsatΛ, hsatc⟩ := canonSol_leaf_spec hwf hconf hRfree hder htest hPok hk
  obtain ⟨hsolS, heqvS⟩ := sol_csRead_canonSol hwf hconf hRfree hder htest hPok hk
  have hconst : ∀ (υ : sig.Srt) (y : var υ), (⟨υ, y⟩ : Sigma var) ∉ xVars Λ →
      PubTerm ((canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
        (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).1 υ y) ∧
      ((canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
        (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).1 υ y).varFinset = ∅ := by
    intro υ y hy
    have hsol : (⟨υ, y⟩ : Sigma var) ∉ xSolvedSo (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) := by
      rw [leafSys, mem_xSolvedSo_append, xSolvedSo_eqns (fun _ he => isEqn_of_mem_leafSys_eqns
        hPeqn he), xSolvedSo_xCore]
      rintro (h | h)
      · exact hy (xSoDom_subset_xVars Λ (Or.inr h))
      · exact h
    have hpar : (⟨υ, y⟩ : Sigma var) ∉ xPars (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) := by
      rw [xPars_leafSys hPeqn]
      exact fun h => hy (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xPars_subset_xBound _ h)))
    rw [canonSol, canonFrom_rc_of_not_mem hsol, FreshConsts.rc₀_of_not_mem _ hpar]
    exact ⟨pubTerm_constTerm _ (FreshConsts.pub _ _ _) _, varFinset_constTerm _ _⟩
  generalize hσ : (canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
    (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).1 = σ₀
    at hrcΛ hsatΛ hsatc hsolS heqvS hfalse hconst
  generalize (canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
    (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).2 = lv₀ at hsatΛ hsatc heqvS
  -- the failing equation, a variant of a pending one
  obtain ⟨Zs', M', N', hmem', hne⟩ := exists_fail_of_holdsTest_false hconf hfalse
  obtain ⟨M₁, N₁, hmem₁, rfl, rfl⟩ := exists_eqn_of_mem_xSubstSo hmem'
  obtain ⟨e₀, he₀, hα⟩ := forall₂_mem_right
    (forall₂_alphaListFrom _ hPeqn (belowBase_pend (Λ := Λ) (Γ' := withTestCS (inclN Γ₀ Γ₂) Γ₂)))
    _ hmem₁
  obtain ⟨Zs, τ, M, N, rfl⟩ := (hPeqn e₀ he₀).exists
  obtain ⟨Zs₁, τ₁, M₂, N₂, ζ, ζ', heq, -, hfix, hren⟩ := hα
  cases heq
  change XItem.eqn Zs' M₁ N₁ =
    XItem.eqn (Zs.map fun p : Sigma var => (⟨p.1, ζ p.1 p.2⟩ : Sigma var))
      (M.subst ζ.toSubst) (N.subst ζ.toSubst) at hren
  cases hren
  have hbind' : ∀ z ∈ Zs.map (fun p : Sigma var => (⟨p.1, ζ p.1 p.2⟩ : Sigma var)),
      z ∉ xVars Λ := fun z hz hc => by
    have hge := alphaListFrom_binders_ge _ hPeqn _ hmem₁ _ rfl z hz
    exact absurd (lt_leafBase_of_mem_leaf (P := P) (Γ' := withTestCS (inclN Γ₀ Γ₂) Γ₂) hc)
      (Nat.not_lt.mpr (le_trans (Nat.le_add_right _ _) hge))
  -- the records are absorbed: the tested instances are the renamed equation under σ₀
  have habs : ∀ T : Term sig var (), (T.subst (recSubst (xCore Λ))).subst σ₀ = T.subst σ₀ :=
    fun T => by
      rw [Term.subst_subst]
      exact Term.subst_congr fun p _ => recSubst_absorb hsatc p.1 p.2
  rw [habs, habs] at hne
  -- the twin the equation comes from, and the leaf's solution read there
  obtain ⟨z, Δ₁, hΓz, hzΛ, hzΔ, hsub, heΔ, hnames⟩ := hPtw _ he₀
  have hokΔ₁ : XSysOk Δ₁ := (inclOk Γ₀ Γ₂ hwf).stdStar (hΓz.trans hzΔ)
  have hwfΔ₁ : XSysWF Δ₁ := hokΔ₁.wf
  have hreachΔ₁ := xReach_of_derivation' hRE' (xReach_ofCSystemW hwfS) (hΓz.trans hzΔ).toTransStar
  obtain ⟨hrcz, hsatz⟩ := xStdStar_sound hRE' hzΛ σ₀ lv₀ hrcΛ hsatΛ.weaken
  obtain ⟨hrcΔ, hsatΔ⟩ := exists_weak_of_subN hwfΔ₁ hokΔ₁.sep hsub hrcz hsatz
  generalize hrc' : (canonFrom σ₀ lv₀ (xExtras Δ₁ z)).1 = rc' at hrcΔ hsatΔ
  generalize hlv' : (canonFrom σ₀ lv₀ (xExtras Δ₁ z)).2 = lv' at hsatΔ
  -- which agrees with the leaf's where the twin resolves nothing afresh
  have hfreshSo : ∀ p ∈ xVars z, p ∉ xSolvedSo (xExtras Δ₁ z) := fun p hp hc =>
    (not_mem_xVars_of_mem_xSolved_xExtras hwfΔ₁ hokΔ₁.sep hsub.subset (Or.inl hc)).2 hp
  have hagreeRc : ∀ p ∈ xVars z, rc' p.1 p.2 = σ₀ p.1 p.2 := fun p hp => by
    rw [← hrc']
    exact canonFrom_rc_of_not_mem (hfreshSo p hp)
  -- and at the input's variables: the twin resolves afresh only names the supply minted
  have hlvRoot : ∀ p ∈ xVars (encodedTest (inclN Γ₀ Γ₂) Γ₀), lv' p.1 p.2 = lv₀ p.1 p.2 := by
    intro p hp
    rw [← hlv']
    refine canonFrom_lv_of_not_mem fun hc => ?_
    have h := not_mem_xVars_of_mem_xSolved_xExtras hwfΔ₁ hokΔ₁.sep hsub.subset (Or.inr hc)
    rcases hnames p (mem_xVars_of_mem_xIntro h.1) with hold | hmnt
    · exact h.2 hold
    · exact hmint p hmnt hp
  -- the equation at its position in the twin, and its recipes
  obtain ⟨Δ₁₁, Δ₁₂, hdec⟩ := List.append_of_mem heΔ
  have hok := hwfΔ₁.recipesOk_of_eq hdec
  have hZs : Zs ∈ xBinders Δ₁ := ⟨_, M, N, heΔ⟩
  have hkeepzΛ : xKeep z ⊆ xKeep Λ := xKeep_mono_of_xStdStar hzΛ
  have hfreeKeep : ∀ q : Sigma var, q ∈ xPars Δ₁₁ ∪ xDed Δ₁₁ → q ∈ xKeep z := fun q hq => by
    rcases hq with hq | hq
    · refine Or.inl ?_
      rw [xPars_congr hsub.1, hdec, xPars_append]
      exact Or.inl hq
    · refine Or.inr (Or.inl ?_)
      rw [xDed_congr hsub.1, hdec, xDed_append]
      exact Or.inl hq
  have hkeepVars : ∀ q ∈ xKeep z, q ∈ xVars z := fun q hq =>
    mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (by
      rcases hq with hq | hq | hq
      · exact xPars_subset_xBound _ hq
      · exact xDed_subset_xBound _ hq
      · exact xSolvedSo_subset_xBound _ hq))
  -- the two sides under σ₀ are legal recipes of the first system
  have hrecipe : ∀ T : Term sig var (),
      RecipeIn (xPars Δ₁₁ ∪ xDed Δ₁₁ ∪ {p | p ∈ Zs}) T →
        (∀ q ∈ T.varFinset, q ∉ Zs → ζ q.1 q.2 = q.2) →
        Recipe (withTestCS (inclN Γ₀ Γ₂) Γ₀) ((T.subst ζ.toSubst).subst σ₀) := by
    intro T hT hTfix
    have hvar : ∀ q ∈ T.varFinset,
        PubTerm (σ₀ q.1 (ζ q.1 q.2)) ∧
          ∀ r ∈ (σ₀ q.1 (ζ q.1 q.2)).varFinset, r ∈ csPars (withTestCS (inclN Γ₀ Γ₂) Γ₀) := by
      intro q hq
      by_cases hqZ : q ∈ Zs
      · obtain ⟨hpub, hvars⟩ := hconst q.1 (ζ q.1 q.2)
          (hbind' _ (List.mem_map.mpr ⟨q, hqZ, rfl⟩))
        refine ⟨hpub, fun r hr => ?_⟩
        rw [hvars] at hr
        exact absurd hr (Finset.notMem_empty _)
      · rw [hTfix q hq hqZ]
        have hqk : q ∈ xKeep Λ :=
          hkeepzΛ (hfreeKeep q ((hT.2 (Finset.mem_coe.mpr hq)).resolve_right hqZ))
        rcases hqk with h | h | h
        · rw [hrcΛ q h]
          refine ⟨Specification.pubTerm_var _, fun r hr => ?_⟩
          rw [Term.varFinset_var, Finset.mem_singleton] at hr
          rw [hr, ← hparsΛ]
          exact h
        · obtain ⟨it, hit, hdv⟩ := List.mem_map.mp h
          obtain ⟨Δ₁', Δ₂', hdec'⟩ := List.append_of_mem hit
          have hrec := xRecipe_of_soVar hwfΛ hrcΛ hsatΛ hdec' (XItem.soVar_of_dedVar hdv)
          refine ⟨hrec.1, fun r hr => ?_⟩
          have := hrec.2 (Finset.mem_coe.mpr hr)
          rw [← hparsΛ, hdec', xPars_append]
          exact Or.inl this
        · obtain ⟨it, hit, hsv⟩ := List.mem_map.mp h
          obtain ⟨Δ₁', Δ₂', hdec'⟩ := List.append_of_mem hit
          have hso : XItem.soVar it = some q := by
            cases it <;> simp_all [XItem.solvedSo, XItem.soVar]
          have hrec := xRecipe_of_soVar hwfΛ hrcΛ hsatΛ hdec' hso
          refine ⟨hrec.1, fun r hr => ?_⟩
          have := hrec.2 (Finset.mem_coe.mpr hr)
          rw [← hparsΛ, hdec', xPars_append]
          exact Or.inl this
    refine ⟨pubTerm_subst_of_varFinset (pubTerm_ren ζ hT.1) fun p hp => ?_, fun r hr => ?_⟩
    · rw [Term.varFinset_subst, Finset.mem_biUnion] at hp
      obtain ⟨q, hq, hp⟩ := hp
      rw [Ren.toSubst_apply, Term.varFinset_var, Finset.mem_singleton] at hp
      subst hp
      exact (hvar q hq).1
    · rw [Finset.mem_coe, Term.varFinset_subst, Finset.mem_biUnion] at hr
      obtain ⟨p, hp, hr⟩ := hr
      rw [Term.varFinset_subst, Finset.mem_biUnion] at hp
      obtain ⟨q, hq, hp⟩ := hp
      rw [Ren.toSubst_apply, Term.varFinset_var, Finset.mem_singleton] at hp
      subst hp
      exact (hvar q hq).2 r hr
  have hrecA := hrecipe M hok.1 fun q hq hqZ => hfix q ⟨Or.inl (Finset.mem_coe.mpr hq), hqZ⟩
  have hrecB := hrecipe N hok.2 fun q hq hqZ => hfix q ⟨Or.inr (Finset.mem_coe.mpr hq), hqZ⟩
  -- the equation holds in the first system's frame, under the twin's solution patched to the
  -- renamed binders
  let rc₁ : Subst sig var var := fun υ y =>
    if (⟨υ, y⟩ : Sigma var) ∈ Zs then σ₀ υ (ζ υ y) else rc' υ y
  have hagree : ∀ p : Sigma var, p ∉ Zs → rc₁ p.1 p.2 = rc' p.1 p.2 := fun p hp => by
    simp only [rc₁, hp, ↓reduceIte]
  have hsat₁ : XSatBy (RuleList.toRules R₀) (renClosureInj (RuleList.toRules R₀)) true rc₁ lv' Δ₁ :=
    xSatBy_patch hwfΔ₁ hZs hagree hsatΔ
  have hrc₁ : RcOk rc₁ Δ₁ := fun p hp => by
    rw [hagree p (not_mem_xPars_of_binder hwfΔ₁ hZs · hp)]
    exact hrcΔ p hp
  have hsubst₁ : ∀ T : Term sig var (),
      RecipeIn (xPars Δ₁₁ ∪ xDed Δ₁₁ ∪ {p | p ∈ Zs}) T →
        (∀ q ∈ T.varFinset, q ∉ Zs → ζ q.1 q.2 = q.2) →
        T.subst rc₁ = (T.subst ζ.toSubst).subst σ₀ := fun T hT hTfix => by
    rw [Term.subst_subst]
    refine Term.subst_congr fun p hp => ?_
    rw [Ren.toSubst_apply, Term.subst_var]
    by_cases hpZ : p ∈ Zs
    · simp only [rc₁, hpZ, ↓reduceIte]
    · rw [hagree p hpZ, hTfix p hp hpZ,
        hagreeRc p (hkeepVars p (hfreeKeep p ((hT.2 (Finset.mem_coe.mpr hp)).resolve_right hpZ)))]
  have hval := (hreachΔ₁.phiOk rc₁ lv' hrc₁ hsat₁).2 Zs () (M.subst rc₁) (N.subst rc₁)
    (List.mem_map.mpr ⟨XItem.eqn Zs M N, heΔ, rfl⟩)
  rw [hsubst₁ M hok.1 fun q hq hqZ => hfix q ⟨Or.inl (Finset.mem_coe.mpr hq), hqZ⟩,
    hsubst₁ N hok.2 fun q hq hqZ => hfix q ⟨Or.inr (Finset.mem_coe.mpr hq), hqZ⟩] at hval
  -- in the input's frame the twin's values are the leaf's
  have hframe : xFrame (encodedTest (inclN Γ₀ Γ₂) Γ₀) lv' =
      xFrame (encodedTest (inclN Γ₀ Γ₂) Γ₀) lv₀ :=
    xFrame_congr_lv fun υ w t hkn => isubst_congr_of_vars fun q hq =>
      hlvRoot q (mem_xVars_of_mem_xValVars (Set.mem_biUnion hkn (by rw [XItem.valVars]; exact hq)))
  change Val.Eqv (RuleList.toRules R₀) (xEval (encodedTest (inclN Γ₀ Γ₂) Γ₀) lv' _)
    (xEval (encodedTest (inclN Γ₀ Γ₂) Γ₀) lv' _) at hval
  rw [xEval, xEval, hframe] at hval
  change Val.Eqv (RuleList.toRules R₀) (xEval (encodedTest (inclN Γ₀ Γ₂) Γ₀) lv₀ _)
    (xEval (encodedTest (inclN Γ₀ Γ₂) Γ₀) lv₀ _) at hval
  have hbridge : ∀ T : Term sig var (), Recipe (withTestCS (inclN Γ₀ Γ₂) Γ₀) T →
      Val.Eqv (RuleList.toRules R₀) (xEval (encodedTest (inclN Γ₀ Γ₂) Γ₀) lv₀ T)
        (dsubst (fo (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₀) σ₀)
          (withTestCS (inclN Γ₀ Γ₂) Γ₀)) T) := fun T hT => by
    have h := eqv_xEval_dsubst hwfS (List.append_nil _).symm heqvS hT
    rw [xEval, encodedTest, xFrame_ofCSystemW]
    rw [xEval] at h
    exact h
  have hvalS := ((hbridge _ hrecA).symm.trans hval).trans (hbridge _ hrecB)
  exact ⟨_, _, hrecA, hrecB, hvalS, hne⟩

/-- **One of the pending equations failing refutes the inclusion**: the equation is an equation of
the pruned twin of a phase from a node above the leaf; the canonical solution, read down to that
node and across the subsumption to the twin, is a weak solution of the twin, where the equation is
`Φ₀`-correct. The test pair is then re-pointed to the equation's two sides under the canonical
solution, as for one of the leaf's own equations. -/
theorem exists_sol_not_sol_of_holdsPend_false [Fresh sig var] (hwf : sysWFTest Γ₀ = true)
    (hwf₂ : sysWFTest Γ₂ = true) (hconf : Confluent (RuleList.toRules R₀))
    (hRfree : ∀ p ∈ R₀, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem (RuleList.toRules R₀) f)
    (hshape : shapeTest Γ₀ Γ₂ = true)
    (hmint : ∀ p : Sigma var, Minted p → p ∉ xVars (encodedTest (inclN Γ₀ Γ₂) Γ₀))
    (hder : XStdStar (renClosureInj (RuleList.toRules R₀)) (encodedTest (inclN Γ₀ Γ₂) Γ₀) Λ)
    (htest : resolvedTest R₀ R₀ hsubR Λ = true) (hPok : ∀ e ∈ P, PendOk Λ e)
    (hPtw : ∀ e ∈ P, PendTwin R₀ (encodedTest (inclN Γ₀ Γ₂) Γ₀) Λ e)
    (hk : kindsTest (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) = true)
    (hfalse : holdsTest R₀ hsubR (withTestCS (inclN Γ₀ Γ₂) Γ₂) (testW (inclN Γ₀ Γ₂) Γ₀)
      (canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
        (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).1
      (leafPend Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) = false) :
    ∃ θ : Subst sig var var, Sol (RuleList.toRules R₀) (withTestCS (inclN Γ₀ Γ₂) Γ₀) θ ∧
      ¬ Sol (RuleList.toRules R₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂) θ := by
  obtain ⟨A, B, hrecA, hrecB, hvalS, hne⟩ :=
    exists_sep_of_holdsPend_false hwf hwf₂ hconf hRfree hshape hmint hder htest hPok hPtw hk hfalse
  have hn₀ : maxVar Γ₀ ≤ inclN Γ₀ Γ₂ := le_max_left _ _
  have hn₂ : maxVar Γ₂ ≤ inclN Γ₀ Γ₂ := le_max_right _ _
  have hwfS : SysWF (withTestCS (inclN Γ₀ Γ₂) Γ₀) := inclWF Γ₀ Γ₂ hwf
  have hwfΓ' : SysWF (withTestCS (inclN Γ₀ Γ₂) Γ₂) :=
    sysWF_withTestCS (sysWF_of_test hwf₂) hn₂
  have hshape' : csShape (withTestCS (inclN Γ₀ Γ₂) Γ₀) = csShape (withTestCS (inclN Γ₀ Γ₂) Γ₂) := by
    rw [withTestCS, withTestCS, csShape_append, csShape_append, csShape_eq_of_shapeTest hshape]
  have hpars' := csPars_eq_of_csShape hshape'
  have hded' := csDed_eq_of_csShape hshape'
  have hpars₀ : csPars (withTestCS (inclN Γ₀ Γ₂) Γ₀) = csPars Γ₀ := by
    rw [withTestCS, csPars_append, csPars_sTest, Set.union_empty]
  have hpars₂ : csPars (withTestCS (inclN Γ₀ Γ₂) Γ₂) = csPars Γ₂ := by
    rw [withTestCS, csPars_append, csPars_sTest, Set.union_empty]
  have hpars₀₂ : csPars Γ₀ = csPars Γ₂ := by rw [← hpars₀, ← hpars₂, hpars']
  obtain ⟨hsolS, heqvS⟩ := sol_csRead_canonSol hwf hconf hRfree hder htest hPok hk
  generalize hσ : (canonSol (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
    (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂)))).1 = σ₀
    at hsolS heqvS hrecA hrecB hvalS hne
  -- the witness: the test pair re-pointed to the two sides
  have hxy : (⟨(), (testFo (inclN Γ₀ Γ₂)).1⟩ : Sigma var) ≠ ⟨(), (testFo (inclN Γ₀ Γ₂)).2⟩ := by
    simp only [ne_eq, Sigma.mk.injEq, heq_eq_eq, true_and]
    exact testFo_ne _
  have hx₀ : (⟨(), (testFo (inclN Γ₀ Γ₂)).1⟩ : Sigma var) ∉ csBound Γ₀ := fun hc =>
    absurd (lt_maxVar (csBound_subset_xVars hc)) (by simpa using not_lt_testFo_fst hn₀)
  have hy₀ : (⟨(), (testFo (inclN Γ₀ Γ₂)).2⟩ : Sigma var) ∉ csBound Γ₀ := fun hc =>
    absurd (lt_maxVar (csBound_subset_xVars hc)) (by simpa using not_lt_testFo_snd hn₀)
  have hx₂ : (⟨(), (testFo (inclN Γ₀ Γ₂)).1⟩ : Sigma var) ∉ csBound Γ₂ := fun hc =>
    absurd (lt_maxVar (csBound_subset_xVars hc)) (by simpa using not_lt_testFo_fst hn₂)
  have hy₂ : (⟨(), (testFo (inclN Γ₀ Γ₂)).2⟩ : Sigma var) ∉ csBound Γ₂ := fun hc =>
    absurd (lt_maxVar (csBound_subset_xVars hc)) (by simpa using not_lt_testFo_snd hn₂)
  let θ' : Subst sig var var :=
    updRecipe (updRecipe (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₀) σ₀)
      (testFo (inclN Γ₀ Γ₂)).1 (A))
      (testFo (inclN Γ₀ Γ₂)).2 (B)
  have hθ'x : θ' () (testFo (inclN Γ₀ Γ₂)).1 = A := by
    simp only [θ']
    rw [updRecipe_of_ne _ _ _ _ hxy, updRecipe_self]
  have hθ'y : θ' () (testFo (inclN Γ₀ Γ₂)).2 = B := by
    simp only [θ']
    rw [updRecipe_self]
  have hagree' : ∀ (Γ : CSystem sig var Unit),
      (⟨(), (testFo (inclN Γ₀ Γ₂)).1⟩ : Sigma var) ∉ csBound Γ →
      (⟨(), (testFo (inclN Γ₀ Γ₂)).2⟩ : Sigma var) ∉ csBound Γ →
      ∀ (υ : sig.Srt) (z : var υ), (⟨υ, z⟩ : Sigma var) ∈ csDed Γ →
        csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₀) σ₀ υ z = θ' υ z := by
    intro Γ hxΓ hyΓ υ z hz
    have hzy : (⟨υ, z⟩ : Sigma var) ≠ ⟨(), (testFo (inclN Γ₀ Γ₂)).2⟩ := fun he =>
      not_mem_csDed_of_not_mem_csBound hyΓ (he ▸ hz)
    have hzx : (⟨υ, z⟩ : Sigma var) ≠ ⟨(), (testFo (inclN Γ₀ Γ₂)).1⟩ := fun he =>
      not_mem_csDed_of_not_mem_csBound hxΓ (he ▸ hz)
    simp only [θ']
    rw [updRecipe_of_ne _ _ _ _ hzy, updRecipe_of_ne _ _ _ _ hzx]
  have hvarsA : ∀ p ∈ (A).varFinset, p ∈ csPars Γ₀ := fun p hp => by
    rw [← hpars₀]
    exact hrecA.2 (Finset.mem_coe.mpr hp)
  have hvarsB : ∀ p ∈ (B).varFinset, p ∈ csPars Γ₀ := fun p hp => by
    rw [← hpars₀]
    exact hrecB.2 (Finset.mem_coe.mpr hp)
  refine ⟨θ', ?_, ?_⟩
  · refine (Sol_append_sTest hxy hx₀).mpr
      ⟨(Sol_congr (hagree' Γ₀ hx₀ hy₀)).mp (Sol_of_append hsolS), ?_, ?_, ?_⟩
    · rw [hθ'x]
      exact ⟨hrecA.1, fun p hp => hvarsA p (Finset.mem_coe.mp hp)⟩
    · rw [hθ'y]
      exact ⟨hrecB.1, fun p hp => hvarsB p (Finset.mem_coe.mp hp)⟩
    · rw [hθ'x, hθ'y, ← fo_congr (hagree' Γ₀ hx₀ hy₀)]
      intro i
      rw [← dsubst_fo_prefix_vars hwfS (fun p hp => Or.inl (hvarsA p hp)) i,
        ← dsubst_fo_prefix_vars hwfS (fun p hp => Or.inl (hvarsB p hp)) i]
      exact hvalS i
  · intro hs
    have h4 := ((Sol_append_sTest hxy hx₂).mp hs).2.2.2
    rw [hθ'x, hθ'y] at h4
    refine hne fun i => ?_
    have hfo : fo (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂) σ₀) Γ₂ =
        fo θ' Γ₂ := fo_congr fun υ z hz => by
      have hzΓ' : (⟨υ, z⟩ : Sigma var) ∈ csDed (withTestCS (inclN Γ₀ Γ₂) Γ₂) := by
        rw [withTestCS, csDed_append]
        exact Or.inl hz
      rw [csRead_of_not_mem (hwfΓ'.csDed_not_csPars _ hzΓ'), ← hagree' Γ₂ hx₂ hy₂ υ z hz,
        csRead_of_not_mem (hwfS.csDed_not_csPars _ (by rwa [hded']))]
    have hA'' : ∀ j : Unit, dsubst (fo (csRead (testW (inclN Γ₀ Γ₂) Γ₀)
        (withTestCS (inclN Γ₀ Γ₂) Γ₂) σ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂))
          (A) j =
        dsubst (fo (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂) σ₀) Γ₂)
          (A) j :=
      dsubst_fo_prefix_vars hwfΓ' fun p hp => Or.inl (by rw [← hpars₀₂]; exact hvarsA p hp)
    have hB'' : ∀ j : Unit, dsubst (fo (csRead (testW (inclN Γ₀ Γ₂) Γ₀)
        (withTestCS (inclN Γ₀ Γ₂) Γ₂) σ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂))
          (B) j =
        dsubst (fo (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂) σ₀) Γ₂)
          (B) j :=
      dsubst_fo_prefix_vars hwfΓ' fun p hp => Or.inl (by rw [← hpars₀₂]; exact hvarsB p hp)
    rw [hA'' i, hB'' i, hfo]
    exact h4 i

/-- **A negative answer of the leaf test refutes the inclusion.** -/
theorem exists_sol_not_sol_of_leafIncl_false [Fresh sig var] (hwf : sysWFTest Γ₀ = true)
    (hwf₂ : sysWFTest Γ₂ = true) (hconf : Confluent (RuleList.toRules R₀))
    (hRfree : ∀ p ∈ R₀, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem (RuleList.toRules R₀) f)
    (hshape : shapeTest Γ₀ Γ₂ = true)
    (hmint : ∀ p : Sigma var, Minted p → p ∉ xVars (encodedTest (inclN Γ₀ Γ₂) Γ₀))
    (hder : XStdStar (renClosureInj (RuleList.toRules R₀)) (encodedTest (inclN Γ₀ Γ₂) Γ₀) Λ)
    (htest : resolvedTest R₀ R₀ hsubR Λ = true) (hPok : ∀ e ∈ P, PendOk Λ e)
    (hPtw : ∀ e ∈ P, PendTwin R₀ (encodedTest (inclN Γ₀ Γ₂) Γ₀) Λ e)
    (h : leafIncl R₀ hsubR (withTestCS (inclN Γ₀ Γ₂) Γ₂) (testW (inclN Γ₀ Γ₂) Γ₀) Λ P = false) :
    ∃ θ : Subst sig var var, Sol (RuleList.toRules R₀) (withTestCS (inclN Γ₀ Γ₂) Γ₀) θ ∧
      ¬ Sol (RuleList.toRules R₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂) θ := by
  have hk := kindsTest_leaf R₀ Γ₀ Γ₂ hwf hconf hder htest hPok
  rcases leafIncl_eq_false hk h with hfalse | hfalse | hfalse
  · exact exists_sol_not_sol_of_solTest_false hwf hwf₂ hconf hRfree hshape hder htest hPok hk
      hfalse
  · exact exists_sol_not_sol_of_holdsOwn_false hwf hwf₂ hconf hRfree hshape hder htest hPok hk
      hfalse
  · exact exists_sol_not_sol_of_holdsPend_false hwf hwf₂ hconf hRfree hshape hmint hder htest hPok
      hPtw hk hfalse

/-- **The same read at a leaf of the search**, which is what the fused search hands back: a leaf
carrying `LeafGood` at the root, and the leaf test failing there. The pending equations' twins come
from the claim, the root having none of its own. -/
theorem exists_sol_not_sol_of_leafGood [Fresh sig var] (hwf : sysWFTest Γ₀ = true)
    (hwf₂ : sysWFTest Γ₂ = true) (hconf : Confluent (RuleList.toRules R₀))
    (hRfree : ∀ p ∈ R₀, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem (RuleList.toRules R₀) f)
    (hshape : shapeTest Γ₀ Γ₂ = true)
    (hmint : ∀ p : Sigma var, Minted p → p ∉ xVars (encodedTest (inclN Γ₀ Γ₂) Γ₀))
    {x : XSystem sig var Unit × XSystem sig var Unit}
    (hgood : LeafGood R₀ R₀ hsubR (encodedTest (inclN Γ₀ Γ₂) Γ₀) [] x)
    (hx : leafIncl R₀ hsubR (withTestCS (inclN Γ₀ Γ₂) Γ₂) (testW (inclN Γ₀ Γ₂) Γ₀) x.1 x.2
      = false) :
    ∃ θ : Subst sig var var, Sol (RuleList.toRules R₀) (withTestCS (inclN Γ₀ Γ₂) Γ₀) θ ∧
      ¬ Sol (RuleList.toRules R₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂) θ := by
  obtain ⟨hgd, hPc⟩ := hgood
  obtain ⟨hder, htest⟩ := hgd.toGood
  have hPok : ∀ e ∈ x.2, PendOk x.1 e := fun e he => (hPc e he).1
  have hPtw : ∀ e ∈ x.2, PendTwin R₀ (encodedTest (inclN Γ₀ Γ₂) Γ₀) x.1 e := fun e he =>
    ((hPc e he).2).resolve_left fun hc => absurd hc List.not_mem_nil
  exact exists_sol_not_sol_of_leafIncl_false hwf hwf₂ hconf hRfree hshape hmint hder htest hPok
    hPtw hx

end Refutation

/-! ## The negative verdict -/

/-- **The tool's central claim for the negative verdict of the second mode**: when a leaf of the
search fails the leaf test — at its solution test, at one of its own equations or at a pending
one — some solution of the first system with the test appended does not solve the second with the
test appended — under the chapter's hypotheses on `ℛ`, the two systems being well formed and of the
same shape, and the input's two tests passed. -/
theorem exists_sol_not_sol_of_includeTest {R₀ : List (Rule sig var)}
    {Γ₀ Γ₂ : CSystem sig var Unit} {hwf : sysWFTest Γ₀ = true}
    {hsub : subtermPropertyTest R₀ = true}
    (hwf₂ : sysWFTest Γ₂ = true) (hconf : Confluent (RuleList.toRules R₀))
    (hRfree : ∀ p ∈ R₀, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem (RuleList.toRules R₀) f)
    (hshape : shapeTest Γ₀ Γ₂ = true)
    (h : includeTest R₀ Γ₀ Γ₂ hwf hsub = false) :
    ∃ θ : Subst sig var var, Sol (RuleList.toRules R₀) (withTestCS (inclN Γ₀ Γ₂) Γ₀) θ ∧
      ¬ Sol (RuleList.toRules R₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂) θ := by
  let _ : Fresh sig var := freshNatAbove (reserved R₀ (withTestCS (inclN Γ₀ Γ₂) Γ₀))
  rw [includeTest] at h
  obtain ⟨x, -, hx⟩ := exists_eq_false_of_all_eq_false h
  obtain ⟨hgood, hPc⟩ := x.2
  obtain ⟨hder, htest⟩ := hgood.toGood
  have hPok : ∀ e ∈ x.1.2, PendOk x.1.1 e := fun e he => (hPc e he).1
  have hPtw : ∀ e ∈ x.1.2, PendTwin R₀ (encodedTest (inclN Γ₀ Γ₂) Γ₀) x.1.1 e := fun e he =>
    ((hPc e he).2).resolve_left fun hc => absurd hc List.not_mem_nil
  exact exists_sol_not_sol_of_leafIncl_false hwf hwf₂ hconf hRfree hshape
    (minted_not_mem_encoded R₀ (withTestCS (inclN Γ₀ Γ₂) Γ₀)) hder htest hPok hPtw hx

/-- **`prop:resume`(2)'s witness at the tool.** When the inclusion test fails, the leaf it fails at
carries the clause's whole witness: an assignment that is a **weak solution** of the first system
with the test appended (`xSatBy_csRead_canonSol`), whose dag is at most the polynomial in that
system's size (`ncard_xLvSt_canonSol_le`), whose symbols are the input's, the rules' or public
constants (`occurs_canonSol_leaf`), and which satisfies the clause's **alternative**: either it
fails to solve the second system — condition (a) — or two legal recipes of the first separate the
two frames — condition (b), at one of the leaf's own equations or at a pending one
(`exists_sep_of_holdsOwn_false`, `exists_sep_of_holdsPend_false`). The three branches are exactly
those of `leafIncl_eq_false`. -/
theorem exists_small_sol_alternative_of_includeTest {R₀ : List (Rule sig var)}
    {Γ₀ Γ₂ : CSystem sig var Unit} {hwf : sysWFTest Γ₀ = true}
    {hsub : subtermPropertyTest R₀ = true} (hwf₂ : sysWFTest Γ₂ = true)
    (hconf : Confluent (RuleList.toRules R₀))
    (hRfree : ∀ p ∈ R₀, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem (RuleList.toRules R₀) f)
    (hshape : shapeTest Γ₀ Γ₂ = true) (h : includeTest R₀ Γ₀ Γ₂ hwf hsub = false) :
    ∃ (rc : Subst sig var var) (lv : ∀ τ : sig.Srt, var τ → Val sig var Unit τ),
      XSatBy (RuleList.toRules R₀) (renClosureInj (RuleList.toRules R₀)) true
          (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₀) rc) lv
          (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₀)) ∧
      (∀ V : Set (Sigma var), V.Finite →
        (xLvSt lv V default).ncard
          ≤ resumeBound (2 * cSize (withTestCS (inclN Γ₀ Γ₂) Γ₀))
              (xStRules (RuleList.toRules R₀)).ncard + V.ncard) ∧
      (∀ f : sig.Op, (∃ (τ : sig.Srt) (y : var τ) (i : Unit), Occurs f (lv τ y i)) →
        xValOccursOp f (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₀)) ∨
        (∃ rule ∈ RuleList.toRules R₀, Occurs f rule.lhs ∨ Occurs f rule.rhs) ∨
        (Kinds.Pub f ∧ sig.arity f = 0)) ∧
      (¬ Sol (RuleList.toRules R₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂)
          (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂) rc) ∨
        ∃ A B : Term sig var (),
          Recipe (withTestCS (inclN Γ₀ Γ₂) Γ₀) A ∧ Recipe (withTestCS (inclN Γ₀ Γ₂) Γ₀) B ∧
          Val.Eqv (RuleList.toRules R₀)
            (dsubst (fo (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₀) rc)
              (withTestCS (inclN Γ₀ Γ₂) Γ₀)) A)
            (dsubst (fo (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₀) rc)
              (withTestCS (inclN Γ₀ Γ₂) Γ₀)) B) ∧
          ¬ Val.Eqv (RuleList.toRules R₀)
            (dsubst (fo (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂) rc)
              (withTestCS (inclN Γ₀ Γ₂) Γ₂)) A)
            (dsubst (fo (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂) rc)
              (withTestCS (inclN Γ₀ Γ₂) Γ₂)) B)) := by
  let _ : Fresh sig var := freshNatAbove (reserved R₀ (withTestCS (inclN Γ₀ Γ₂) Γ₀))
  rw [includeTest] at h
  obtain ⟨x, -, hx⟩ := exists_eq_false_of_all_eq_false h
  obtain ⟨hgood, hPc⟩ := x.2
  have hder := hgood.toGood.1
  have htest := hgood.2
  have hPok : ∀ e ∈ x.1.2, PendOk x.1.1 e := fun e he => (hPc e he).1
  have hPtw : ∀ e ∈ x.1.2, PendTwin R₀ (encodedTest (inclN Γ₀ Γ₂) Γ₀) x.1.1 e := fun e he =>
    ((hPc e he).2).resolve_left fun hc => absurd hc List.not_mem_nil
  have hk : kindsTest (leafSys x.1.1 x.1.2 (withTestCS (inclN Γ₀ Γ₂) Γ₂)) = true :=
    kindsTest_leaf R₀ Γ₀ Γ₂ hwf hconf hder htest hPok
  refine ⟨_, _, xSatBy_csRead_canonSol hwf hconf hRfree hder htest hPok hk,
    fun V hV => ncard_xLvSt_canonSol_le hwf x.2 hk hV,
    fun f hf => occurs_canonSol_leaf x.2 hk hf, ?_⟩
  rcases leafIncl_eq_false hk hx with hfalse | hfalse | hfalse
  · exact Or.inl (not_sol_of_solTest_false hconf hfalse)
  · exact Or.inr (exists_sep_of_holdsOwn_false hwf hwf₂ hconf hRfree hshape hder htest hPok hk
      hfalse)
  · exact Or.inr (exists_sep_of_holdsPend_false hwf hwf₂ hconf hRfree hshape
      (minted_not_mem_encoded R₀ (withTestCS (inclN Γ₀ Γ₂) Γ₀)) hder htest hPok hPtw hk hfalse)

/-- **`prop:resume`(2)'s forward reading, as the chapter states it**: *non-inclusion* — not a
failure of the test — gives the witness. The test is complete (`sol_of_includeTest`: a positive
answer means the solutions really are included), so a `θ` solving the first system with the test
appended and not the second makes the test answer `false`, and the lemma above hands back the
witness. The hypotheses beyond the chapter's on `ℛ` are its own: the second system **positive**,
and the two systems of the same shape. -/
theorem exists_small_sol_alternative_of_not_incl {R₀ : List (Rule sig var)}
    {Γ₀ Γ₂ : CSystem sig var Unit} {hwf : sysWFTest Γ₀ = true}
    {hsub : subtermPropertyTest R₀ = true} (hwf₂ : sysWFTest Γ₂ = true)
    (hconf : Confluent (RuleList.toRules R₀))
    (hRvar : ∀ (υ : sig.Srt) (l r : Term sig var υ),
      (⟨υ, l, r⟩ : Rule sig var) ∈ RuleList.toRules R₀ → ∀ y : var υ, l ≠ Term.var y)
    (hvars : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    (hRfree : ∀ p ∈ R₀, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem (RuleList.toRules R₀) f)
    (hshape : shapeTest Γ₀ Γ₂ = true) (hpos : positiveTest Γ₂ = true)
    (hni : ∃ θ : Subst sig var var,
      Sol (RuleList.toRules R₀) (withTestCS (inclN Γ₀ Γ₂) Γ₀) θ ∧
        ¬ Sol (RuleList.toRules R₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂) θ) :
    ∃ (rc : Subst sig var var) (lv : ∀ τ : sig.Srt, var τ → Val sig var Unit τ),
      XSatBy (RuleList.toRules R₀) (renClosureInj (RuleList.toRules R₀)) true
          (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₀) rc) lv
          (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₀)) ∧
      (∀ V : Set (Sigma var), V.Finite →
        (xLvSt lv V default).ncard
          ≤ resumeBound (2 * cSize (withTestCS (inclN Γ₀ Γ₂) Γ₀))
              (xStRules (RuleList.toRules R₀)).ncard + V.ncard) ∧
      (∀ f : sig.Op, (∃ (τ : sig.Srt) (y : var τ) (i : Unit), Occurs f (lv τ y i)) →
        xValOccursOp f (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₀)) ∨
        (∃ rule ∈ RuleList.toRules R₀, Occurs f rule.lhs ∨ Occurs f rule.rhs) ∨
        (Kinds.Pub f ∧ sig.arity f = 0)) ∧
      (¬ Sol (RuleList.toRules R₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂)
          (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂) rc) ∨
        ∃ A B : Term sig var (),
          Recipe (withTestCS (inclN Γ₀ Γ₂) Γ₀) A ∧ Recipe (withTestCS (inclN Γ₀ Γ₂) Γ₀) B ∧
          Val.Eqv (RuleList.toRules R₀)
            (dsubst (fo (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₀) rc)
              (withTestCS (inclN Γ₀ Γ₂) Γ₀)) A)
            (dsubst (fo (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₀) rc)
              (withTestCS (inclN Γ₀ Γ₂) Γ₀)) B) ∧
          ¬ Val.Eqv (RuleList.toRules R₀)
            (dsubst (fo (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂) rc)
              (withTestCS (inclN Γ₀ Γ₂) Γ₂)) A)
            (dsubst (fo (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂) rc)
              (withTestCS (inclN Γ₀ Γ₂) Γ₂)) B)) := by
  obtain ⟨θ, hsol, hnot⟩ := hni
  refine exists_small_sol_alternative_of_includeTest (hwf := hwf) (hsub := hsub) hwf₂ hconf
    hRfree hshape (Bool.eq_false_iff.mpr fun hc => hnot ?_)
  exact sol_of_includeTest hconf hRvar hvars hwf₂ hshape hpos hc hsol

/-- **And S-equivalence fails** when the inclusion test fails either way. -/
theorem not_sEquiv_of_exists_sol_not_sol {R₀ : List (Rule sig var)}
    {Γ₀ Γ₂ : CSystem sig var Unit}
    (h : (∃ θ : Subst sig var var, Sol (RuleList.toRules R₀) (withTestCS (inclN Γ₀ Γ₂) Γ₀) θ ∧
            ¬ Sol (RuleList.toRules R₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂) θ) ∨
          ∃ θ : Subst sig var var, Sol (RuleList.toRules R₀) (withTestCS (inclN Γ₂ Γ₀) Γ₂) θ ∧
            ¬ Sol (RuleList.toRules R₀) (withTestCS (inclN Γ₂ Γ₀) Γ₀) θ) :
    ¬ SEquiv (RuleList.toRules R₀) Γ₀ Γ₂ := by
  intro hequiv
  have hn₀ : maxVar Γ₀ ≤ inclN Γ₀ Γ₂ := le_max_left _ _
  have hn₂ : maxVar Γ₂ ≤ inclN Γ₀ Γ₂ := le_max_right _ _
  have hxy : (⟨(), (testFo (inclN Γ₀ Γ₂)).1⟩ : Sigma var) ≠ ⟨(), (testFo (inclN Γ₀ Γ₂)).2⟩ := by
    simp only [ne_eq, Sigma.mk.injEq, heq_eq_eq, true_and]
    exact testFo_ne _
  have hceq := hequiv () _ _ hxy
    (fun hc => absurd (lt_maxVar (csBound_subset_xVars hc)) (by simpa using not_lt_testFo_fst hn₀))
    (fun hc => absurd (lt_maxVar (csBound_subset_xVars hc)) (by simpa using not_lt_testFo_snd hn₀))
    (fun hc => absurd (lt_maxVar (csBound_subset_xVars hc)) (by simpa using not_lt_testFo_fst hn₂))
    (fun hc => absurd (lt_maxVar (csBound_subset_xVars hc)) (by simpa using not_lt_testFo_snd hn₂))
  rcases h with ⟨θ, hs, hns⟩ | ⟨θ, hs, hns⟩
  · exact hns ((hceq θ).mp hs)
  · have hn : inclN Γ₂ Γ₀ = inclN Γ₀ Γ₂ := max_comm _ _
    rw [hn] at hs hns
    exact hns ((hceq θ).mpr hs)

/-- **And a failing inclusion test refutes S-equivalence**, the witness coming from whichever
direction failed. -/
theorem not_sEquiv_of_includeTest {R₀ : List (Rule sig var)}
    {Γ₀ Γ₂ : CSystem sig var Unit} {hwf : sysWFTest Γ₀ = true} {hwf₂ : sysWFTest Γ₂ = true}
    {hsub : subtermPropertyTest R₀ = true}
    (hconf : Confluent (RuleList.toRules R₀))
    (hRfree : ∀ p ∈ R₀, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem (RuleList.toRules R₀) f)
    (hshape : shapeTest Γ₀ Γ₂ = true)
    (h : includeTest R₀ Γ₀ Γ₂ hwf hsub = false ∨
      includeTest R₀ Γ₂ Γ₀ hwf₂ hsub = false) :
    ¬ SEquiv (RuleList.toRules R₀) Γ₀ Γ₂ := by
  have hshape' : shapeTest Γ₂ Γ₀ = true := decide_eq_true (csShape_eq_of_shapeTest hshape).symm
  refine not_sEquiv_of_exists_sol_not_sol (h.imp ?_ ?_)
  · exact exists_sol_not_sol_of_includeTest hwf₂ hconf hRfree hshape
  · exact exists_sol_not_sol_of_includeTest hwf hconf hRfree hshape'


/-! ## The decision -/

/-- **The negative verdict from the fused search**: the leaf it stopped at is the witness, so the
refutation costs nothing beyond the search that produced it. -/
theorem exists_sol_not_sol_of_includeFind {R₀ : List (Rule sig var)}
    {Γ₀ Γ₂ : CSystem sig var Unit} {hwf : sysWFTest Γ₀ = true}
    {hsub : subtermPropertyTest R₀ = true}
    (hwf₂ : sysWFTest Γ₂ = true) (hconf : Confluent (RuleList.toRules R₀))
    (hRfree : ∀ p ∈ R₀, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem (RuleList.toRules R₀) f)
    (hshape : shapeTest Γ₀ Γ₂ = true)
    (h : includeFind R₀ Γ₀ Γ₂ hwf hsub = false) :
    ∃ θ : Subst sig var var, Sol (RuleList.toRules R₀) (withTestCS (inclN Γ₀ Γ₂) Γ₀) θ ∧
      ¬ Sol (RuleList.toRules R₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂) θ := by
  let _ : Fresh sig var := freshNatAbove (reserved R₀ (withTestCS (inclN Γ₀ Γ₂) Γ₀))
  obtain ⟨x, hgood, hx⟩ := exists_leafGood_of_includeFind R₀ Γ₀ Γ₂ hwf hsub h
  exact exists_sol_not_sol_of_leafGood hwf hwf₂ hconf hRfree hshape
    (minted_not_mem_encoded R₀ (withTestCS (inclN Γ₀ Γ₂) Γ₀)) hgood hx

/-- **And with it the failure of S-equivalence.** -/
theorem not_sEquiv_of_includeFind {R₀ : List (Rule sig var)}
    {Γ₀ Γ₂ : CSystem sig var Unit} {hwf : sysWFTest Γ₀ = true} {hwf₂ : sysWFTest Γ₂ = true}
    {hsub : subtermPropertyTest R₀ = true}
    (hconf : Confluent (RuleList.toRules R₀))
    (hRfree : ∀ p ∈ R₀, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem (RuleList.toRules R₀) f)
    (hshape : shapeTest Γ₀ Γ₂ = true)
    (h : includeFind R₀ Γ₀ Γ₂ hwf hsub = false ∨ includeFind R₀ Γ₂ Γ₀ hwf₂ hsub = false) :
    ¬ SEquiv (RuleList.toRules R₀) Γ₀ Γ₂ := by
  have hshape' : shapeTest Γ₂ Γ₀ = true := decide_eq_true (csShape_eq_of_shapeTest hshape).symm
  refine not_sEquiv_of_exists_sol_not_sol (h.imp ?_ ?_)
  · exact exists_sol_not_sol_of_includeFind hwf₂ hconf hRfree hshape
  · exact exists_sol_not_sol_of_includeFind hwf hconf hRfree hshape'

/-- **S-equivalence, decided**: the inclusion test both ways, each run as the **fused** search —
the leaf test inside the recursion, stopping at the first leaf it fails at (`includeFind`), which
is the same answer as the `List.all` over every leaf (`includeTest_of_includeFind`) at the cost of
the leaves up to the first failure. `true` is S-equivalence, `false` its failure. -/
def decideEquiv (R₀ : List (Rule sig var)) (Γ₀ Γ₂ : CSystem sig var Unit)
    (hwf : sysWFTest Γ₀ = true) (hwf₂ : sysWFTest Γ₂ = true)
    (hsub : subtermPropertyTest R₀ = true) : Bool :=
  includeFind R₀ Γ₀ Γ₂ hwf hsub && includeFind R₀ Γ₂ Γ₀ hwf₂ hsub

/-- **The decision read off `inclFail?`**, which is how the verdict computes it: the two searches
are run once each and the leaf the first failure names is the one reported. Nothing to report
either way is the positive decision. -/
theorem decideEquiv_eq_true_of_inclFail? {R₀ : List (Rule sig var)}
    {Γ₀ Γ₂ : CSystem sig var Unit} {hwf : sysWFTest Γ₀ = true} {hwf₂ : sysWFTest Γ₂ = true}
    {hsub : subtermPropertyTest R₀ = true} (h₁ : inclFail? R₀ Γ₀ Γ₂ hwf hsub = none)
    (h₂ : inclFail? R₀ Γ₂ Γ₀ hwf₂ hsub = none) : decideEquiv R₀ Γ₀ Γ₂ hwf hwf₂ hsub = true := by
  rw [decideEquiv, Bool.and_eq_true]
  exact ⟨includeFind_of_inclFail?_eq_none R₀ Γ₀ Γ₂ hwf hsub h₁,
    includeFind_of_inclFail?_eq_none R₀ Γ₂ Γ₀ hwf₂ hsub h₂⟩

/-- And a leaf reported either way is the negative one. -/
theorem decideEquiv_eq_false_of_inclFail? {R₀ : List (Rule sig var)}
    {Γ₀ Γ₂ : CSystem sig var Unit} {hwf : sysWFTest Γ₀ = true} {hwf₂ : sysWFTest Γ₂ = true}
    {hsub : subtermPropertyTest R₀ = true}
    (h : (inclFail? R₀ Γ₀ Γ₂ hwf hsub).isSome = true ∨
      (inclFail? R₀ Γ₂ Γ₀ hwf₂ hsub).isSome = true) :
    decideEquiv R₀ Γ₀ Γ₂ hwf hwf₂ hsub = false := by
  rw [decideEquiv, Bool.and_eq_false_iff]
  exact h.imp (not_includeFind_of_inclFail?_isSome R₀ Γ₀ Γ₂ hwf hsub)
    (not_includeFind_of_inclFail?_isSome R₀ Γ₂ Γ₀ hwf₂ hsub)

/-- **A positive decision is S-equivalence**, under the chapter's hypotheses on `ℛ` and the two
systems being of the same shape and positive. -/
theorem sEquiv_of_decideEquiv {R₀ : List (Rule sig var)} {Γ₀ Γ₂ : CSystem sig var Unit}
    {hwf : sysWFTest Γ₀ = true} {hwf₂ : sysWFTest Γ₂ = true} {hsub : subtermPropertyTest R₀ = true}
    (hconf : Confluent (RuleList.toRules R₀))
    (hRvar : ∀ (υ : sig.Srt) (l r : Term sig var υ),
      (⟨υ, l, r⟩ : Rule sig var) ∈ RuleList.toRules R₀ → ∀ y : var υ, l ≠ Term.var y)
    (hvars : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    (hshape : shapeTest Γ₀ Γ₂ = true) (hpos₀ : positiveTest Γ₀ = true)
    (hpos₂ : positiveTest Γ₂ = true)
    (h : decideEquiv R₀ Γ₀ Γ₂ hwf hwf₂ hsub = true) :
    SEquiv (RuleList.toRules R₀) Γ₀ Γ₂ := by
  rw [decideEquiv, Bool.and_eq_true] at h
  exact sEquiv_of_includeTest hconf hRvar hvars hshape hpos₀ hpos₂
    (includeTest_of_includeFind R₀ Γ₀ Γ₂ hwf hsub h.1)
    (includeTest_of_includeFind R₀ Γ₂ Γ₀ hwf₂ hsub h.2)

/-- **A negative decision is the failure of S-equivalence**, under the chapter's hypotheses on `ℛ`,
its rules mentioning no symbol free for the theory, and the two systems being of the same shape. -/
theorem not_sEquiv_of_decideEquiv {R₀ : List (Rule sig var)}
    {Γ₀ Γ₂ : CSystem sig var Unit} {hwf : sysWFTest Γ₀ = true} {hwf₂ : sysWFTest Γ₂ = true}
    {hsub : subtermPropertyTest R₀ = true}
    (hconf : Confluent (RuleList.toRules R₀))
    (hRfree : ∀ p ∈ R₀, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem (RuleList.toRules R₀) f)
    (hshape : shapeTest Γ₀ Γ₂ = true)
    (h : decideEquiv R₀ Γ₀ Γ₂ hwf hwf₂ hsub = false) :
    ¬ SEquiv (RuleList.toRules R₀) Γ₀ Γ₂ := by
  rw [decideEquiv, Bool.and_eq_false_iff] at h
  exact not_sEquiv_of_includeFind (hwf := hwf) (hwf₂ := hwf₂) (hsub := hsub) hconf hRfree hshape h

end Tool
