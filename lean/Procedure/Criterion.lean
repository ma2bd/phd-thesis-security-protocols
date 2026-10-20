import Procedure.Progress
import Procedure.KindsInv
import Procedure.Complete
import Procedure.Symbols
import Procedure.TermSize

/-!
# The procedure's criterion (§4.6's first paragraph)

"Les résultats obtenus (propositions 4.12, 4.30 et 4.33) fournissent d'ores et déjà un algorithme de
décision […] consistant à parcourir les systèmes de contraintes accessibles par une dérivation
standard à partir de chaque système initial, et à appliquer le critère du lemme 4.5"
(procedure.tex:7408–7414). This file states that criterion at the systems §4.1–§4.5 work with:

* **if the system has a solution, a standard derivation reaches a resolved one** — Proposition 4.30,
  read at an extended system with the invariants (`exists_resolved_of_cases`);
* **if a standard derivation reaches a resolved one, the system has a solution** — Proposition
  4.5(1) at the system reached (`xSatisfiable_of_resolved'`, whose constants exist because the
  invariants travel, `xSysWF_of_derivation'` and `xKindsOk_of_transStar`), carried back by
  Proposition 4.12 (`XReach.sound`).

The two are not quite converse, and the gap is the thesis': what the construction needs is a
solution, and what the backward half gives is a **weak** one (`XSatBy … true`), the rules being
correct for `▷^E` where they are complete for `▷`.

Both halves are read from an arbitrary system — not from the encoding of an initial one — because
that is what §4.6 needs: the derivations soundness and completeness speak of start from the encoding
with the fresh second-order names (`ofCSystemW`), and the invariant travels from wherever the
derivation starts (`XReach E R Γs Γ`, `xReach_of_derivation'`).
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section Criterion

/-- **The values of the two encodings are the same**, `ofItemW` moving the name a constraint
introduces and not the term it asks for — so the alphabet bound reads at either. -/
theorem xValOccursOp_ofCSystemW {W : ∀ τ : S.Srt, α τ → α τ} {f : S.Op} {Γ : CSystem S α ι}
    (h : xValOccursOp f (ofCSystemW W Γ)) : xValOccursOp f (ofCSystem Γ) := by
  obtain ⟨it, hit, hf⟩ := h
  obtain ⟨jt, hjt, hmem⟩ := List.mem_flatMap.mp hit
  refine ⟨it, List.mem_flatMap.mpr ⟨jt, hjt, ?_⟩, hf⟩
  cases jt with
  | ded x =>
    simp only [ofItemW, List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    -- the value is the same; the name it introduces is not
    obtain ⟨i, hi⟩ := hf
    exact absurd hi Occurs.var_inv
  | pub w t => simpa only [ofItemW] using hmem
  | eq u v => simpa only [ofItemW] using hmem
  | neq u v => simpa only [ofItemW] using hmem

/-! ## The dag of the canonical assignment (`prop:resume`'s second condition)

The thesis reads the witness' size off `σ`: "`|var¹(Σ)λ|_st = |var¹(Σ)σ'|_st ≤ |Σ'|¹_st`"
(procedure.tex:7513–7517), which is the one place it uses the fact that `|Σ|¹_st` counts the records
— the one place anything uses the fact that the size counts the records, confirmed by the thesis'
own proof. That chain is here, bar its last inequality: `|Σ'|¹_st ≤ f(|Σ|¹_st)` is the size bound,
`cor:taille_poly`, which is **not** proved here but is proved — `Procedure/TermRefine.lean` for the
bound along a run of phases and `Procedure/Resume.lean` for the polynomial `resumeBound` read at the
input's own size, which is what `exists_xSatBy_poly` composes with this file's witness half. (This
sentence said the inequality was not proved at all, citing finding 120; that was true when finding
120 was written and stopped being true at finding 170.)

Two things the thesis' chain glosses over, both harmless. The equality `|var¹(Σ)λ|_st =
|var¹(Σ)σ'|_st` is really a `≤`: `λ` is `σ'` with §4.1.1's constants put at the variables `σ'`
leaves alone, so it is the *image* of `σ'`'s dag — no larger, possibly smaller, the constants being
shared. And the variables of `var¹(Σ)` that `σ'` does **not** resolve get a constant each, which
`|Σ'|¹_st` does not count, so the bound carries a `+ card(V)`. -/

section WitnessDag

/-- **A record of `σ` is read off a `solFo` item**, which is what the support of `σ` names. -/
theorem exists_solFo_of_mem_xSolvedFo {Γ : XSystem S α ι} {p : Sigma α}
    (h : p ∈ xSolvedFo Γ) : ∃ t : Val S α ι p.1, XItem.solFo p.2 t ∈ Γ := by
  obtain ⟨it, hit, hs⟩ := List.mem_map.mp h
  cases it with
  | @solFo τ x t =>
    have hp : (⟨τ, x⟩ : Sigma α) = p := by simpa [XItem.solvedFo] using hs
    subst hp
    exact ⟨t, hit⟩
  | _ => exact absurd hs (by simp [XItem.solvedFo])

/-- **Substituting *constants* is a map on the dag**: it adds no vertex, each value it puts in being
a vertex the variable it replaces already was. This is why §4.1.1's construction costs the witness
nothing beyond `σ`'s own dag. -/
theorem subterms_subst_of_atomic {σ : Subst S α α}
    (hatom : ∀ (υ : S.Srt) (y : α υ), (σ υ y).subterms = {(⟨υ, σ υ y⟩ : STerm S α)})
    {τ : S.Srt} (t : Term S α τ) :
    (t.subst σ).subterms
      ⊆ (fun q : STerm S α => (⟨q.1, q.2.subst σ⟩ : STerm S α)) '' t.subterms := by
  classical
  intro q hq
  rcases Term.subterms_subst t σ hq with ⟨p, hp, rfl⟩ | hc
  · exact ⟨p, hp, rfl⟩
  · rw [Set.mem_iUnion₂] at hc
    obtain ⟨y, hy, hc⟩ := hc
    rw [hatom y.1 y.2, Set.mem_singleton_iff] at hc
    subst hc
    refine ⟨⟨y.1, Term.var y.2⟩, Term.var_mem_subterms (Finset.mem_coe.mp hy), ?_⟩
    change (⟨y.1, (Term.var y.2).subst σ⟩ : STerm S α) = ⟨y.1, σ y.1 y.2⟩
    rw [Term.subst_var]

end WitnessDag

section Witness

variable [DecidableEq (Sigma α)] [Kinds S] {E : Rules S α} {Γ : XSystem S α ι}

/-- **At a variable the system resolves, the canonical assignment is the record with the constants
put at the variables it mentions.** This is the `solFo` case of `xSatBy_canonFrom`, read on its
own: the record's own variables are unresolved (`XSigmaOk`), so the assignment is already the
constants there (`isubst_canonFrom`), and the fold passes the record's value through unchanged
because a well-formed `σ` records each variable once. -/
theorem canonFrom_lv_eq_of_mem_solFo (hσ : XSigmaOk Γ) (hc : FreshConsts E Γ)
    {τ : S.Srt} {x : α τ} {t : Val S α ι τ} (hit : XItem.solFo x t ∈ Γ) :
    (canonFrom hc.rc₀ hc.lv₀ Γ).2 τ x = Val.isubst hc.lv₀ t := by
  obtain ⟨Θ, Θ', rfl⟩ := List.append_of_mem hit
  have hnot : (⟨τ, x⟩ : Sigma α) ∉ xSolvedFo Θ' := by
    intro hmem
    obtain ⟨it', hit', hs⟩ := List.mem_map.mp hmem
    obtain ⟨Θ₁, Θ₂, hsplit'⟩ := List.append_of_mem hit'
    exact (hσ.nodup Θ Θ₁ Θ₂ (XItem.solFo x t) it' (by rw [hsplit'])).1 ⟨τ, x⟩ rfl hs
  have hsplit : canonFrom hc.rc₀ hc.lv₀ (Θ ++ XItem.solFo x t :: Θ')
      = canonFrom (canonStep (canonFrom hc.rc₀ hc.lv₀ Θ) (XItem.solFo x t)).1
          (canonStep (canonFrom hc.rc₀ hc.lv₀ Θ) (XItem.solFo x t)).2 Θ' := by
    rw [canonFrom_split]
    rfl
  rw [hsplit, canonFrom_lv_of_not_mem hnot, canonStep_solFo_snd, updSubst_self,
    isubst_canonFrom hσ hc hit (fun _ h => h) (fun a ha => List.mem_append_left _ ha)]

/-- **The dag of an assignment read on a set of variables**, the thesis' `|V λ|_st`. -/
def xLvSt (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (V : Set (Sigma α)) (i : ι) :
    Set (STerm S α) :=
  ⋃ p ∈ V, Term.subterms (lv p.1 p.2 i)

/-- **`prop:resume`'s second condition, bar `prop:terminaison`'s second clause**: the dag of the
canonical assignment on a set of variables is at most the dag of `σ` plus one vertex per variable
the system leaves unresolved. With `xStSol ⊆ xStSys` (`xStSys_eq_union`) this is the thesis'
`|var¹(Σ)λ|_st ≤ |Σ'|¹_st`, read at the size §4.5 actually defines. -/
theorem ncard_xLvSt_canonFrom_le (hσ : XSigmaOk Γ) (hc : FreshConsts E Γ) (i : ι)
    {V : Set (Sigma α)} (hV : V.Finite) :
    (xLvSt (canonFrom hc.rc₀ hc.lv₀ Γ).2 V i).ncard ≤ (xStSol Γ i).ncard + V.ncard := by
  classical
  set cst : Subst S α α := fun υ y => constTerm (hc.arity υ y) (hc.sort υ y) with hcstdef
  have hatom : ∀ (υ : S.Srt) (y : α υ), (cst υ y).subterms = {(⟨υ, cst υ y⟩ : STerm S α)} :=
    fun υ y => subterms_constTerm _ _
  set T : Set (STerm S α) :=
    ((fun q : STerm S α => (⟨q.1, q.2.subst cst⟩ : STerm S α)) '' xStSol Γ i)
      ∪ ((fun p : Sigma α => (⟨p.1, cst p.1 p.2⟩ : STerm S α)) '' V) with hTdef
  have hsub : xLvSt (canonFrom hc.rc₀ hc.lv₀ Γ).2 V i ⊆ T := by
    intro q hq
    obtain ⟨p, hp, hqp⟩ := Set.mem_iUnion₂.mp hq
    by_cases hres : p ∈ xSolvedFo Γ
    · -- a resolved variable: the record, with the constants put at its own variables
      obtain ⟨t, hit⟩ := exists_solFo_of_mem_xSolvedFo hres
      rw [canonFrom_lv_eq_of_mem_solFo hσ hc hit, hc.isubst_lv₀] at hqp
      obtain ⟨w, hw, rfl⟩ := subterms_subst_of_atomic hatom (t i) hqp
      exact Or.inl ⟨w, mem_xStSol_of_mem_subterms
        (mem_xStSol_of_mem_xSolVals (Γ := Γ) (q := (⟨p.1, t⟩ : XVal S α ι)) ⟨p.2, hit⟩ i) hw,
        rfl⟩
    · -- one the system leaves alone: its own constant, one vertex
      rw [canonFrom_lv_of_not_mem hres] at hqp
      rw [FreshConsts.lv₀, hatom p.1 p.2, Set.mem_singleton_iff] at hqp
      exact Or.inr ⟨p, hp, hqp.symm⟩
  have hfin : T.Finite :=
    ((xStSol_finite Γ i).image _).union (hV.image _)
  refine le_trans (Set.ncard_le_ncard hsub hfin) (le_trans (Set.ncard_union_le _ _) ?_)
  exact Nat.add_le_add (Set.ncard_image_le (xStSol_finite Γ i)) (Set.ncard_image_le hV)

end Witness

variable [DecidableEq (Sigma α)]

/-- **The two kinds of variable are disjoint as soon as the values and the introduced variables
are**, which is the form §4.3's invariant bundle carries it in. -/
theorem xKindsOk_of_sep {Γ : XSystem S α ι} (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ) :
    XKindsOk Γ := by
  intro it hit τ X t hded
  refine Or.inl fun hc => hsep _ hc (xBound_subset_xIntro _ (xDed_subset_xBound _ ?_))
  exact List.mem_map.mpr ⟨it, hit, by rw [hded]; rfl⟩

variable [Kinds S] [Finite ι] [Nonempty ι]
  [∀ τ : S.Srt, Infinite (α τ)] {E R : Rules S α} {Γ : XSystem S α ι} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The procedure answers "satisfiable" whenever it should**: from a system the invariants hold of
and a solution, a standard derivation reaches a resolved system. This is Proposition 4.30 with the
data it produces beside the derivation dropped. -/
theorem exists_resolved_of_xSatBy [Subsingleton ι] (i₀ : ι) (hsub : SubtermProperty R)
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hER : ∀ p ∈ E, Conv R p.lhs p.rhs)
    (hconf : Confluent R) (hterm : Terminating R)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hfresh : ∀ Θ : XSystem S α ι, XStdStar R Γ Θ → XRulesFresh R Θ)
    (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ))
    (hinv : XPhaseOk Γ rc) (hpre : XPrioResolved Γ) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) :
    ∃ Λ : XSystem S α ι, XStdStar R Γ Λ ∧ XResolved E R Λ := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨Λ, rc', lv', hrun, hres, -, -, -⟩ :=
    exists_resolved_of_cases i₀ hsub hRE hER hconf hterm hRvar hfresh hcst hinv hpre hrc hsat
  exact ⟨Λ, hrun, hres⟩

/-- **And it answers "satisfiable" only when it should**: a standard derivation that reaches a
resolved system says the system it started from has a weak solution. The invariants the resolved
system's own satisfiability needs — well-formedness, the records being a substitution, the two kinds
of variable disjoint — are not assumed of it but travel along the derivation, so what is asked is
only that the system the derivation **starts** from have them. -/
theorem xSatBy_of_resolved_stdStar [Nonempty S.Srt] (hinf : FreeConstsInfinite E)
    (hRfree : ∀ p ∈ R, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem E f)
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hbase : XReach E R Γ Γ) (hwfs : XSysWF Γ)
    (hnps : XNpsOk Γ) (hvals : XValsOk Γ) (hkinds : XKindsOk Γ) {Λ : XSystem S α ι}
    (hder : XStdStar R Γ Λ) (hres : XResolved E R Λ) :
    ∃ (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      RcOk rc' Γ ∧ XSatBy E R true rc' lv' Γ := by
  have hd : XTransStar R Γ Λ := hder.toTransStar
  have hwfΛ : XSysWF Λ := xSysWF_of_derivation' hwfs hnps hd
  have hσΛ : XSigmaOk Λ := xSigmaOk_of_derivation' hwfs hnps hvals hd
  obtain ⟨rc', lv', hrcΛ, hsatΛ⟩ := (xSatisfiable_iff E R ∅ Λ).mp
    (xSatisfiable_of_resolved' hinf hRfree hwfΛ hσΛ hres (xKindsOk_of_transStar hd hkinds))
  exact ⟨rc', lv', RcOk.mono (xPars_of_derivation' hd) hrcΛ,
    (xReach_of_derivation' hRE hbase hd).sound rc' lv' hrcΛ hsatΛ.weaken⟩

/-- **§4.6's criterion at an intruder constraint system.** A standard derivation from the encoding
of `Σ₀` — the one the completeness construction runs on, with a fresh second-order name at each
constraint (`ofCSystemW`) — that reaches a **resolved** system says `Σ₀` has a solution, in chapter
3's sense. With `exists_resolved_of_initial` the other way round, this is the criterion §4.6 opens
with, read at the systems Theorem 4.1 is about.

The solution is read back at the constraints' own names: what answers `W x ▷? x` in the encoding
answers `x ▷? x` in `Σ₀`, so the recipes are `rc' ∘ W` where the constraints are and the identity at
the parameters, which is what `xSatBy_ofCSystem_of_W` asks and `SysWF.csPars_disjoint` makes
consistent. -/
theorem sol_of_resolved_stdStarW [Nonempty S.Srt] {W : ∀ τ : S.Srt, α τ → α τ}
    {Γ₀ : CSystem S α ι} (hinf : FreeConstsInfinite E)
    (hRfree : ∀ p ∈ R, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem E f)
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hwf : SysWF Γ₀) (hW : WFresh W Γ₀)
    {Λ : XSystem S α ι} (hder : XStdStar R (ofCSystemW W Γ₀) Λ) (hres : XResolved E R Λ) :
    ∃ θ, Sol E Γ₀ θ := by
  classical
  obtain ⟨rc', lv', hrc', hsat'⟩ := xSatBy_of_resolved_stdStar hinf hRfree hRE
    (xReach_ofCSystemW hwf) (xSysWF_ofCSystemW hW hwf) (xNpsOk_ofCSystemW Γ₀)
    (xValsOk_ofCSystemW Γ₀) (xKindsOk_of_sep (sep_ofCSystemW hW hwf)) hder hres
  have hpar' : ∀ p ∈ csPars Γ₀, rc' p.1 p.2 = Term.var p.2 := by
    intro p hp
    exact hrc' p (by rw [xPars_ofCSystemW]; exact hp)
  set rc : Subst S α α :=
    fun τ y => if (⟨τ, y⟩ : Sigma α) ∈ csPars Γ₀ then Term.var y else rc' τ (W τ y) with hrcdef
  have hpar : ∀ p ∈ csPars Γ₀, rc p.1 p.2 = Term.var p.2 := by
    intro p hp
    rw [hrcdef]
    simp only [hp, ite_true]
  refine ⟨rc, sol_of_xSatBy hwf (fun p hp => hpar p (by rwa [xPars_ofCSystem] at hp))
    (xSatBy_ofCSystem_of_W (W := W) (fun τ x hx => ?_) hpar hpar' hsat')⟩
  rw [hrcdef]
  simp only [ite_eq_right (fun hc => absurd hx (hwf.csPars_disjoint _ hc))]

/-- **The criterion, both ways** (§4.6's first paragraph): an initial system has a solution exactly
when a standard derivation from its encoding reaches a **resolved** system. The forward half is
Proposition 4.30 (`exists_resolved_of_initial_renClosure`), the backward one Propositions 4.5(1) and
4.12 (`sol_of_resolved_stdStarW`), and both are read over `renClosure ℛ`, the rules the procedure
actually fires at: §4.1's rules each ask for a *fresh instance* of a rule of `ℛ`, so a derivation
over the closure is the thesis' derivation over `ℛ`.

This is the decision procedure of §4.6's first paragraph, in the only form this development states:
the search space is the systems a standard derivation reaches and the test is resolvedness. That
those systems are **finitely many** up to renaming is `exists_finite_cover_stdStar_renClosureInj`,
which reads the derivation's steps at the closure and the measure and the reservations where they
live — at the finite `ℛ`, the only rule set they can be read at (`not_xResvd_renClosureInj`). -/
theorem sol_iff_exists_resolved [Subsingleton ι] [Nonempty S.Srt] (i₀ : ι)
    {W : ∀ τ : S.Srt, α τ → α τ}
    {Γ₀ : CSystem S α ι} (hinf : FreeConstsInfinite E) (hsub : SubtermProperty R)
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hER : ∀ p ∈ E, Conv R p.lhs p.rhs)
    (hconf : Confluent R) (hterm : Terminating R)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hRfree : ∀ p ∈ R, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem E f)
    (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ)) (hW : WFresh W Γ₀) (hwf : SysWF Γ₀) :
    (∃ θ, Sol E Γ₀ θ) ↔
      ∃ Λ : XSystem S α ι, XStdStar (renClosure R) (ofCSystemW W Γ₀) Λ ∧
        XResolved E (renClosure R) Λ := by
  have : Fintype ι := Fintype.ofFinite ι
  constructor
  · rintro ⟨θ, hsol⟩
    obtain ⟨Λ, rc', lv', hrun, hres, -, -⟩ :=
      exists_resolved_of_initial_renClosure i₀ hsub hRE hER hconf hterm hRvar hcst hW hwf hsol
    exact ⟨Λ, hrun, hres⟩
  · rintro ⟨Λ, hrun, hres⟩
    exact sol_of_resolved_stdStarW hinf
      (fun p hp f hf => by
        obtain ⟨q, hq, hfq⟩ := occurs_of_mem_renClosure hp hf
        exact hRfree q hq f hfq)
      (conv_of_mem_renClosure hRE) hwf hW hrun hres

/-- **The same criterion over the closure the thesis means** — the one whose copies identify none
of a rule's variables, which is the rule set the *enumerators* produce steps over. Both halves
restrict to it: the forward one because the freshness convention holds there
(`exists_resolved_of_initial_renClosureInj`), the backward one because every condition on the rules
does. This is therefore the statement an executable procedure is to be judged against: its
soundness says the right-hand side, and its completeness would say the left. -/
theorem sol_iff_exists_resolved_renClosureInj [Subsingleton ι] [Nonempty S.Srt] (i₀ : ι)
    {W : ∀ τ : S.Srt, α τ → α τ}
    {Γ₀ : CSystem S α ι} (hinf : FreeConstsInfinite E) (hsub : SubtermProperty R)
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hER : ∀ p ∈ E, Conv R p.lhs p.rhs)
    (hconf : Confluent R) (hterm : Terminating R)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hRfree : ∀ p ∈ R, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem E f)
    (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ)) (hW : WFresh W Γ₀) (hwf : SysWF Γ₀) :
    (∃ θ, Sol E Γ₀ θ) ↔
      ∃ Λ : XSystem S α ι, XStdStar (renClosureInj R) (ofCSystemW W Γ₀) Λ ∧
        XResolved E (renClosureInj R) Λ := by
  have : Fintype ι := Fintype.ofFinite ι
  constructor
  · rintro ⟨θ, hsol⟩
    obtain ⟨Λ, rc', lv', hrun, hres, -, -⟩ :=
      exists_resolved_of_initial_renClosureInj i₀ hsub hRE hER hconf hterm hRvar hcst hW hwf hsol
    exact ⟨Λ, hrun, hres⟩
  · rintro ⟨Λ, hrun, hres⟩
    exact sol_of_resolved_stdStarW hinf
      (fun p hp f hf => by
        obtain ⟨q, hq, hfq⟩ := occurs_of_mem_renClosureInj hp hf
        exact hRfree q hq f hfq)
      (conv_of_mem_renClosureInj hRE) hwf hW hrun hres

/-- **`prop:resume`'s first clause, bar `prop:terminaison`'s second clause.** An initial system
that has a solution has one whose **assignment**

* uses only symbols the system or the rewrite rules have, together with public constants — the ones
  §4.1.1's construction invents for the variables the derivation leaves unconstrained, which are
  moreover free in `E` (`FreshConsts.back_free`); this is the clause's third condition, read at the
  assignment because at the recipes it is false;
* has a **dag no larger than that of the system the derivation reaches**, plus one vertex per
  variable read — which is the clause's second condition as far as the thesis' own chain
  `|var¹(Σ)λ|_st = |var¹(Σ)σ'|_st ≤ |Σ'|¹_st ≤ f(|Σ|¹_st)` (procedure.tex:7513–7517) carries it. The
  first two steps are `ncard_xLvSt_canonFrom_le` and `xStSol_subset_xStSys`, read at the size §4.5
  actually defines (and this is the one place the thesis *uses* the fact that `|Σ|¹_st` counts the
  records). The last step is `prop:terminaison`'s second clause, which is proved apart from this
  statement — along a run of phases in `Procedure/TermRefine.lean`, and as a polynomial in the
  input's own size in `Procedure/Resume.lean` — so what this returns is the system reached, which
  the caller composes with the bound. -/
theorem exists_xSatBy_small_of_derivation [Subsingleton ι] [Nonempty S.Srt] {R' : Rules S α}
    {W : ∀ τ : S.Srt, α τ → α τ} {Γ₀ : CSystem S α ι} {Λ : XSystem S α ι}
    (hinf : FreeConstsInfinite E) (hclo : R' ⊆ renClosure R)
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs)
    (hRfree : ∀ p ∈ R, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem E f)
    (hW : WFresh W Γ₀) (hwf : SysWF Γ₀)
    (hder : XStdStar R' (ofCSystemW W Γ₀) Λ) (hres : XResolved E R' Λ) :
    ∃ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ),
      RcOk rc (ofCSystem Γ₀) ∧ XSatBy E R' true rc lv (ofCSystem Γ₀) ∧
      (∀ f : S.Op, (∃ (τ : S.Srt) (x : α τ) (i : ι), Occurs f (lv τ x i)) →
        xValOccursOp f (ofCSystem Γ₀) ∨
        (∃ rule ∈ R, Occurs f rule.lhs ∨ Occurs f rule.rhs) ∨
        (Kinds.Pub f ∧ S.arity f = 0)) ∧
      ∀ V : Set (Sigma α), V.Finite → ∀ i : ι,
        (xLvSt lv V i).ncard ≤ (xStSys Λ i).ncard + V.ncard := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hRfree' : ∀ p ∈ R', ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem E f := by
    intro p hp f hf
    obtain ⟨q, hq, hfq⟩ := occurs_of_mem_renClosure (hclo hp) hf
    exact hRfree q hq f hfq
  -- the invariants travel, so §4.1.1's construction applies at the system reached
  have hd : XTransStar R' (ofCSystemW W Γ₀) Λ := hder.toTransStar
  have hwfΛ : XSysWF Λ := xSysWF_of_derivation' (xSysWF_ofCSystemW hW hwf)
    (xNpsOk_ofCSystemW Γ₀) hd
  have hσΛ : XSigmaOk Λ := xSigmaOk_of_derivation' (xSysWF_ofCSystemW hW hwf)
    (xNpsOk_ofCSystemW Γ₀) (xValsOk_ofCSystemW Γ₀) hd
  have hkindsΛ : XKindsOk Λ :=
    xKindsOk_of_transStar hd (xKindsOk_of_sep (sep_ofCSystemW hW hwf))
  obtain ⟨hc⟩ := exists_freshConsts hinf hwfΛ hres.pre hkindsΛ
  obtain ⟨hrcΛ, hsatΛ⟩ := xSatBy_canonFrom hRfree' hwfΛ hσΛ hres hc
  -- the canonical assignment's symbols: the system's values' and the construction's constants
  have hsym : ∀ f : S.Op,
      (∃ (τ : S.Srt) (x : α τ) (i : ι),
        Occurs f ((canonFrom hc.rc₀ hc.lv₀ Λ).2 τ x i)) →
      xValOccursOp f (ofCSystem Γ₀) ∨
        (∃ rule ∈ R, Occurs f rule.lhs ∨ Occurs f rule.rhs) ∨
        (Kinds.Pub f ∧ S.arity f = 0) := by
    intro f hf
    rcases occurs_canonFrom_lv hf with ⟨υ, y, j, h'⟩ | h'
    · obtain rfl := eq_c_of_occurs_lv₀ hc h'
      exact Or.inr (Or.inr ⟨hc.pub υ y, hc.arity υ y⟩)
    · rcases xOpsFrom_of_derivation hd h' with h'' | ⟨rule, hrule, hfr⟩
      · exact Or.inl (xValOccursOp_ofCSystemW h'')
      · obtain ⟨q, hq, hfq⟩ := occurs_of_mem_renClosure (hclo hrule) hfr
        exact Or.inr (Or.inl ⟨q, hq, hfq⟩)
  -- and the solution read back at the constraints' own names
  have hpar' : ∀ p ∈ csPars Γ₀, (canonFrom hc.rc₀ hc.lv₀ Λ).1 p.1 p.2 = Term.var p.2 := by
    intro p hp
    exact RcOk.mono (xPars_of_derivation' hd) hrcΛ p (by rw [xPars_ofCSystemW]; exact hp)
  set rc : Subst S α α := fun τ y =>
    if (⟨τ, y⟩ : Sigma α) ∈ csPars Γ₀ then Term.var y
    else (canonFrom hc.rc₀ hc.lv₀ Λ).1 τ (W τ y) with hrcdef
  have hpar : ∀ p ∈ csPars Γ₀, rc p.1 p.2 = Term.var p.2 := by
    intro p hp
    rw [hrcdef]
    simp only [hp, ite_true]
  refine ⟨rc, (canonFrom hc.rc₀ hc.lv₀ Λ).2,
    fun p hp => hpar p (by rwa [xPars_ofCSystem] at hp), ?_, hsym,
    fun V hV i => le_trans (ncard_xLvSt_canonFrom_le hσΛ hc i hV)
      (Nat.add_le_add_right (Set.ncard_le_ncard (xStSol_subset_xStSys Λ i)
        (xStSys_finite Λ i)) _)⟩
  refine xSatBy_ofCSystem_of_W (W := W) (fun τ x hx => ?_) hpar hpar' ?_
  · rw [hrcdef]
    simp only [ite_eq_right (fun hc' => absurd hx (hwf.csPars_disjoint _ hc'))]
  · exact ((xReach_of_derivation' (fun p hp => conv_of_mem_renClosure hRE p (hclo hp))
      (xReach_ofCSystemW hwf) hd).sound _ _ hrcΛ hsatΛ.weaken)

/-- **`prop:resume`'s first clause, bar `prop:terminaison`'s second clause.** An initial system
that has a solution has one whose **assignment**

* uses only symbols the system or the rewrite rules have, together with public constants — the ones
  §4.1.1's construction invents for the variables the derivation leaves unconstrained, which are
  moreover free in `E` (`FreshConsts.back_free`); this is the clause's third condition, read at the
  assignment because at the recipes it is false;
* has a **dag no larger than that of the system the derivation reaches**, plus one vertex per
  variable read — which is the clause's second condition as far as the thesis' own chain
  `|var¹(Σ)λ|_st = |var¹(Σ)σ'|_st ≤ |Σ'|¹_st ≤ f(|Σ|¹_st)` (procedure.tex:7513–7517) carries it. The
  first two steps are `ncard_xLvSt_canonFrom_le` and `xStSol_subset_xStSys`, read at the size §4.5
  actually defines (and this is the one place the thesis *uses* the fact that `|Σ|¹_st` counts the
  records). The last step is `prop:terminaison`'s second clause, which is why the system reached is
  returned rather than the bound evaluated — `Procedure/Resume.lean` evaluates it. -/
theorem exists_xSatBy_small [Subsingleton ι] [Nonempty S.Srt] (i₀ : ι)
    {W : ∀ τ : S.Srt, α τ → α τ} {Γ₀ : CSystem S α ι} {θ : Subst S α α}
    (hinf : FreeConstsInfinite E) (hsub : SubtermProperty R)
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hER : ∀ p ∈ E, Conv R p.lhs p.rhs)
    (hconf : Confluent R) (hterm : Terminating R)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hRfree : ∀ p ∈ R, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem E f)
    (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ)) (hW : WFresh W Γ₀) (hwf : SysWF Γ₀)
    (hsol : Sol E Γ₀ θ) :
    ∃ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (Λ : XSystem S α ι),
      RcOk rc (ofCSystem Γ₀) ∧ XSatBy E (renClosure R) true rc lv (ofCSystem Γ₀) ∧
      (∀ f : S.Op, (∃ (τ : S.Srt) (x : α τ) (i : ι), Occurs f (lv τ x i)) →
        xValOccursOp f (ofCSystem Γ₀) ∨
        (∃ rule ∈ R, Occurs f rule.lhs ∨ Occurs f rule.rhs) ∨
        (Kinds.Pub f ∧ S.arity f = 0)) ∧
      XStdStar (renClosure R) (ofCSystemW W Γ₀) Λ ∧
      ∀ V : Set (Sigma α), V.Finite → ∀ i : ι,
        (xLvSt lv V i).ncard ≤ (xStSys Λ i).ncard + V.ncard := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨Λ, -, -, hder, hres, -, -⟩ :=
    exists_resolved_of_initial_renClosure i₀ hsub hRE hER hconf hterm hRvar hcst hW hwf hsol
  obtain ⟨rc, lv, hrc, hsat, hsym, hsize⟩ :=
    exists_xSatBy_small_of_derivation hinf subset_rfl hRE hRfree hW hwf hder hres
  exact ⟨rc, lv, Λ, hrc, hsat, hsym, hder, hsize⟩

/-- **The same at the injective closure**, which is the rule set §4.5's statements read a step's
rule in — so this is the half of `prop:resume`'s first clause that composes with the size bound
(`Procedure/Resume.lean`). The construction is the one above, read at a derivation of
`exists_resolved_of_initial_renClosureInj` instead. -/
theorem exists_xSatBy_small_renClosureInj [Subsingleton ι] [Nonempty S.Srt] (i₀ : ι)
    {W : ∀ τ : S.Srt, α τ → α τ} {Γ₀ : CSystem S α ι} {θ : Subst S α α}
    (hinf : FreeConstsInfinite E) (hsub : SubtermProperty R)
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hER : ∀ p ∈ E, Conv R p.lhs p.rhs)
    (hconf : Confluent R) (hterm : Terminating R)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hRfree : ∀ p ∈ R, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem E f)
    (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ)) (hW : WFresh W Γ₀) (hwf : SysWF Γ₀)
    (hsol : Sol E Γ₀ θ) :
    ∃ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (Λ : XSystem S α ι),
      RcOk rc (ofCSystem Γ₀) ∧ XSatBy E (renClosureInj R) true rc lv (ofCSystem Γ₀) ∧
      (∀ f : S.Op, (∃ (τ : S.Srt) (x : α τ) (i : ι), Occurs f (lv τ x i)) →
        xValOccursOp f (ofCSystem Γ₀) ∨
        (∃ rule ∈ R, Occurs f rule.lhs ∨ Occurs f rule.rhs) ∨
        (Kinds.Pub f ∧ S.arity f = 0)) ∧
      XStdStar (renClosureInj R) (ofCSystemW W Γ₀) Λ ∧
      ∀ V : Set (Sigma α), V.Finite → ∀ i : ι,
        (xLvSt lv V i).ncard ≤ (xStSys Λ i).ncard + V.ncard := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨Λ, -, -, hder, hres, -, -⟩ :=
    exists_resolved_of_initial_renClosureInj i₀ hsub hRE hER hconf hterm hRvar hcst hW hwf hsol
  obtain ⟨rc, lv, hrc, hsat, hsym, hsize⟩ :=
    exists_xSatBy_small_of_derivation hinf renClosureInj_subset_renClosure hRE hRfree hW hwf
      hder hres
  exact ⟨rc, lv, Λ, hrc, hsat, hsym, hder, hsize⟩

/-- **The alphabet half on its own**, which is how `prop:resume`'s third condition reads without
the size bookkeeping. -/
theorem exists_xSatBy_symbols [Subsingleton ι] [Nonempty S.Srt] (i₀ : ι)
    {W : ∀ τ : S.Srt, α τ → α τ} {Γ₀ : CSystem S α ι} {θ : Subst S α α}
    (hinf : FreeConstsInfinite E) (hsub : SubtermProperty R)
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hER : ∀ p ∈ E, Conv R p.lhs p.rhs)
    (hconf : Confluent R) (hterm : Terminating R)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hRfree : ∀ p ∈ R, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem E f)
    (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ)) (hW : WFresh W Γ₀) (hwf : SysWF Γ₀)
    (hsol : Sol E Γ₀ θ) :
    ∃ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ),
      RcOk rc (ofCSystem Γ₀) ∧ XSatBy E (renClosure R) true rc lv (ofCSystem Γ₀) ∧
      ∀ f : S.Op, (∃ (τ : S.Srt) (x : α τ) (i : ι), Occurs f (lv τ x i)) →
        xValOccursOp f (ofCSystem Γ₀) ∨
        (∃ rule ∈ R, Occurs f rule.lhs ∨ Occurs f rule.rhs) ∨
        (Kinds.Pub f ∧ S.arity f = 0) := by
  obtain ⟨rc, lv, -, hrc, hsat, hsym, -, -⟩ :=
    exists_xSatBy_small i₀ hinf hsub hRE hER hconf hterm hRvar hRfree hcst hW hwf hsol
  exact ⟨rc, lv, hrc, hsat, hsym⟩

end Criterion

/-! ## What §4.5 cannot be read over

§4.1's rules each ask for a "règle fraîche issue de `ℛ`" — pick a rule of `ℛ` and rename its
variables fresh for the system — which asks nothing of `ℛ` but finiteness. `renClosureInj ℛ` is this
development's presentation of that renaming: the rule set a step's membership premise is read in, so
that the convention is a theorem rather than a hypothesis that a fixed finite rule set makes false.
It is a presentation of the per-step renaming, not a claim about `ℛ`.

So §4.5's **own** rule set — the finite `ℛ` its measure and its reservations are about — is a
different parameter, and this development has only one (`PLAN-CH4.md`'s finding 144). Five of the
seven components do not notice, reading `ℛ` only through `Normal ℛ` and through the *closed*
subterms of its rules, both of which a renaming fixes. Two do: `nmatch` counts the pairs `(t, l')`
with `l'` a proper subterm of a rule's left-hand side (`xNmatchSet`), a set the closure makes
infinite — `xNmatchSet_finite` asks `R.Finite` for that reason — and `qadd` quantifies over the
rules and their decompositions. And `XResvd`'s rule clause is not merely infinite there but
**unsatisfiable**, which is what the theorem below says.

The repair is a decoupling, and it is done: `XTermPhase`, `XStdTermPhase` and `XTermPhaseStar`
take the step's rule set and the measure's separately, the two components are transferred across
the renaming (`Procedure/TermPrinc.lean`'s `_renClosureInj` variants), and the branching covers
are re-derived with the datum over `ℛ` and the copy's renaming absorbed
(`Procedure/ClosureCover.lean`). The theorem below is what fixes which rule set the reservations
are read at.
-/

section Reserved

variable [DecidableEq (Sigma α)] {R : Rules S α}

/-- **Over the closure, §4.5's reservation is unsatisfiable.** Stated at the simplest witness: a
rule whose left-hand side has exactly one variable — `f(y) → …`, which is as ordinary a rule as
there is — and a system with any variable of that variable's sort. The injective renaming carrying
`y` to that variable is a renaming of the rule, hence a rule of the closure, and its left-hand side
holds the system's variable.

The hypothesis on `l` is there only to make `InjOnVars` free; with more variables the same renaming
works for all but finitely many choices of `x`. Nothing here is special to `renClosureInj`: the
coarser `renClosure` contains it (`renClosureInj_subset_renClosure`).

This is not an objection to the chapter. It is what fixes **which** rule set §4.5's reservations are
read at: the finite `ℛ`, as the thesis has them, and not the presentation of §4.1's per-step
renaming a step's membership premise uses. -/
theorem not_xResvd_renClosureInj {Z : (q : Sigma (Hole S α)) → α q.1} {Γ : XSystem S α ι}
    {τ υ : S.Srt} {l r : Term S α τ} {y x : α υ} (hR : (⟨τ, l, r⟩ : Rule S α) ∈ R)
    (hone : l.varFinset = {⟨υ, y⟩}) (hxΓ : (⟨υ, x⟩ : Sigma α) ∈ xVars Γ) :
    ¬ XResvd (renClosureInj R) Z Γ := by
  have hren : IsRen (substUpd (Term.idSubst (S := S) (α := α)) y (Term.var x)) :=
    isRen_substUpd isRen_idSubst y x
  have hinj : InjOnVars (substUpd (Term.idSubst (S := S) (α := α)) y (Term.var x)) l := by
    intro ν z w hz hw _
    rw [hone, Finset.mem_singleton] at hz hw
    simpa using hz.trans hw.symm
  have hmem : (⟨τ, l.subst (substUpd Term.idSubst y (Term.var x)),
      r.subst (substUpd Term.idSubst y (Term.var x))⟩ : Rule S α) ∈ renClosureInj R :=
    mem_renClosureInj_subst (subset_renClosureInj hR) hren hinj
  refine fun h => h.rules _ hmem ⟨υ, x⟩ (Finset.mem_union_left _ ?_) hxΓ
  rw [Term.varFinset_subst]
  refine Finset.mem_biUnion.mpr ⟨⟨υ, y⟩, by rw [hone]; exact Finset.mem_singleton_self _, ?_⟩
  rw [substUpd_self]
  simp

end Reserved

end Procedure
