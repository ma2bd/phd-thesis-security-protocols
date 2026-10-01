import Procedure.Fail
import Procedure.PreTerm

/-!
# The pre-resolution phase of a standard derivation

§4.1.3's termination (`Procedure/PreTerm.lean`) says the pre-resolution rules cannot run forever;
§4.4's three lemmas (`comp_coalesce`, `comp_imitate`, `comp_project`) say each of them keeps a
solution and does not raise the measure; and Lemma 4.8 (`xPreResolved_iff`) says a system no rule
applies to is pre-resolved. Put together: **a satisfied system reaches a pre-resolved one by a run
of the pre-resolution rules, keeping a solution and without raising the measure** — which is the
second half of every phase of a standard derivation, and what `lem:comp_prio` adds to the main rule
it opens with.

The per-step input is left as a hypothesis, as `exists_resolved_of_phase` leaves the phase: an
invariant `Inv` the step must carry, which is where the three lemmas' remaining conditions (the
system's well-formedness, the records' finiteness, the levels) will go once they are known to be
preserved. What this file contributes is the induction, on §4.1.3's measure rather than on `>_c` —
the pre-resolution rules do not lower `>_c`, which is exactly why the thesis measures them
separately.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section WellFormed

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **An equation's free variables are parameters or constraint variables**, which is one of the
conditions `Coalesce`'s lemma asks of the system: well-formedness says the equation's two recipes
are legal where it stands, its own bound variables excepted, and legality is exactly this. So the
condition is not an extra invariant to carry — the companion fact for the environment rules is
`varFinset_subset_of_mem_xFactsStrat`. -/
theorem mem_pars_or_ded_of_mem_eqn {Γ : XSystem S α ι} (hwf : XSysWF Γ) {Zs : List (Sigma α)}
    {υ : S.Srt} {A B : Term S α υ} (hit : (XItem.eqn Zs A B : XItem S α ι) ∈ Γ) {p : Sigma α}
    (hp : p ∈ A.varFinset ∪ B.varFinset) (hZ : p ∉ Zs) : p ∈ xPars Γ ∨ p ∈ xDed Γ := by
  obtain ⟨Θ, Θ', hdec⟩ := List.append_of_mem hit
  obtain ⟨-, -, hr⟩ := hwf.at_pos hdec
  have hmem : p ∈ xPars Θ ∪ xDed Θ ∪ {q : Sigma α | q ∈ Zs} := by
    rcases Finset.mem_union.mp hp with h | h
    · exact hr.1.2 (Finset.mem_coe.mpr h)
    · exact hr.2.2 (Finset.mem_coe.mpr h)
  rcases hmem with hmem | hmem
  · rcases hmem with hmem | hmem
    · exact Or.inl (by rw [hdec, xPars_append]; exact Or.inl hmem)
    · exact Or.inr (by rw [hdec, xDed_append]; exact Or.inl hmem)
  · exact absurd hmem hZ

end WellFormed

section Shape

variable [Kinds S] [DecidableEq (Sigma α)] [Nonempty ι] [Subsingleton ι]

/-- **Why a system fails to be pre-resolved**, in the shape the rules read: either a constraint
asks for an application, or two constraints ask for the same variable. This is Lemma 4.8's hard
half (`xVarRhs_of_not_xStep`, `xDisj_of_not_xStep`) read forwards — there the conclusion was that
some rule applies, here it is the data the rule applies to, because the rule the *solution* dictates
is not the one the syntax offers. -/
theorem exists_dec_of_not_preResolved {Γ : XSystem S α ι} (hwf : XSysWF Γ)
    (hres : ¬ XPreResolved Γ) :
    (∃ (Γ₁ Γ₂ : XSystem S α ι) (τ : S.Srt) (X : α τ) (f : S.Op) (hf : S.resSort f = τ)
      (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)),
        Γ = Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) ∨
      ∃ (Γ₁ Γ₂ Γ₃ : XSystem S α ι) (τ : S.Srt) (X₁ X₂ : α τ) (t : Val S α ι τ),
        Γ = Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) ∧
          (⟨τ, X₁⟩ : Sigma α) ≠ ⟨τ, X₂⟩ := by
  classical
  by_cases hvar : ∀ it ∈ Γ, XItem.VarRhs it
  · -- every constraint asks for a variable, so it is the disjointness that fails
    refine Or.inr ?_
    obtain ⟨Γ₁, Γ₂, Γ₃, it, it', hdec, hdisj⟩ : ∃ (Γ₁ Γ₂ Γ₃ : XSystem S α ι) (it it' : XItem S α ι),
        Γ = Γ₁ ++ it :: (Γ₂ ++ it' :: Γ₃) ∧ ¬ Disjoint (XItem.covered it) (XItem.covered it') := by
      by_contra hc
      refine hres ⟨hvar, fun Γ₁ Γ₂ Γ₃ it it' hdec => ?_⟩
      by_contra hd
      exact hc ⟨Γ₁, Γ₂, Γ₃, it, it', hdec, hd⟩
    have hmem : it ∈ Γ := by
      rw [hdec]
      exact List.mem_append_right _ (List.mem_cons_self ..)
    have hmem' : it' ∈ Γ := by
      rw [hdec]
      exact List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..)))
    obtain ⟨p, hp, hp'⟩ := Set.not_disjoint_iff.mp hdisj
    -- a covered variable makes both items constraints, and on the same variable
    cases it with
    | ded X₁ t₁ =>
      cases it' with
      | ded X₂ t₂ =>
        obtain ⟨x₁, rfl⟩ := hvar _ hmem
        obtain ⟨x₂, rfl⟩ := hvar _ hmem'
        have hx₁ : p = (⟨_, x₁⟩ : Sigma α) := by
          simp only [XItem.covered, Val.vars, Set.mem_iUnion, Term.varFinset_var,
            Finset.coe_singleton, Set.mem_singleton_iff, exists_const] at hp
          exact hp
        have hx₂ : p = (⟨_, x₂⟩ : Sigma α) := by
          simp only [XItem.covered, Val.vars, Set.mem_iUnion, Term.varFinset_var,
            Finset.coe_singleton, Set.mem_singleton_iff, exists_const] at hp'
          exact hp'
        obtain ⟨rfl, hxv⟩ := Sigma.mk.injEq .. ▸ hx₁.symm.trans hx₂
        obtain rfl : x₁ = x₂ := by simpa using hxv
        exact ⟨Γ₁, Γ₂, Γ₃, _, X₁, X₂, _, hdec, fun hc =>
          hwf.bound_ne hdec (p := ⟨_, X₁⟩) rfl (by rw [XItem.bound, ← hc])⟩
      | _ => simp [XItem.covered] at hp'
    | _ => simp [XItem.covered] at hp
  · -- some constraint asks for an application
    refine Or.inl ?_
    obtain ⟨it, hit, hnv⟩ : ∃ it ∈ Γ, ¬ XItem.VarRhs it := by
      by_contra hc
      exact hvar fun it hit => not_not.mp fun hn => hc ⟨it, hit, hn⟩
    obtain ⟨Γ₁, Γ₂, rfl⟩ := List.append_of_mem hit
    cases it with
    | ded X t =>
      cases ht : t (Classical.arbitrary ι) with
      | var x =>
        exact absurd ⟨x, funext fun i => by
          rw [Subsingleton.elim i (Classical.arbitrary ι), ht]⟩ hnv
      | app f hf us =>
        refine ⟨Γ₁, Γ₂, _, X, f, hf, fun i _ => us i, ?_⟩
        have hshape : t = fun j => Term.app f hf fun i => (fun _ : ι => us i) j := by
          funext j
          rw [Subsingleton.elim j (Classical.arbitrary ι), ht]
        rw [hshape]
    | _ => exact absurd trivial hnv

end Shape

section Below

variable [Subsingleton ι] {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The bound travels along a step's `nps` transfer.** Lemma 4.15(i) says a pre-resolution step
leaves not pre-resolved only *instances* of what was not pre-resolved before, so a bound on the old
values bounds the new ones — the step's unifier costing nothing, the assignment absorbing it. -/
theorem isProperSubterm_isubst_of_valsIn (i₀ : ι) {μ : Subst S α α} {τ₀ : S.Srt}
    {w : Val S α ι τ₀} {T T' : Set (XVal S α ι)} (hlv : compFo μ lv = lv)
    (h : ValsIn T (valImg μ T'))
    (hbound : ∀ q ∈ T', IsProperSubterm (Val.isubst lv q.2 i₀) (w i₀)) :
    ∀ q ∈ T, IsProperSubterm (Val.isubst lv q.2 i₀) (w i₀) := by
  intro q hq
  obtain ⟨t, ht, i', hmem⟩ := h q hq i₀
  obtain ⟨p, hp, rfl⟩ := ht
  rw [Subsingleton.elim i' i₀] at hmem
  -- the new value is a node of the old one's image, which the assignment reads as the old one
  have hsub := SubOrSelf.subst (subOrSelf_of_mem_subterms hmem) (fun υ y => lv υ y i₀)
  have hval : Val.isubst lv (Val.isubst (diag μ) p.2) i₀ = Val.isubst lv p.2 i₀ := by
    rw [isubst_diag, hlv]
  rw [show (Val.isubst (diag μ) p.2 i₀).subst (fun υ y => lv υ y i₀)
      = Val.isubst lv (Val.isubst (diag μ) p.2) i₀ from rfl, hval] at hsub
  exact IsProperSubterm.of_subOrSelf hsub (hbound p hp)

end Below

section BelowEmpty

variable [Kinds S] [DecidableEq (Sigma α)] {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **And so does the emptiness of the sets below it**: the inequality of the third component is
pointwise, so a set that was empty stays empty — which is how the thesis' `Rfun* ⊆ Rfun*` is read
here (finding 64). -/
theorem rSet_eq_empty_of_rFun_le {Γ Δ : XSystem S α ι} {rc' : Subst S α α}
    (hfin : RFinite Γ rc lv) (hfin' : RFinite Δ rc' lv) (hle : rFun Δ rc' lv ≤ rFun Γ rc lv)
    {ν : S.Srt} {u : Val S α ι ν} (h : rSet Γ rc lv u = ∅) : rSet Δ rc' lv u = ∅ := by
  have hcard : rFun Δ rc' lv ⟨ν, u⟩ ≤ rFun Γ rc lv ⟨ν, u⟩ := Finsupp.le_def.mp hle ⟨ν, u⟩
  rw [rFun_apply Δ hfin', rFun_apply Γ hfin, h] at hcard
  simp only [Set.ncard_empty, Nat.le_zero] at hcard
  exact (Set.ncard_eq_zero (hfin'.sets ⟨ν, u⟩)).mp hcard

end BelowEmpty

section Coalesced

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  {E R : Rules S α} {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **And two constraints asking for one value are settled by `Coalesce`**: the recipe that needs
more parameters is replaced by the other, which the equations the system already has identify it
with. The semantic condition is `hempty` — no quadruple is missing an equation — and it is where
this reading is coarser than the thesis', whose `Rfun(λ,Σ,t) = ∅` is asked only of the subterms of
one value. -/
theorem exists_pre_step_of_same (i₀ : ι) {Γ Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ}
    {t : Val S α ι τ} (hdec : Γ = Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))
    (hne : (⟨τ, X₁⟩ : Sigma α) ≠ ⟨τ, X₂⟩)
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (hrc : RcOk rc Γ) (htot : XTotStratSys Γ)
    (htoteqn : XTotStratEqns Γ)
    (hwfrc : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → SoAvoids rc Zs)
    {P : SVal S α ι → Prop}
    (hPclosed : ∀ (υ : S.Srt) (f : S.Op) (hf : S.resSort f = υ)
      (us : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)),
      P ⟨υ, fun j => Term.app f hf fun i => us i j⟩ → ∀ i, P ⟨S.argSort f i, us i⟩)
    (hempty : ∀ q : SVal S α ι, P q → rSet Γ rc lv q.2 = ∅)
    (hPt : P ⟨τ, Val.isubst lv t⟩)
    (hsat : XSatBy E R false rc lv Γ) :
    ∃ (Δ : XSystem S α ι) (rc' : Subst S α α), XStep Γ (some Δ) ∧ RcOk rc' Δ ∧
      XSatBy E R false rc' lv Δ ∧ MeasLe R (measOf R rc' lv Δ) (measOf R rc lv Γ) ∧
      rFun Δ rc' lv ≤ rFun Γ rc lv ∧
      ∃ μ : Subst S α α, ValsIn (xNps Δ) (valImg μ (xNps Γ)) ∧ compFo μ lv = lv := by
  subst hdec
  have hstep : XStep (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))
      (some (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)))) := .coalesce hne
  have htot' := xTotStratSys_of_step hwf (xSysWF_of_step hwf hstep) hstrat hstep htot
  have hveqn : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) →
      ∀ p ∈ A.varFinset ∪ B.varFinset, p ∉ Zs →
        p ∈ xPars (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) ∨
          p ∈ xDed (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) :=
    fun _ _ _ _ hit p hp hZ => mem_pars_or_ded_of_mem_eqn hwf hit hp hZ
  obtain ⟨-, rc', hrc', hsat', hle, hr⟩ := comp_coalesce rfl hne hwf hstrat hrc htot htoteqn
    hwfrc hveqn havoid hPclosed hempty hPt
    (fun _ hq => varFinset_subset_of_mem_xFactsStrat hwf hq) (rFinite_all i₀ _ rc lv)
    (fun rc'' => rFinite_all i₀ _ rc'' lv) htot' (xLevelsOk_coalesce hwf) hsat
  refine ⟨_, rc', hstep, hrc', hsat', hle, hr, Term.idSubst, ?_, compFo_id lv⟩
  rw [valImg_id]
  exact ValsIn.of_subset xNps_coalesce

end Coalesced

section Dispatch

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **A constraint whose right-hand side is an application is settled by `Imitate` or `Project`**,
and which of the two is read off the solution (`xDed_ded_cases`): the constraint's derivation either
reads a rule of the frame, and then `Project` unifies the constraint's value with the rule's; or it
applies the symbol to recipes deriving the arguments' values, and then `Imitate` hands those recipes
to fresh variables. `Fail` is the third possibility, which `comp_fail` excludes, so nothing else can
happen. The assignment of recipes moves only in the second case, and only at the fresh variables —
which is why the measure is read at the old one through `measOf_congr_rc`. -/
theorem exists_pre_step_of_app (i₀ : ι) {Γ Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hdec : Γ = Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (htot : XTotStratSys Γ) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ) :
    ∃ (Δ : XSystem S α ι) (rc' : Subst S α α), XStep Γ (some Δ) ∧ RcOk rc' Δ ∧
      XSatBy E R false rc' lv Δ ∧ MeasLe R (measOf R rc' lv Δ) (measOf R rc lv Γ) ∧
      rFun Δ rc' lv ≤ rFun Γ rc lv ∧
      ∃ μ : Subst S α α, ValsIn (xNps Δ) (valImg μ (xNps Γ)) ∧ compFo μ lv = lv := by
  subst hdec
  have hit : XItem.ded X (fun j => Term.app f hf fun i => ts i j)
      ∈ Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂ :=
    List.mem_append_right _ (List.mem_cons_self ..)
  rcases xDed_ded_cases hsat hit with hmem | ⟨hpub, Ns, hNs, hded⟩
  · -- the derivation reads a rule of the frame: `Project`, with the rule's own value
    obtain ⟨M, t, hrule, hXrc, heq⟩ := exists_xRule_of_mem_xFacts hrc hmem
    obtain ⟨hleg, hXM, hcovt, μ, xs, hunif, hμ, hsupp, hxs, hnd, hfresh, himg, hvars, hlv⟩ :=
      exists_project_data hwf hstrat htot hrc hsat hsep hrule hXrc heq
    have hstep : XStep (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
        (some (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
          ++ xRecordsFo xs μ)) :=
      .project hf ts hrule hleg hXM hcovt hunif hμ hsupp hxs hnd hfresh himg hvars
    have htot' := xTotStratSys_of_step hwf (xSysWF_of_step hwf hstep) hstrat hstep htot
    obtain ⟨-, hsat', hle, hr⟩ := comp_project hf ts hwf hrule hleg hXM hcovt hunif hμ hsupp hxs
      hnd hfresh himg hvars hXrc hlv (rFinite_all i₀ _ rc lv) (rFinite_all i₀ _ rc lv) htot htot'
      (xLevelsOk_project hwf) hsat
    refine ⟨_, rc, hstep, ?_, hsat', hle, hr, μ, xNps_project hunif hsupp hxs, hlv⟩
    intro p hp
    rw [xPars_project (t₀ := fun j => Term.app f hf fun i => ts i j)] at hp
    exact hrc p hp
  · -- the derivation applies the symbol: `Imitate`, the arguments' recipes going to fresh variables
    obtain ⟨Xs, hXs, hXsnd⟩ := exists_fresh_family (fun i => S.argSort f i)
      (xVars_finite (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    obtain ⟨rc₁, hagree, hrc₁, hX, hnew⟩ := exists_imitate_data hrc hsat hXs hXsnd hNs hded
    have hstep : XStep (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
        (some (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
          (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
            XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂))) :=
      .imitate hf hpub Xs ts hXs hXsnd
    have htot' := xTotStratSys_of_step hwf (xSysWF_of_step hwf hstep) hstrat hstep htot
    obtain ⟨-, hsat', hle, hr⟩ := comp_imitate hf hpub Xs hwf hXs hXsnd hX hnew
      (rFinite_all i₀ _ rc₁ lv) (rFinite_all i₀ _ rc₁ lv) htot htot'
      (xLevelsOk_imitate hwf hXs) (hsat.congr_rc hagree)
    refine ⟨_, rc₁, hstep, ?_, hsat', ?_, ?_, Term.idSubst, ?_, compFo_id lv⟩
    · intro p hp
      rw [xPars_substSo, xPars_imitate] at hp
      exact hrc₁ p hp
    · rw [← measOf_congr_rc (fun _ hq => varFinset_subset_of_mem_xFactsStrat hwf hq) hagree]
      exact hle
    · rw [← rFun_congr_rc (fun _ hq => varFinset_subset_of_mem_xFactsStrat hwf hq) hagree]
      exact hr
    · rw [valImg_id]
      exact xNps_imitate

/-- **A satisfied system that is not pre-resolved admits a pre-resolution step**, keeping a solution
and without raising the measure: Lemma 4.8 says which shape the system has, and the three lemmas
settle each shape. This is the dispatch `lem:comp_prio` runs the priority phase on. -/
theorem exists_pre_step_of_not_preResolved (i₀ : ι) {Γ : XSystem S α ι}
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (htot : XTotStratSys Γ) (htoteqn : XTotStratEqns Γ)
    (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ)
    (hwfrc : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → SoAvoids rc Zs)
    {P : SVal S α ι → Prop}
    (hPclosed : ∀ (υ : S.Srt) (f : S.Op) (hf : S.resSort f = υ)
      (us : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)),
      P ⟨υ, fun j => Term.app f hf fun i => us i j⟩ → ∀ i, P ⟨S.argSort f i, us i⟩)
    (hempty : ∀ q : SVal S α ι, P q → rSet Γ rc lv q.2 = ∅)
    (hPnps : ∀ q ∈ xNps Γ, P ⟨q.1, Val.isubst lv q.2⟩)
    (hres : ¬ XPreResolved Γ) :
    ∃ (Δ : XSystem S α ι) (rc' : Subst S α α), XStep Γ (some Δ) ∧ RcOk rc' Δ ∧
      XSatBy E R false rc' lv Δ ∧ MeasLe R (measOf R rc' lv Δ) (measOf R rc lv Γ) ∧
      rFun Δ rc' lv ≤ rFun Γ rc lv ∧
      ∃ μ : Subst S α α, ValsIn (xNps Δ) (valImg μ (xNps Γ)) ∧ compFo μ lv = lv := by
  rcases exists_dec_of_not_preResolved hwf hres with
    ⟨Γ₁, Γ₂, τ, X, f, hf, ts, hdec⟩ | ⟨Γ₁, Γ₂, Γ₃, τ, X₁, X₂, t, hdec, hne⟩
  · exact exists_pre_step_of_app i₀ hdec hwf hstrat htot hrc hsat hsep
  · refine exists_pre_step_of_same i₀ hdec hne hwf hstrat hrc htot htoteqn hwfrc havoid
      hPclosed hempty ?_ hsat
    refine hPnps ⟨τ, t⟩ (Or.inr ⟨X₁, X₂, ?_, ?_, fun hc => hne (by rw [hc])⟩)
    · rw [hdec]
      exact List.mem_append_right _ (List.mem_cons_self ..)
    · rw [hdec]
      exact List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..)))

/-- **The dispatch where no quadruple anywhere is missing an equation**, which is the form the
progression lemma's second and third cases have, `Relate` having been run to exhaustion. -/
theorem exists_pre_step_of_rSet_empty (i₀ : ι) {Γ : XSystem S α ι}
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (htot : XTotStratSys Γ) (htoteqn : XTotStratEqns Γ)
    (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ)
    (hwfrc : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → SoAvoids rc Zs)
    (hempty : ∀ q : SVal S α ι, rSet Γ rc lv q.2 = ∅)
    (hres : ¬ XPreResolved Γ) :
    ∃ (Δ : XSystem S α ι) (rc' : Subst S α α), XStep Γ (some Δ) ∧ RcOk rc' Δ ∧
      XSatBy E R false rc' lv Δ ∧ MeasLe R (measOf R rc' lv Δ) (measOf R rc lv Γ) ∧
      rFun Δ rc' lv ≤ rFun Γ rc lv ∧
      ∃ μ : Subst S α α, ValsIn (xNps Δ) (valImg μ (xNps Γ)) ∧ compFo μ lv = lv :=
  exists_pre_step_of_not_preResolved i₀ hwf hstrat htot htoteqn hrc hsat hsep hwfrc havoid
    (P := fun _ => True) (fun _ _ _ _ _ _ => trivial) (fun q _ => hempty q) (fun _ _ => trivial)
    hres

/-- **And the form its first case has**: `Relate` leaves the quadruples missing an equation only
*above* the value it fired at (`exists_relate_of_rSet_nonempty`'s last conclusion, the thesis'
`eq:rfun_zero_relate`), and `cor:appl_relate` says the pre-resolution rules that follow fire only at
values strictly below it. Being a proper subterm of that value is closed under taking an argument,
which is all the dispatch asks of the property. -/
theorem exists_pre_step_of_rSet_empty_below (i₀ : ι) {Γ : XSystem S α ι} {τ₀ : S.Srt}
    {w : Val S α ι τ₀}
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (htot : XTotStratSys Γ) (htoteqn : XTotStratEqns Γ)
    (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ)
    (hwfrc : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → SoAvoids rc Zs)
    (hempty : ∀ (ν : S.Srt) (u : Val S α ι ν), IsProperSubterm (u i₀) (w i₀) →
      rSet Γ rc lv u = ∅)
    (hnps : ∀ q ∈ xNps Γ, IsProperSubterm (Val.isubst lv q.2 i₀) (w i₀))
    (hres : ¬ XPreResolved Γ) :
    ∃ (Δ : XSystem S α ι) (rc' : Subst S α α), XStep Γ (some Δ) ∧ RcOk rc' Δ ∧
      XSatBy E R false rc' lv Δ ∧ MeasLe R (measOf R rc' lv Δ) (measOf R rc lv Γ) ∧
      rFun Δ rc' lv ≤ rFun Γ rc lv ∧
      ∃ μ : Subst S α α, ValsIn (xNps Δ) (valImg μ (xNps Γ)) ∧ compFo μ lv = lv :=
  exists_pre_step_of_not_preResolved i₀ hwf hstrat htot htoteqn hrc hsat hsep hwfrc havoid
    (P := fun q => IsProperSubterm (q.2 i₀) (w i₀))
    (fun _ _ hf us h i => (IsProperSubterm.direct hf (fun k => us k i₀) i).trans h)
    (fun q hq => hempty q.1 q.2 hq) hnps hres

/-- **And the two conditions of that first case propagate along the phase.** The thesis says it in
two steps — the lemmas' `Rfun* ⊆ Rfun*` keeps the sets below `t₀` empty, and `cor:appl_relate` keeps
the rules firing below `t₀` — and here both are read off the step: the third component's inequality
is pointwise, so an empty set stays empty (`rSet_eq_empty_of_rFun_le`), and Lemma 4.15(i)'s transfer
moves the bound (`isProperSubterm_isubst_of_valsIn`). So the whole pre-resolution phase of
`lem:comp_prio`'s first case runs on this one statement. -/
theorem exists_pre_step_below (i₀ : ι) {Γ : XSystem S α ι} {τ₀ : S.Srt} {w : Val S α ι τ₀}
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (htot : XTotStratSys Γ) (htoteqn : XTotStratEqns Γ)
    (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ)
    (hwfrc : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → SoAvoids rc Zs)
    (hempty : ∀ (ν : S.Srt) (u : Val S α ι ν), IsProperSubterm (u i₀) (w i₀) →
      rSet Γ rc lv u = ∅)
    (hnps : ∀ q ∈ xNps Γ, IsProperSubterm (Val.isubst lv q.2 i₀) (w i₀))
    (hres : ¬ XPreResolved Γ) :
    ∃ (Δ : XSystem S α ι) (rc' : Subst S α α), XStep Γ (some Δ) ∧ RcOk rc' Δ ∧
      XSatBy E R false rc' lv Δ ∧ MeasLe R (measOf R rc' lv Δ) (measOf R rc lv Γ) ∧
      rFun Δ rc' lv ≤ rFun Γ rc lv ∧
      (∀ (ν : S.Srt) (u : Val S α ι ν), IsProperSubterm (u i₀) (w i₀) → rSet Δ rc' lv u = ∅) ∧
      ∀ q ∈ xNps Δ, IsProperSubterm (Val.isubst lv q.2 i₀) (w i₀) := by
  obtain ⟨Δ, rc', hstep, hrc', hsat', hle, hr, μ, hvals, hlv⟩ :=
    exists_pre_step_of_rSet_empty_below i₀ hwf hstrat htot htoteqn hrc hsat hsep hwfrc
      havoid hempty hnps hres
  refine ⟨Δ, rc', hstep, hrc', hsat', hle, hr, fun ν u hu => ?_,
    isProperSubterm_isubst_of_valsIn i₀ hlv hvals hnps⟩
  exact rSet_eq_empty_of_rFun_le (rFinite_all i₀ Γ rc lv) (rFinite_all i₀ Δ rc' lv) hr
    (hempty ν u hu)

end Dispatch

section Phase

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] [Nonempty ι] {E R : Rules S α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The pre-resolution phase.** From a step for every system that is not pre-resolved — the
dispatch of the three lemmas — a run to a pre-resolved system, with a solution and the measure not
raised. The assignment of values does not move: none of the three rules touches it. -/
theorem exists_preResolved_of_steps {Inv : XSystem S α ι → Prop}
    (hstep : ∀ (Γ : XSystem S α ι) (rc : Subst S α α), Inv Γ → RcOk rc Γ →
      XSatBy E R false rc lv Γ → ¬ XPreResolved Γ →
      ∃ (Δ : XSystem S α ι) (rc' : Subst S α α), XStep Γ (some Δ) ∧ Inv Δ ∧ RcOk rc' Δ ∧
        XSatBy E R false rc' lv Δ ∧ MeasLe R (measOf R rc' lv Δ) (measOf R rc lv Γ) ∧
        rFun Δ rc' lv ≤ rFun Γ rc lv)
    (Γ : XSystem S α ι) (rc : Subst S α α) (hinv : Inv Γ) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α), XPreStar Γ Λ ∧ XPreResolved Λ ∧ Inv Λ ∧
      RcOk rc' Λ ∧ XSatBy E R false rc' lv Λ ∧
      MeasLe R (measOf R rc' lv Λ) (measOf R rc lv Γ) ∧ rFun Λ rc' lv ≤ rFun Γ rc lv := by
  refine wellFounded_preMeas.induction
    (C := fun Θ => ∀ rc₀ : Subst S α α, Inv Θ → RcOk rc₀ Θ → XSatBy E R false rc₀ lv Θ →
      ∃ (Λ : XSystem S α ι) (rc' : Subst S α α), XPreStar Θ Λ ∧ XPreResolved Λ ∧ Inv Λ ∧
        RcOk rc' Λ ∧ XSatBy E R false rc' lv Λ ∧
        MeasLe R (measOf R rc' lv Λ) (measOf R rc₀ lv Θ) ∧ rFun Λ rc' lv ≤ rFun Θ rc₀ lv)
    Γ ?_ rc hinv hrc hsat
  intro Θ ih rc₀ hinvΘ hrcΘ hsatΘ
  by_cases hpre : XPreResolved Θ
  · exact ⟨Θ, rc₀, .refl Θ, hpre, hinvΘ, hrcΘ, hsatΘ, MeasLe.refl _, le_refl _⟩
  obtain ⟨Δ, rc₁, hstepΔ, hinvΔ, hrcΔ, hsatΔ, hleΔ, hrΔ⟩ := hstep Θ rc₀ hinvΘ hrcΘ hsatΘ hpre
  obtain ⟨Λ, rc₂, hrun, hpreΛ, hinvΛ, hrcΛ, hsatΛ, hleΛ, hrΛ⟩ :=
    ih Δ (preMeas_lt_of_xStep hstepΔ) rc₁ hinvΔ hrcΔ hsatΔ
  exact ⟨Λ, rc₂, XPreStar.head hstepΔ hrun, hpreΛ, hinvΛ, hrcΛ, hsatΛ, MeasLe.trans hleΛ hleΔ,
    le_trans hrΛ hrΔ⟩

end Phase

end Procedure
