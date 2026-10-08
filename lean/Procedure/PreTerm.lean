import Procedure.Standard
import Procedure.KindsInv

/-!
# §4.1.3's termination of the priority rules

The pre-resolution rules of Table 4.1 terminate, and the thesis says why in three lines:
**`Coalesce` and `Imitate` decrease the total size of the right-hand sides of the constraints**
without creating first-order variables, and **`Project` decreases the number of unresolved
first-order variables** when its unifier moves anything and that same size otherwise. So the
measure is the pair, read lexicographically.

This file is the first half of that: the size of the constraints' right-hand sides, and the drop
`Coalesce` and `Imitate` make. A second-order substitution does not touch a constraint — it rewrites
recipes, and a constraint carries none — so the two rules' drop is read off the items they replace:
`Coalesce` turns a constraint into a record, and `Imitate` turns one into its arguments', paying the
head symbol at every index.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section DedSize

variable [Fintype ι]

/-- The size of the right-hand side an item asks a recipe for. -/
def XItem.dedSize : XItem S α ι → ℕ
  | .ded _ t => ∑ i, (t i).size
  | _ => 0

/-- `Σ`'s constraints, measured by the terms they ask for: the thesis' "taille totale des membres
droits de contraintes". -/
def xDedSize (Γ : XSystem S α ι) : ℕ := (Γ.map XItem.dedSize).sum

@[simp] theorem xDedSize_nil : xDedSize ([] : XSystem S α ι) = 0 := rfl

@[simp] theorem xDedSize_cons (it : XItem S α ι) (Γ : XSystem S α ι) :
    xDedSize (it :: Γ) = XItem.dedSize it + xDedSize Γ := rfl

@[simp] theorem xDedSize_append (Γ Δ : XSystem S α ι) :
    xDedSize (Γ ++ Δ) = xDedSize Γ + xDedSize Δ := by
  simp [xDedSize, List.sum_append]

/-- **A second-order substitution leaves the constraints alone**, so it leaves the measure where it
was: what a rule records in `σ` rewrites recipes, and a constraint carries none. -/
@[simp] theorem xDedSize_substSo (ρ : Subst S α α) (Γ : XSystem S α ι) :
    xDedSize (xSubstSo ρ Γ) = xDedSize Γ := by
  induction Γ with
  | nil => rfl
  | cons it Γ ih =>
    rw [xSubstSo, List.map_cons, ← xSubstSo, xDedSize_cons, xDedSize_cons, ih]
    cases it <;> rfl

end DedSize

/-! ## The drop `Coalesce` and `Imitate` make -/

section Drop

variable [Fintype ι] [Nonempty ι]

/-- **`Coalesce` drops the measure**: one of the two constraints becomes a record of `σ`, and the
second-order substitution the rule applies leaves the others' right-hand sides alone. -/
theorem xDedSize_coalesce {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ}
    {t : Val S α ι τ} (ρ : Subst S α α) :
    xDedSize (xSubstSo ρ (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)))
      < xDedSize (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) := by
  have hpos : 0 < ∑ i : ι, (t i).size :=
    Finset.sum_pos (fun i _ => Term.size_pos (t i)) Finset.univ_nonempty
  have hone : XItem.dedSize (XItem.ded X₁ t : XItem S α ι) = ∑ i : ι, (t i).size := rfl
  have htwo : XItem.dedSize (XItem.ded X₂ t : XItem S α ι) = ∑ i : ι, (t i).size := rfl
  have hsol : XItem.dedSize (XItem.solSo X₂ (Term.var X₁) : XItem S α ι) = 0 := rfl
  simp only [xDedSize_substSo, xDedSize_append, xDedSize_cons, hone, htwo, hsol]
  omega

/-- **And so does `Imitate`**: the constraint is replaced by one per argument, and the head symbol
it drops is paid at every index. -/
theorem xDedSize_imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)} (ρ : Subst S α α) :
    xDedSize (xSubstSo ρ (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂))
      < xDedSize (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) := by
  have hargs : xDedSize (List.ofFn fun i => (XItem.ded (Xs i) (ts i) : XItem S α ι))
      = ∑ i, ∑ j : ι, (ts i j).size := by
    rw [xDedSize, List.map_ofFn]
    simp [XItem.dedSize, List.sum_ofFn]
  have hhead : XItem.dedSize (XItem.ded X (fun j => Term.app f hf fun i => ts i j) :
        XItem S α ι)
      = Fintype.card ι + ∑ i, ∑ j : ι, (ts i j).size := by
    rw [XItem.dedSize]
    simp only [Term.size_app]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    simp [Finset.card_univ]
  have hsol : XItem.dedSize
      (XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) : XItem S α ι) = 0 := rfl
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  simp only [xDedSize_substSo, xDedSize_append, xDedSize_cons, hargs, hhead, hsol]
  omega

/-- **And when its unifier moves nothing, `Project` drops the first measure instead**: the system is
untouched and the constraint becomes a record of `σ`. -/
theorem xDedSize_project_nil [DecidableEq (Sigma α)] {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt}
    {X : α τ} {M : Term S α τ} {f : S.Op} {hf : S.resSort f = τ}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)} {μ : Subst S α α}
    (hsupp : ∀ p : Sigma α, μ p.1 p.2 = Term.var p.2) :
    xDedSize (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
        xRecordsFo ([] : List (Sigma α)) μ)
      < xDedSize (Γ₁ ++
          XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) := by
  have hμ : μ = Term.idSubst := by
    funext υ y
    exact hsupp ⟨υ, y⟩
  have hid : xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
      = xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂) := by
    rw [hμ, xSubstFo]
    exact (List.map_congr_left fun it _ => XItem.substFo_id it).trans (List.map_id _)
  have hrec : xRecordsFo ([] : List (Sigma α)) μ = ([] : XSystem S α ι) := rfl
  have hpos : 0 < ∑ i : ι, (Term.app f hf fun k => ts k i).size :=
    Finset.sum_pos (fun i _ => Term.size_pos _) Finset.univ_nonempty
  have hone : XItem.dedSize
      (XItem.ded X (fun j => Term.app f hf fun i => ts i j) : XItem S α ι)
      = ∑ i : ι, (Term.app f hf fun k => ts k i).size := rfl
  have hsol : XItem.dedSize (XItem.solSo X M : XItem S α ι) = 0 := rfl
  rw [hid, hrec, List.append_nil]
  simp only [xDedSize_substSo, xDedSize_append, xDedSize_cons, hone, hsol]
  omega

end Drop

/-! ## The drop `Project` makes

`Project` is the rule whose drop is on the other component: its unifier resolves the variables of
its support, and those leave the values for good. When the support is empty the unifier is the
identity and the rule simply turns a constraint into a record, so the first measure drops instead.
-/

section Values

variable [DecidableEq (Sigma α)]

/-- A second-order substitution leaves the values alone. -/
theorem xValVars_substSo (ρ : Subst S α α) (Γ : XSystem S α ι) :
    xValVars (xSubstSo ρ Γ) = xValVars Γ := by
  ext p
  simp only [xValVars, xSubstSo, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨it, hit, hp⟩
    obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
    rw [XItem.valVars_substSo] at hp
    exact ⟨jt, hjt, hp⟩
  · rintro ⟨it, hit, hp⟩
    refine ⟨XItem.substSo ρ it, List.mem_map.mpr ⟨it, hit, rfl⟩, ?_⟩
    rwa [XItem.valVars_substSo]

/-- The first-order variables the system's values mention and `σ` has not resolved: what `Project`
consumes when its unifier moves something. -/
def xUnsolvedFo (Γ : XSystem S α ι) : Set (Sigma α) := xValVars Γ \ xSolved Γ

/-- **`Project` consumes the variables its unifier moves.** They are variables the old values
mention and `σ` had not resolved, the records resolve them, and the unifier's images avoid them — so
they leave the unresolved set for good, and nothing new enters it. -/
theorem xUnsolvedFo_project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {t : Val S α ι τ}
    {M : Term S α τ} {f : S.Op} {hf : S.resSort f = τ}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)} {μ : Subst S α α}
    {xs : List (Sigma α)}
    (hrule : XRule (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) M t)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ Val.vars t ∪
      Val.vars (fun j => Term.app f hf fun i => ts i j : Val S α ι τ))
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ Val.vars t ∪
      Val.vars (fun j => Term.app f hf fun i => ts i j : Val S α ι τ)) :
    xUnsolvedFo (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
        xRecordsFo xs μ)
      ⊆ xUnsolvedFo (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) := by
  classical
  set Γ : XSystem S α ι :=
    Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂ with hΓ
  set Δ : XSystem S α ι := xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂) with hΔdef
  -- the problem's variables are the system's own
  have hprob : Val.vars t ∪
      Val.vars (fun j => Term.app f hf fun i => ts i j : Val S α ι τ) ⊆ xValVars Γ := by
    intro p hp
    rcases hp with hp | hp
    · exact Set.mem_biUnion hrule hp
    · exact Set.mem_biUnion (List.mem_append_right _ (List.mem_cons_self ..)) hp
  have hΔsub : xValVars Δ ⊆ xValVars Γ := by
    rw [hΔdef, xValVars_substSo]
    intro p hp
    obtain ⟨it, hit, hp⟩ := Set.mem_iUnion₂.mp hp
    rcases List.mem_append.mp hit with h | h
    · exact Set.mem_biUnion (List.mem_append_left _ h) hp
    · rcases List.mem_cons.mp h with rfl | h
      · exact absurd hp (by simp [XItem.valVars])
      · exact Set.mem_biUnion (List.mem_append_right _ (List.mem_cons_of_mem _ h)) hp
  -- the records resolve the support, and the old records survive
  have hsolv : xSolved Γ ⊆ xSolved (xSubstFo μ Δ ++ xRecordsFo xs μ) := by
    intro p hp
    obtain ⟨it, hit, hs⟩ := List.mem_map.mp hp
    rcases List.mem_append.mp hit with h | h
    · refine List.mem_map.mpr ⟨XItem.substFo μ (XItem.substSo (oneSubst X M) it), ?_, ?_⟩
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,
          List.mem_map.mpr ⟨it, List.mem_append_left _ h, rfl⟩, rfl⟩)
      · rw [show ∀ jt : XItem S α ι, XItem.solvedVar (XItem.substFo μ jt)
            = XItem.solvedVar jt from fun jt => by cases jt <;> rfl, solvedVar_substSo]
        exact hs
    · rcases List.mem_cons.mp h with rfl | h
      · exact absurd hs (by simp [XItem.solvedVar])
      · refine List.mem_map.mpr ⟨XItem.substFo μ (XItem.substSo (oneSubst X M) it), ?_, ?_⟩
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,
            List.mem_map.mpr ⟨it, List.mem_append_right _ (List.mem_cons_of_mem _ h), rfl⟩, rfl⟩)
        · rw [show ∀ jt : XItem S α ι, XItem.solvedVar (XItem.substFo μ jt)
              = XItem.solvedVar jt from fun jt => by cases jt <;> rfl, solvedVar_substSo]
          exact hs
  -- so the unresolved set shrinks, and it loses the support
  have hmono : xUnsolvedFo (xSubstFo μ Δ ++ xRecordsFo xs μ) ⊆ xUnsolvedFo Γ := by
    intro p hp
    exact ⟨mem_of_mem_xValVars_substFo hsupp
      (fun q hq r hr => hprob (hμvars q hq r hr)) hΔsub (fun q hq => hprob (hxs q hq)) hp.1,
      fun hc => hp.2 (hsolv hc)⟩
  exact hmono

end Values

section Project

variable [Finite ι] [DecidableEq (Sigma α)]

theorem xUnsolvedFo_finite (Γ : XSystem S α ι) : (xUnsolvedFo Γ).Finite :=
  Set.Finite.subset (Set.Finite.biUnion Γ.finite_toSet fun it _ => XItem.valVars_finite it)
    fun _ hp => hp.1

/-- **And strictly, when the unifier moves something**: the variable it moves was unresolved and is
not any more. -/
theorem xUnsolvedFo_project_lt {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {t : Val S α ι τ}
    {M : Term S α τ} {f : S.Op} {hf : S.resSort f = τ}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)} {μ : Subst S α α}
    {xs : List (Sigma α)}
    (hrule : XRule (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) M t)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ Val.vars t ∪
      Val.vars (fun j => Term.app f hf fun i => ts i j : Val S α ι τ))
    (hxsfresh : ∀ p ∈ xs,
      p ∉ xIntro (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs)
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ Val.vars t ∪
      Val.vars (fun j => Term.app f hf fun i => ts i j : Val S α ι τ))
    (hne : xs ≠ []) :
    (xUnsolvedFo (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
        xRecordsFo xs μ)).ncard
      < (xUnsolvedFo (Γ₁ ++
          XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)).ncard := by
  have hmono := xUnsolvedFo_project hrule hsupp hxs hμvars
  have hprob : Val.vars t ∪
      Val.vars (fun j => Term.app f hf fun i => ts i j : Val S α ι τ)
        ⊆ xValVars (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) := by
    intro p hp
    rcases hp with hp | hp
    · exact Set.mem_biUnion hrule hp
    · exact Set.mem_biUnion (List.mem_append_right _ (List.mem_cons_self ..)) hp
  obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil xs hne
  have hp₀old : p₀ ∈ xUnsolvedFo (Γ₁ ++
      XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) :=
    ⟨hprob (hxs p₀ hp₀), fun hc => hxsfresh p₀ hp₀ (xSolved_subset_xIntro _ hc)⟩
  have hp₀new : p₀ ∉ xUnsolvedFo (xSubstFo μ
      (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++ xRecordsFo xs μ) := fun hc =>
    not_mem_xValVars_substFo hsupp hμimg hp₀ hc.1
  exact Set.ncard_lt_ncard ⟨hmono, fun hc => hp₀new (hc hp₀old)⟩ (xUnsolvedFo_finite _)

/-- **The unresolved set only shrinks** when the values do not grow and the records only
accumulate: what `Coalesce` and `Imitate` need of the component they do not spend. -/
theorem xUnsolvedFo_ncard_le {Γ Δ : XSystem S α ι} (hval : xValVars Δ ⊆ xValVars Γ)
    (hsol : xSolved Γ ⊆ xSolved Δ) : (xUnsolvedFo Δ).ncard ≤ (xUnsolvedFo Γ).ncard :=
  Set.ncard_le_ncard (fun _ hp => ⟨hval hp.1, fun hc => hp.2 (hsol hc)⟩) (xUnsolvedFo_finite Γ)

/-- **`Coalesce` does not add an unresolved variable**: the term the two constraints shared is still
asked for by the one that stays, and the other's variable becomes a record. -/
theorem xUnsolvedFo_coalesce {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ}
    {t : Val S α ι τ} (ρ : Subst S α α) :
    (xUnsolvedFo (xSubstSo ρ
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)))).ncard
      ≤ (xUnsolvedFo (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))).ncard := by
  refine xUnsolvedFo_ncard_le ?_ ?_
  · rw [xValVars_substSo]
    intro p hp
    obtain ⟨it, hit, hp⟩ := Set.mem_iUnion₂.mp hp
    rcases List.mem_append.mp hit with h | h
    · exact Set.mem_biUnion (List.mem_append_left _ h) hp
    · rcases List.mem_cons.mp h with rfl | h
      · exact Set.mem_biUnion (List.mem_append_right _ (List.mem_cons_self ..)) hp
      · rcases List.mem_append.mp h with h | h
        · exact Set.mem_biUnion (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_append_left _ h))) hp
        · rcases List.mem_cons.mp h with rfl | h
          · exact absurd hp (by simp [XItem.valVars])
          · exact Set.mem_biUnion (List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (List.mem_cons_of_mem _ h)))) hp
  · rw [xSolved_substSo]
    intro p hp
    obtain ⟨it, hit, hs⟩ := List.mem_map.mp hp
    refine List.mem_map.mpr ⟨it, ?_, hs⟩
    rcases List.mem_append.mp hit with h | h
    · exact List.mem_append_left _ h
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_append_right _ (List.mem_cons_self ..)
      · rcases List.mem_append.mp h with h | h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))
        · rcases List.mem_cons.mp h with rfl | h
          · exact absurd hs (by simp [XItem.solvedVar])
          · exact List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (List.mem_cons_of_mem _ h)))

/-- **Nor does `Imitate`**: the fresh constraints ask for the arguments of the term the old one
asked for. -/
theorem xUnsolvedFo_imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)} (ρ : Subst S α α) :
    (xUnsolvedFo (xSubstSo ρ (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂))).ncard
      ≤ (xUnsolvedFo (Γ₁ ++
          XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)).ncard := by
  refine xUnsolvedFo_ncard_le ?_ ?_
  · rw [xValVars_substSo]
    intro p hp
    obtain ⟨it, hit, hp⟩ := Set.mem_iUnion₂.mp hp
    rcases List.mem_append.mp hit with h | h
    · rcases List.mem_append.mp h with h | h
      · exact Set.mem_biUnion (List.mem_append_left _ h) hp
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
        refine Set.mem_biUnion (List.mem_append_right _ (List.mem_cons_self ..)) ?_
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
        refine Set.mem_iUnion.mpr ⟨j, ?_⟩
        rw [Finset.mem_coe, Term.varFinset_app, Finset.mem_biUnion]
        exact ⟨i, Finset.mem_univ i, Finset.mem_coe.mp hj⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact absurd hp (by simp [XItem.valVars])
      · exact Set.mem_biUnion (List.mem_append_right _ (List.mem_cons_of_mem _ h)) hp
  · intro p hp
    rw [xSolved_substSo]
    obtain ⟨it, hit, hs⟩ := List.mem_map.mp hp
    refine List.mem_map.mpr ⟨it, ?_, hs⟩
    rcases List.mem_append.mp hit with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact absurd hs (by simp [XItem.solvedVar])
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

end Project

/-! ## `Discard` is a priority rule too

§4.1.3 reads "les règles prioritaires" as the pre-resolution rules of Table 4.1 **and `Discard`**
(Table 4.2), and gives `Discard` its own line: it "fait décroître strictement le cardinal de `Φ`,
tout en laissant le système pré-résolu". So the priority phase runs four rules, and the measure is
the number of environment rules before §4.1.3's pair — the pre-resolution rules leaving that number
alone, since none of them adds or removes a rule. Finding 68 says why this matters for §4.4:
`lem:comp_prio`'s property (a), that no environment rule has a variable for its value, is exactly
what `Discard`'s saturation gives.
-/

section Rules

/-- An environment rule of the frame. -/
def XItem.isKnow : XItem S α ι → Bool
  | .know _ _ => true
  | _ => false

/-- The number of environment rules a system carries. -/
def xKnowSize (Γ : XSystem S α ι) : ℕ := Γ.countP XItem.isKnow

@[simp] theorem xKnowSize_nil : xKnowSize ([] : XSystem S α ι) = 0 := rfl

theorem xKnowSize_cons (it : XItem S α ι) (Γ : XSystem S α ι) :
    xKnowSize (it :: Γ) = (if XItem.isKnow it then 1 else 0) + xKnowSize Γ := by
  rw [xKnowSize, List.countP_cons, xKnowSize]
  split <;> omega

theorem xKnowSize_append (Γ Δ : XSystem S α ι) :
    xKnowSize (Γ ++ Δ) = xKnowSize Γ + xKnowSize Δ := List.countP_append ..

@[simp] theorem xKnowSize_substSo (ρ : Subst S α α) (Γ : XSystem S α ι) :
    xKnowSize (xSubstSo ρ Γ) = xKnowSize Γ := by
  rw [xKnowSize, xKnowSize, xSubstSo, List.countP_map]
  refine List.countP_congr fun it _ => ?_
  cases it <;> rfl

@[simp] theorem xKnowSize_substFo (μ : Subst S α α) (Γ : XSystem S α ι) :
    xKnowSize (xSubstFo μ Γ) = xKnowSize Γ := by
  rw [xKnowSize, xKnowSize, xSubstFo, List.countP_map]
  refine List.countP_congr fun it _ => ?_
  cases it <;> rfl

theorem xKnowSize_records (xs : List (Sigma α)) (μ : Subst S α α) :
    xKnowSize (xRecordsFo (ι := ι) xs μ) = 0 := by
  refine List.countP_eq_zero.mpr fun it hit => ?_
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp hit
  simp [XItem.isKnow]

/-- **No pre-resolution rule touches the number of environment rules**: each replaces a constraint
by records and constraints, and substitutes the recipes. -/
theorem xKnowSize_of_xStep [Kinds S] [DecidableEq (Sigma α)] {Γ Δ : XSystem S α ι}
    (h : XStep Γ (some Δ)) : xKnowSize Δ = xKnowSize Γ := by
  cases h with
  | @coalesce Γ₁ Γ₂ Γ₃ τ X₁ X₂ t hne =>
    rw [xKnowSize_substSo, xKnowSize_append, xKnowSize_cons, xKnowSize_append, xKnowSize_cons,
      xKnowSize_append, xKnowSize_cons, xKnowSize_append, xKnowSize_cons]
    simp [XItem.isKnow]
  | @imitate Γ₁ Γ₂ τ X f hf hpub Xs ts hXs hXsnd =>
    rw [xKnowSize_substSo, xKnowSize_append, xKnowSize_append, xKnowSize_cons, xKnowSize_append,
      xKnowSize_cons]
    have hofFn : xKnowSize ((List.ofFn fun i => XItem.ded (Xs i) (ts i)) : XSystem S α ι) = 0 := by
      refine List.countP_eq_zero.mpr fun it hit => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hit
      simp [XItem.isKnow]
    rw [hofFn]
    simp [XItem.isKnow]
  | @project Γ₁ Γ₂ τ X t M f hf ts μ xs hrule hleg hX hcovt hunif hμ hsupp hxs hxsnd hxsfresh
      hμimg hμvars =>
    rw [xKnowSize_append, xKnowSize_records, xKnowSize_substFo, xKnowSize_substSo,
      xKnowSize_append, xKnowSize_cons, xKnowSize_append, xKnowSize_cons]
    simp [XItem.isKnow]

/-- **And `Discard` drops it**: the rule it reads becomes an equation. -/
theorem xKnowSize_discard {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M N : Term S α τ}
    {t : Val S α ι τ} :
    xKnowSize (Γ₁ ++ XItem.eqn [] N M :: Γ₂)
      < xKnowSize (Γ₁ ++ XItem.know M t :: Γ₂) := by
  rw [xKnowSize_append, xKnowSize_cons, xKnowSize_append, xKnowSize_cons]
  simp [XItem.isKnow]

end Rules

/-! ## The main rules and the number of environment rules

`Discard` is the one rule a phase can take as its *main* rule that §4.5's `lem:term_princ` does not
read (finding 129), and §4.5 therefore asks of a derivation that no phase take it. What tells the
five other main rules apart from it is the measure §4.1.3 gives `Discard` itself: the rule turns an
environment rule into an equation, so it **drops** `xKnowSize`, and none of the five drops it —
`Relate`, `Constrain` and `Narrowing` leave it alone and the two `Context` rules can only add
(`Context-1` publishes the rule it derives). So `¬ XDiscardStep Δ Θ` is read off the count, one
inequality per rule, at the shape each rule's target has.
-/

section NoDiscard

/-- **A step that does not drop the count is no `Discard` step.** -/
theorem not_discardStep_of_xKnowSize_le [Kinds S] [DecidableEq (Sigma α)]
    {Γ Δ : XSystem S α ι} (h : xKnowSize Γ ≤ xKnowSize Δ) : ¬ XDiscardStep Γ Δ := by
  intro hd
  cases hd with
  | mk hded hN hprec => exact absurd h (Nat.not_le.mpr xKnowSize_discard)

/-- An item that is no environment rule does not count. -/
theorem xKnowSize_cons_of_not_know {it : XItem S α ι} (h : XItem.isKnow it = false)
    (Γ : XSystem S α ι) : xKnowSize (it :: Γ) = xKnowSize Γ := by
  rw [xKnowSize_cons, h]
  simp

/-- **`Narrowing`'s replacement keeps every item's kind**, so it keeps the count. -/
theorem xKnowSize_of_narrows {ρ : ElemRepl S α} {Γ Γ' : XSystem S α ι}
    (h : List.Forall₂ (XItem.Narrows ρ) Γ Γ') : xKnowSize Γ' = xKnowSize Γ := by
  induction h with
  | nil => rfl
  | cons hh ht ih =>
    rw [xKnowSize_cons, xKnowSize_cons, ih]
    congr 1
    cases hh <;> rfl

/-- **`Relate` adds a constraint, an equation and a normalisation condition**, and no rule. -/
theorem xKnowSize_le_relate {Γ : XSystem S α ι} {τ : S.Srt} {X : α τ} {M : Term S α τ}
    {t : Val S α ι τ} :
    xKnowSize Γ
      ≤ xKnowSize (Γ ++ [XItem.ded X t, XItem.eqn [] (Term.var X) M, XItem.norm t]) := by
  rw [xKnowSize_append]
  exact Nat.le_add_right ..

/-- **`Constrain` retires the equality constraint and records its unifier**, and no rule. -/
theorem xKnowSize_le_constrain {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {w₁ w₂ : Val S α ι τ}
    {μ : Subst S α α} {zs : List (Sigma α)} :
    xKnowSize (Γ₁ ++ XItem.eq w₁ w₂ :: Γ₂)
      ≤ xKnowSize (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm w₁]) ++ xRecordsFo (ι := ι) zs μ) := by
  rw [xKnowSize_append (Γ := xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm w₁])), xKnowSize_records,
    xKnowSize_substFo, xKnowSize_append, xKnowSize_append, xKnowSize_append,
    xKnowSize_cons_of_not_know rfl]
  omega

/-- **`Narrowing` substitutes and appends**, which is what a rule that records a unifier and no
environment rule does. -/
theorem xKnowSize_le_append {Γ Γ' Δ : XSystem S α ι} {μ : Subst S α α} {xs : List (Sigma α)}
    (h : xKnowSize Γ' = xKnowSize Γ) :
    xKnowSize Γ ≤ xKnowSize (xSubstFo μ (Γ' ++ Δ) ++ xRecordsFo (ι := ι) xs μ) := by
  rw [xKnowSize_append (Γ := xSubstFo μ (Γ' ++ Δ)), xKnowSize_records, xKnowSize_substFo,
    xKnowSize_append, h]
  omega

/-- **And the two `Context` rules insert a block at a cut**, which can only add. -/
theorem xKnowSize_le_insert {Γ₁ Γ₂ Δ : XSystem S α ι} {μ : Subst S α α} {xs : List (Sigma α)} :
    xKnowSize (Γ₁ ++ Γ₂)
      ≤ xKnowSize (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂) ++ xRecordsFo (ι := ι) xs μ) := by
  rw [xKnowSize_append (Γ := xSubstFo μ (Γ₁ ++ Δ ++ Γ₂)), xKnowSize_records, xKnowSize_substFo,
    xKnowSize_append, xKnowSize_append, xKnowSize_append]
  omega

/-! ### The three rules whose step names itself

`Relate` and `Constrain` are read at the shape of their target, which is what the case lemma has in
front of it. The other three carry their target inside the step, so the reading is a `cases` on the
rule.
-/

section StepNoDiscard

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α}

/-- **A `Narrowing` step is no `Discard` step.** -/
theorem not_discardStep_of_narrowStep {Γ Δ : XSystem S α ι} (h : XNarrowStep R Γ Δ) :
    ¬ XDiscardStep Γ Δ := by
  cases h with
  | mk hR hl hrvars hunif hnar _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact not_discardStep_of_xKnowSize_le (xKnowSize_le_append (xKnowSize_of_narrows hnar))

/-- **Nor is a `Context-2` step.** -/
theorem not_discardStep_of_context₂Step {Γ Δ : XSystem S α ι} (h : XContext₂Step R Γ Δ) :
    ¬ XDiscardStep Γ Δ := by
  cases h
  exact not_discardStep_of_xKnowSize_le xKnowSize_le_insert

/-- **Nor a `Context-1` step**, which publishes a rule rather than retiring one. -/
theorem not_discardStep_of_context₁Step {Γ Δ : XSystem S α ι} (h : XContext₁Step R Γ Δ) :
    ¬ XDiscardStep Γ Δ := by
  cases h
  exact not_discardStep_of_xKnowSize_le xKnowSize_le_insert

end StepNoDiscard

end NoDiscard

/-! ## The measure, and the termination it gives -/

section Run

variable [Kinds S] [DecidableEq (Sigma α)]

/-- A run of the pre-resolution rules can be extended at its head. -/
theorem XPreStar.head {Γ Δ Θ : XSystem S α ι} (hstep : XStep Γ (some Δ))
    (h : XPreStar Δ Θ) : XPreStar Γ Θ := by
  induction h with
  | refl => exact (XPreStar.refl Γ).tail hstep
  | tail _ hstep' ih => exact ih.tail hstep'

end Run

section Measure

variable [Fintype ι] [DecidableEq (Sigma α)]

/-- **The measure of §4.1.3**: the unresolved first-order variables, then the total size of the
right-hand sides of the constraints, read lexicographically. -/
noncomputable def preMeas (Γ : XSystem S α ι) : ℕ × ℕ :=
  ((xUnsolvedFo Γ).ncard, xDedSize Γ)

theorem prodLex_of_le_of_lt {a b c d : ℕ} (h : a ≤ c) (h' : b < d) :
    Prod.Lex (· < ·) (· < ·) (a, b) (c, d) := by
  rcases lt_or_eq_of_le h with hlt | rfl
  · exact Prod.Lex.left _ _ hlt
  · exact Prod.Lex.right _ h'

/-- **So the pre-resolution rules terminate**: the thesis' three lines, read as well-foundedness. -/
theorem wellFounded_preMeas :
    WellFounded fun Γ Δ : XSystem S α ι =>
      Prod.Lex (· < ·) (· < ·) (preMeas Γ) (preMeas Δ) :=
  InvImage.wf preMeas (WellFounded.prod_lex wellFounded_lt wellFounded_lt)

end Measure

section Saturate

variable [Kinds S] [Fintype ι] [Nonempty ι] [DecidableEq (Sigma α)]

/-- **Every pre-resolution rule spends the measure**: `Coalesce` and `Imitate` on its second
component, `Project` on the first when its unifier moves something and on the second otherwise. -/
theorem preMeas_lt_of_xStep {Γ Δ : XSystem S α ι} (h : XStep Γ (some Δ)) :
    Prod.Lex (· < ·) (· < ·) (preMeas Δ) (preMeas Γ) := by
  cases h with
  | coalesce hne => exact prodLex_of_le_of_lt (xUnsolvedFo_coalesce _) (xDedSize_coalesce _)
  | imitate hf hpub Xs ts hXs hXsnd =>
    exact prodLex_of_le_of_lt (xUnsolvedFo_imitate _) (xDedSize_imitate _)
  | @project Γ₁ Γ₂ τ X t M f hf ts μ xs hrule hleg hX hcovt hunif hμ hsupp hxs hxsnd hxsfresh
      hμimg hμvars =>
    by_cases hnil : xs = []
    · subst hnil
      exact prodLex_of_le_of_lt
        (Set.ncard_le_ncard (xUnsolvedFo_project hrule hsupp hxs hμvars) (xUnsolvedFo_finite _))
        (xDedSize_project_nil fun p => hsupp p (by simp))
    · exact Prod.Lex.left _ _ (xUnsolvedFo_project_lt hrule hsupp hxs hxsfresh
        (fun p hp q hq => (hμimg p hp q hq).1) hμvars hnil)

end Saturate

section Pre

variable [Kinds S] [Finite ι] [Nonempty ι] [DecidableEq (Sigma α)]

/-- **And a run of them reaches a system no further step applies to.** -/
theorem exists_preSaturated (Γ : XSystem S α ι) :
    ∃ Λ : XSystem S α ι, XPreStar Γ Λ ∧ ∀ Θ : XSystem S α ι, ¬ XStep Λ (some Θ) := by
  have := Fintype.ofFinite ι
  refine wellFounded_preMeas.induction
    (C := fun Δ => ∃ Λ : XSystem S α ι, XPreStar Δ Λ ∧
      ∀ Θ : XSystem S α ι, ¬ XStep Λ (some Θ)) Γ ?_
  intro Δ ih
  by_cases hstep : ∃ Θ : XSystem S α ι, XStep Δ (some Θ)
  · obtain ⟨Θ, hΘ⟩ := hstep
    obtain ⟨Λ, hrun, hsat⟩ := ih Θ (preMeas_lt_of_xStep hΘ)
    exact ⟨Λ, XPreStar.head hΘ hrun, hsat⟩
  · exact ⟨Δ, .refl Δ, fun Θ hc => hstep ⟨Θ, hc⟩⟩


end Pre

/-! ## The priority rules of a standard derivation, `Discard` included -/

section Prio

variable [Kinds S] [DecidableEq (Sigma α)]

variable [Fintype ι] [Nonempty ι]

/-- **The measure of §4.1.3, with `Discard`'s own line in front**: the number of environment rules,
then the pair of §4.1.3. `Discard` drops the first and the pre-resolution rules leave it alone. -/
noncomputable def prioMeas (Γ : XSystem S α ι) : ℕ × ℕ × ℕ :=
  (xKnowSize Γ, preMeas Γ)

theorem prodLex_of_le_of_lex {a c : ℕ} {b d : ℕ × ℕ} (h : a ≤ c)
    (h' : Prod.Lex (· < ·) (· < ·) b d) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (a, b) (c, d) := by
  rcases lt_or_eq_of_le h with hlt | rfl
  · exact Prod.Lex.left _ _ hlt
  · exact Prod.Lex.right _ h'

/-- **Every priority rule spends it.** -/
theorem prioMeas_lt_of_xPrioStep {Γ Δ : XSystem S α ι} (h : XPrioStep Γ Δ) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (prioMeas Δ) (prioMeas Γ) := by
  cases h with
  | pre hstep =>
    exact prodLex_of_le_of_lex (le_of_eq (xKnowSize_of_xStep hstep)) (preMeas_lt_of_xStep hstep)
  | @discard Γ₁ Γ₂ τ M N t hded hN hprec => exact Prod.Lex.left _ _ xKnowSize_discard

end Prio

section PrioWF

variable [Fintype ι] [DecidableEq (Sigma α)]

/-- **So the priority rules terminate**, `Discard` included. -/
theorem wellFounded_prioMeas :
    WellFounded fun Γ Δ : XSystem S α ι =>
      Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (prioMeas Γ) (prioMeas Δ) :=
  InvImage.wf prioMeas
    (WellFounded.prod_lex wellFounded_lt (WellFounded.prod_lex wellFounded_lt wellFounded_lt))

end PrioWF

end Procedure
