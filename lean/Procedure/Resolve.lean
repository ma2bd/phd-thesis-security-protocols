import Procedure.Relate
import Procedure.Diagonal

/-!
# §4.4's `Imitate`, `Project` and `Constrain`: the rules a record or a unifier settles

`Imitate` and `Project` replace a constraint `X ▷? t` by a record `X := M` and apply it — `Imitate`
with `M` the public symbol applied to fresh variables, `Project` with `M` an environment rule's
recipe. What both ask of the assignment is that it read the record as an equation already,
`θ(X) = Mθ`, which is how the step was guessed: `Procedure/Witness.lean`'s `xDed_ded_cases` splits a
constraint's derivation between the two, handing `Imitate` the recipes of the fresh variables and
`Project` the rule. `Constrain` solves an equality constraint by unification, and what it asks is
the same in the first-order direction: the assignment absorbs the unifier.

So the assignment does not move, and what is left is the bookkeeping the other rules' lemmas do:
the step applies, the assignment survives it, and the measure does not rise — for `Constrain` it
*drops*, on the fourth component, there being one equality constraint fewer. The two inclusions the
third component asks for are `Procedure/Reduce.lean`'s.

`lem:comp_imitate` is `Imitate`'s own plank of §4.4's completeness.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## The parameters and the levels the rules that resolve a constraint leave alone -/

section Pars

/-- **The parameters `Imitate` leaves alone**: the constraints it inserts have none and the record
it leaves behind has none either, so the assignment of recipes stays well formed. -/
theorem xPars_imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)} :
    xPars (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)
      = xPars (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) := by
  rw [xPars_eq_of_par_none (it := XItem.solSo X (Term.app f hf fun i => Term.var (Xs i))) rfl
      (Γ₁ ++ List.ofFn fun i => XItem.ded (Xs i) (ts i)) Γ₂,
    xPars_eq_of_par_none (it := XItem.ded X (fun j => Term.app f hf fun i => ts i j)) rfl Γ₁ Γ₂,
    xPars_append, xPars_append,
    xPars_eq_empty (Γ := List.ofFn fun i => XItem.ded (Xs i) (ts i)) (fun it hit => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hit
      rfl),
    Set.union_empty]
  exact (xPars_append ..).symm

variable [DecidableEq (Sigma α)]

/-- **The arity of every constraint `Imitate` leaves but the one it resolves**, in the sharp form
`xLevelsOk_imitate` weakens. -/
theorem dedLevel_imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)} {p : Sigma α}
    (hp : p ≠ (⟨τ, X⟩ : Sigma α)) (hXs : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ≠ p) :
    dedLevel (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)) p
      = dedLevel (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) p := by
  have hsys : Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
      XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂
      = Γ₁ ++ ((List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        [XItem.solSo X (Term.app f hf fun i => Term.var (Xs i))]) ++ Γ₂ := by simp
  rw [dedLevel_forall₂ (forall₂_substSo _ _) p, hsys]
  refine dedLevel_replace_block (it := XItem.ded X (fun j => Term.app f hf fun i => ts i j)) rfl
    (by simpa [XItem.dedVar] using fun hc => hp hc.symm) fun jt hjt => ?_
  rcases List.mem_append.mp hjt with hj | hj
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
    exact ⟨rfl, by simpa [XItem.dedVar] using hXs i⟩
  · obtain rfl : jt = XItem.solSo (ι := ι) X (Term.app f hf fun i => Term.var (Xs i)) := by
      simpa using hj
    exact ⟨rfl, by simp [XItem.dedVar]⟩

end Pars

section Levels

variable [Kinds S] [DecidableEq (Sigma α)] {μ : Subst S α α}

/-- **The levels `Project` leaves alone**, which is the `hlev` hypothesis of its lemma: no parameter
moves (`parLevel_project`), and the only constraint whose arity changes is the one the step
resolves — the new system does not introduce it at all, its item being a record now. -/
theorem xLevelsOk_project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {t₀ : Val S α ι τ}
    {M : Term S α τ} {xs : List (Sigma α)} (hwf : XSysWF (Γ₁ ++ XItem.ded X t₀ :: Γ₂)) :
    XLevelsOk (Γ₁ ++ XItem.ded X t₀ :: Γ₂)
      (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++ xRecordsFo xs μ) := by
  refine ⟨fun q => parLevel_project q, fun p hp hp' => ?_⟩
  by_cases hpX : p = (⟨τ, X⟩ : Sigma α)
  · subst hpX
    refine absurd hp' ?_
    rw [xDed_append, xDed_substFo, xDed_substSo,
      xDed_eq_of_dedVar_none (it := XItem.solSo X M) rfl Γ₁ Γ₂]
    intro hc
    rcases hc with hc | hc
    · obtain ⟨h1, h2⟩ := not_mem_xDed_of_dedVar (it := XItem.ded X t₀) hwf rfl
      rw [xDed_append] at hc
      exact hc.elim h1 h2
    · obtain ⟨jt, hjt, hdv⟩ := List.mem_map.mp hc
      exact (dedVar_ne_of_mem_records _ jt hjt).2 hdv
  · exact dedLevel_project hpX

/-- **And the levels `Imitate` leaves alone**: its block publishes nothing and the constraints it
inserts are fresh, so no old constraint gains arity — and the one it resolves, again, is no longer a
constraint at all. -/
theorem xLevelsOk_imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hwf : XSysWF (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hXs : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉
      xVars (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)) :
    XLevelsOk (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
      (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)) := by
  classical
  set M₀ := (Term.app f hf fun i => Term.var (Xs i)) with hM₀
  set t₀ : Val S α ι τ := (fun j => Term.app f hf fun i => ts i j) with ht₀
  set Δ : XSystem S α ι :=
    (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++ [XItem.solSo X M₀] with hΔ
  have hsys : Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++ XItem.solSo X M₀ :: Γ₂
      = Γ₁ ++ Δ ++ Γ₂ := by simp [hΔ]
  have hpar : ∀ jt ∈ Δ, XItem.par jt = none := by
    intro jt hjt
    rcases List.mem_append.mp hjt with h | h
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
      rfl
    · obtain rfl : jt = XItem.solSo X M₀ := by simpa using h
      rfl
  refine ⟨fun q => ?_, fun p hp hp' => ?_⟩
  · rw [parLevel_forall₂ (List.Forall₂.imp (fun _ _ hit => hit.1) (forall₂_substSo _ _)) q, hsys,
      parLevel_replace_block (it := XItem.ded X t₀) rfl hpar q]
  -- an old constraint is none of the fresh ones
  have hne : ∀ jt ∈ Δ, XItem.par jt = none ∧ XItem.dedVar jt ≠ some p := by
    intro jt hjt
    refine ⟨hpar jt hjt, ?_⟩
    rcases List.mem_append.mp hjt with h | h
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
      intro hc
      rw [XItem.dedVar, Option.some.injEq] at hc
      exact hXs i (hc ▸ mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ hp)))
    · obtain rfl : jt = XItem.solSo X M₀ := by simpa using h
      simp [XItem.dedVar]
  rw [dedLevel_forall₂ (forall₂_substSo _ _) p, hsys]
  by_cases hpX : p = (⟨τ, X⟩ : Sigma α)
  · subst hpX
    refine absurd hp' ?_
    rw [xDed_substSo, hsys, xDed_append, xDed_append]
    intro hc
    obtain ⟨h1, h2⟩ := not_mem_xDed_of_dedVar (it := XItem.ded X t₀) hwf rfl
    rcases hc with (hc | hc) | hc
    · exact h1 hc
    · obtain ⟨jt, hjt, hdv⟩ := List.mem_map.mp hc
      exact (hne jt hjt).2 hdv
    · exact h2 hc
  · exact dedLevel_replace_block (it := XItem.ded X t₀) rfl
      (by simpa [XItem.dedVar] using fun hc => hpX hc.symm) hne

/-- **And the fresh constraints get the arity of the one the step resolves**: the block sits where
that constraint stood, so the parameters published before them are the same. -/
theorem dedLevel_imitate_fresh {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hwf : XSysWF (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hXs : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉
      xVars (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (i : Fin (S.arity f)) :
    dedLevel (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂))
        (⟨S.argSort f i, Xs i⟩ : Sigma α)
      = dedLevel (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
        (⟨τ, X⟩ : Sigma α) := by
  have hsys : Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
      XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂
      = Γ₁ ++ ((List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        [XItem.solSo X (Term.app f hf fun i => Term.var (Xs i))]) ++ Γ₂ := by simp
  have hfresh₁ : (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉ xDed Γ₁ := fun hc =>
    hXs i (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _
      (by rw [xDed_append]; exact Or.inl hc))))
  have hXnot : (⟨τ, X⟩ : Sigma α) ∉ xDed Γ₁ :=
    (not_mem_xDed_of_dedVar (it := XItem.ded X (fun j => Term.app f hf fun i => ts i j)) hwf
      rfl).1
  rw [dedLevel_forall₂ (forall₂_substSo _ _) _, hsys, dedLevel_append_ded hXnot]
  refine dedLevel_append_block (fun jt hjt => ?_) hfresh₁ ?_
  · rcases List.mem_append.mp hjt with hj | hj
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hj
      rfl
    · obtain rfl : jt = XItem.solSo (ι := ι) X (Term.app f hf fun i => Term.var (Xs i)) := by
        simpa using hj
      rfl
  · refine List.mem_map.mpr ⟨XItem.ded (Xs i) (ts i), ?_, rfl⟩
    exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

end Levels

/-! ## The data the derivation's inversion hands `Imitate` -/

section ImitateData

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The data `Imitate`'s lemma asks of the assignment.** The constraint's derivation applies the
symbol to recipes that derive the arguments' values — `xDed_ded_cases`'s second case — and the
step's fresh variables are given exactly those recipes. The extension is invisible to the old
system, and each new constraint's condition is one of those sub-derivations, legal at the position
the step inserts it at because its recipe is an argument of the one the constraint already had. -/
theorem exists_imitate_data {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {Ns : (i : Fin (S.arity f)) → Term S α (S.argSort f i)}
    (hrc : RcOk rc (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hsat : XSatBy E R false rc lv
      (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hXs : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉
      xVars (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hXsnd : ∀ i j, (⟨S.argSort f i, Xs i⟩ : Sigma α) = ⟨S.argSort f j, Xs j⟩ → i = j)
    (hNs : rc τ X = Term.app f hf Ns)
    (hded : ∀ i, XDed (xFacts rc lv
      (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
      (Ns i) (Val.isubst lv (ts i))) :
    ∃ rc₁ : Subst S α α,
      (∀ p ∈ xVars (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂),
        rc₁ p.1 p.2 = rc p.1 p.2) ∧
      (∀ p : Sigma α, (∀ i, p ≠ (⟨S.argSort f i, Xs i⟩ : Sigma α)) →
        rc₁ p.1 p.2 = rc p.1 p.2) ∧
      RcOk rc₁ (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) ∧
      rc₁ τ X = Term.app f hf (fun i => rc₁ (S.argSort f i) (Xs i)) ∧
      ∀ i, XItemOk E R false rc₁ lv
        (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) Γ₁
        (XItem.ded (Xs i) (ts i)) := by
  classical
  set Γ : XSystem S α ι := Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂
    with hΓ
  -- the constraint's own legality, which its arguments inherit
  have hlegX : XRecipe Γ₁ (rc τ X) := (hsat.ok_of_eq hΓ).1
  refine ⟨updFam rc (fun i => S.argSort f i) Xs Ns, fun p hp => ?_, fun p hp => ?_, ?_, ?_,
    fun i => ?_⟩
  · exact updFam_of_not_mem fun i hc => hXs i (hc ▸ hp)
  · exact updFam_of_not_mem fun i hc => hp i hc.symm
  · intro q hq
    rw [updFam_of_not_mem fun i hc =>
      hXs i (hc ▸ mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xPars_subset_xBound _ hq)))]
    exact hrc q hq
  · have hX : (⟨τ, X⟩ : Sigma α) ∈ xVars Γ :=
      mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _
        (List.mem_map.mpr ⟨_, List.mem_append_right _ (List.mem_cons_self ..), rfl⟩)))
    rw [updFam_of_not_mem fun i hc => hXs i (hc ▸ hX), hNs]
    exact congrArg _ (funext fun i => (updFam_of_mem hXsnd i).symm)
  · -- the new constraint: its recipe is an argument of the old one, and it derives the value
    have hval : updFam rc (fun i => S.argSort f i) Xs Ns (S.argSort f i) (Xs i) = Ns i :=
      updFam_of_mem hXsnd i
    simp only [XItemOk, hval]
    refine ⟨⟨fun g hg => hlegX.1 g ?_, fun p hp => ?_⟩, ?_⟩
    · rw [hNs]
      exact Occurs.arg Ns i hg
    · refine hlegX.2 ?_
      rw [hNs, Finset.mem_coe, Term.varFinset_app, Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ i, Finset.mem_coe.mp hp⟩
    · have hfacts : xFacts (updFam rc (fun i => S.argSort f i) Xs Ns) lv Γ = xFacts rc lv Γ :=
        xFacts_congr_rc fun it hit p hp =>
          updFam_of_not_mem fun k hc =>
            hXs k (hc ▸ mem_xVars_of_mem_recipeVars hit hp)
      rw [hfacts]
      exact hded i

end ImitateData

section Imitate

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The thesis' `Imitate` lemma**: the step applies, the assignment survives it, and the measure
does not rise. The assignment does not move — the record is one it already reads as an equation
(`hX`), which is how the step was guessed — and the new constraints' own conditions are what the
derivation's inversion hands over (`hnew`). -/
theorem comp_imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    (hf : S.resSort f = τ) (hpub : Kinds.Pub f)
    (Xs : (i : Fin (S.arity f)) → α (S.argSort f i))
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hwf : XSysWF (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hXs : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉
      xVars (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hXsnd : ∀ i j, (⟨S.argSort f i, Xs i⟩ : Sigma α) = ⟨S.argSort f j, Xs j⟩ → i = j)
    (hX : rc τ X = Term.app f hf fun i => rc _ (Xs i))
    (hnew : ∀ i, XItemOk E R false rc lv
      (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) Γ₁
      (XItem.ded (Xs i) (ts i)))
    (hfin : RFinite (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) rc lv)
    (hfin' : RFinite (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
      (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)) rc lv)
    {e : Option ((υ : S.Srt) × Term S α υ)}
    (hstrat : XTotStratBut (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) e)
    (hstrat' : e = none →
      XTotStratSys (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
      (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)))
    (hlev : XLevelsOk (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
      (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)))
    (hsat : XSatBy E R false rc lv
      (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)) :
    XStep (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
        (some (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
          (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
            XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂))) ∧
      XSatBy E R false rc lv (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
          (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
            XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)) ∧
      (e = none → MeasLe R (measOf R rc lv
            (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
              (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
                XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)))
          (measOf R rc lv (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)) ∧
        rFun (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
              (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
                XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)) rc lv
          ≤ rFun (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) rc lv) ∧
      ∀ (k : ℕ) (Ψ : XSystem S α ι) (υ : S.Srt) (u : Val S α ι υ),
        rStar (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
              (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
                XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)) rc lv
            (xFactsAway (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
              (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
                XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)) k
              (eSubst (oneSubst X (Term.app f hf fun i => Term.var (Xs i))) e))
            (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i))) Ψ) u
          ⊆ quadSubst (oneSubst X (Term.app f hf fun i => Term.var (Xs i))) Term.idSubst ''
              rStar (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) rc lv
                (xFactsAway
                  (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) k e) Ψ u := by
  -- the record is one the assignment reads as an equation
  have hrcabs : compSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i))) rc = rc := by
    funext υ y
    by_cases hy : (⟨υ, y⟩ : Sigma α) = ⟨τ, X⟩
    · obtain rfl : υ = τ := congrArg Sigma.fst hy
      obtain rfl : y = X := by simpa using hy
      rw [compSo, oneSubst_self, Term.subst_app, hX]
      exact congrArg _ (funext fun i => Term.subst_var ..)
    · rw [compSo, oneSubst_of_ne X _ y hy, Term.subst_var]
  -- the resolved variable is not a parameter, so the record fixes the parameters
  have hXd : (⟨τ, X⟩ : Sigma α)
      ∈ xDed (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) :=
    List.mem_map.mpr ⟨_, List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
  have hparsmod := xPars_imitate (Γ₁ := Γ₁) (Γ₂ := Γ₂) (X := X) (hf := hf) (Xs := Xs) (ts := ts)
  have hparsρ : ∀ p ∈ xPars (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
      XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂),
      oneSubst X (Term.app f hf fun i => Term.var (Xs i)) p.1 p.2 = Term.var p.2 := by
    intro p hp
    refine oneSubst_of_ne X _ p.2 fun hc => hwf.not_mem_xDed ?_ hXd
    rw [← hparsmod]
    exact hc ▸ hp
  have hparsΓ : ∀ p ∈ xPars (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂),
      oneSubst X (Term.app f hf fun i => Term.var (Xs i)) p.1 p.2 = Term.var p.2 := by
    intro p hp
    refine hparsρ p ?_
    rw [hparsmod]
    exact hp
  refine ⟨.imitate hf hpub Xs ts hXs hXsnd,
    XSatBy.imitate hf (fun p _ => rfl) hX hnew hsat, fun he => ⟨?_, ?_⟩,
    fun k Ψ υ u => ?_⟩
  · subst he
    exact measLe_imitate hfin hfin' (xTotStratSys_of_but_none hwf hstrat) (hstrat' rfl) hlev
      hrcabs (xFactsStrat_imitate (xTotStratSys_of_but_none hwf hstrat) hparsρ)
      (fun _ _ _ _ h => eqn_mem_imitate h)
  · subst he
    exact rFun_le_of_step hlev hfin hfin' hrcabs rfl
      (xFactsStrat_imitate (xTotStratSys_of_but_none hwf hstrat) hparsρ)
      (fun _ _ _ _ h => eqn_mem_imitate h)
  · exact rStar_le_of_step_simple (μ := Term.idSubst) (Ψ := Ψ)
      (Ψ' := xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i))) Ψ) hlev hrcabs
      (compFo_id lv) (xFactsAway_imitate_but hwf hstrat hlev hparsΓ hparsρ)
      fun _ _ _ _ h => h

end Imitate

/-! ## Project -/

section Project

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {μ : Subst S α α}

/-- **The thesis' `Project` lemma**: the step applies, the assignment survives it, and the measure
does not rise. The rule's premises are its own — they are the thesis' side conditions and §4.1's
conventions on the unifier — and what the lemma asks beyond them is that the assignment read the
record as an equation (`hXrec`), which is what the derivation's inversion gives when the constraint
is met by a rule, and that it absorb the unifier (`hlv`). -/
theorem comp_project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {M : Term S α τ}
    {t : Val S α ι τ} {f : S.Op} (hf : S.resSort f = τ)
    (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)) {xs : List (Sigma α)}
    (hwf : XSysWF (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hrule : XRule (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) M t)
    (hleg : XRecipeOpen Γ₁ M) (hXM : (⟨τ, X⟩ : Sigma α) ∉ M.varFinset)
    (hcovt : Val.vars t ⊆ xCovered Γ₁)
    (hunif : Val.isubst (diag μ) t
      = Val.isubst (diag μ) (fun j => Term.app f hf fun i => ts i j))
    (hμ : FoOk μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ Val.vars t ∪ Val.vars (fun j => Term.app f hf fun i => ts i j))
    (hxsnd : xs.Nodup)
    (hxsfresh : ∀ p ∈ xs,
      p ∉ xIntro (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧
      q ∉ xSolved (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ Val.vars t ∪ Val.vars (fun j => Term.app f hf fun i => ts i j : Val S α ι τ))
    (hmgu : ∀ i : ι, Mgu μ [(⟨τ, t i, Term.app f hf fun k => ts k i⟩ : Rule S α)])
    (hXrec : rc τ X = M.subst rc) (hlv : compFo μ lv = lv)
    (hfin : RFinite (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) rc lv)
    (hfin' : RFinite (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
      ++ xRecordsFo xs μ) rc lv)
    {e : Option ((υ : S.Srt) × Term S α υ)}
    (hstrat : XTotStratBut (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) e)
    (hstrat' : e = none → XTotStratSys
      (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++ xRecordsFo xs μ))
    (hlev : XLevelsOk (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
      (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++ xRecordsFo xs μ))
    (hsat : XSatBy E R false rc lv
      (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)) :
    XStep (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
        (some (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
          ++ xRecordsFo xs μ)) ∧
      XSatBy E R false rc lv (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
          ++ xRecordsFo xs μ) ∧
      (e = none → MeasLe R (measOf R rc lv
            (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
              ++ xRecordsFo xs μ))
          (measOf R rc lv (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)) ∧
        rFun (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
              ++ xRecordsFo xs μ) rc lv
          ≤ rFun (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) rc lv) ∧
      ∀ (k : ℕ) (Ψ : XSystem S α ι) (υ : S.Srt) (u : Val S α ι υ),
        rStar (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
              ++ xRecordsFo xs μ) rc lv
            (xFactsAway (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
              ++ xRecordsFo xs μ) k (eSubst (oneSubst X M) e))
            (xSubstSo (oneSubst X M) Ψ) u
          ⊆ quadSubst (oneSubst X M) μ ''
              rStar (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) rc lv
                (xFactsAway
                  (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) k e) Ψ u := by
  -- the record is one the assignment reads as an equation
  have hrcabs : compSo (oneSubst X M) rc = rc := by
    funext υ y
    by_cases hy : (⟨υ, y⟩ : Sigma α) = ⟨τ, X⟩
    · obtain rfl : υ = τ := congrArg Sigma.fst hy
      obtain rfl : y = X := by simpa using hy
      rw [compSo, oneSubst_self, hXrec]
    · rw [compSo, oneSubst_of_ne X M y hy, Term.subst_var]
  -- the resolved variable is not a parameter, so the record fixes the parameters
  have hXd : (⟨τ, X⟩ : Sigma α)
      ∈ xDed (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) :=
    List.mem_map.mpr ⟨_, List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
  have hparsmod : xPars (Γ₁ ++ XItem.solSo X M :: Γ₂)
      = xPars (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) := by
    rw [xPars_eq_of_par_none (it := XItem.solSo X M) rfl Γ₁ Γ₂,
      xPars_eq_of_par_none (it := XItem.ded X (fun j => Term.app f hf fun i => ts i j)) rfl Γ₁ Γ₂]
  have hparsρ : ∀ p ∈ xPars (Γ₁ ++ XItem.solSo X M :: Γ₂),
      oneSubst X M p.1 p.2 = Term.var p.2 := by
    intro p hp
    refine oneSubst_of_ne X M p.2 fun hc => hwf.not_mem_xDed ?_ hXd
    rw [← hparsmod]
    exact hc ▸ hp
  have hparsΓ : ∀ p ∈ xPars (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂),
      oneSubst X M p.1 p.2 = Term.var p.2 := by
    intro p hp
    refine hparsρ p ?_
    rw [hparsmod]
    exact hp
  refine ⟨.project hf ts hrule hleg hXM hcovt hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars
      hmgu,
    XSatBy.project xs hXrec hlv hμ hsat, fun he => ⟨?_, ?_⟩, fun k Ψ υ u => ?_⟩
  · subst he
    exact measLe_project hlv hrcabs hfin hfin' (xTotStratSys_of_but_none hwf hstrat)
      (hstrat' rfl) hlev
      (xFactsStrat_project (xTotStratSys_of_but_none hwf hstrat) hparsρ)
      (fun _ _ _ _ h => eqn_mem_project h)
  · subst he
    exact rFun_le_of_step hlev hfin hfin' hrcabs hlv
      (xFactsStrat_project (xTotStratSys_of_but_none hwf hstrat) hparsρ)
      (fun _ _ _ _ h => eqn_mem_project h)
  · exact rStar_le_of_step_simple (Ψ := Ψ) (Ψ' := xSubstSo (oneSubst X M) Ψ) hlev hrcabs hlv
      (xFactsAway_project_but hwf hstrat hlev hparsΓ hparsρ)
      fun _ _ _ _ h => h

end Project

/-! ## Constrain -/

section Constrain

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {μ : Subst S α α}

/-- **The thesis' `Constrain` lemma**: the step applies, the assignment survives it, and the
measure *drops* — one equality constraint fewer, the first three components not rising. What the
lemma asks beyond the rule's own premises is that the assignment absorb the unifier (`hlv`), which
is how the step was guessed, and that the value it normalises be normal under it (`hnorm`). -/
theorem comp_constrain {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {u v : Val S α ι τ}
    {xs : List (Sigma α)}
    (hunif : Val.isubst (diag μ) u = Val.isubst (diag μ) v)
    (hμ : FoOk μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ Val.vars u ∪ Val.vars v) (hxsnd : xs.Nodup)
    (hxsfresh : ∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ XItem.eq u v :: Γ₂))
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧
      q ∉ xSolved (Γ₁ ++ XItem.eq u v :: Γ₂))
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ Val.vars u ∪ Val.vars v)
    (hmgu : ∀ i : ι, Mgu μ [(⟨τ, u i, v i⟩ : Rule S α)])
    (hlv : compFo μ lv = lv) (hnorm : ∀ i : ι, Normal R (Val.isubst lv u i))
    (hfin : RFinite (Γ₁ ++ XItem.eq u v :: Γ₂) rc lv)
    (hfin' : RFinite (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) rc lv)
    (hstrat : XTotStratSys (Γ₁ ++ XItem.eq u v :: Γ₂))
    (hstrat' : XTotStratSys (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ))
    (hsat : XSatBy E R false rc lv (Γ₁ ++ XItem.eq u v :: Γ₂)) :
    XMainStep R (Γ₁ ++ XItem.eq u v :: Γ₂)
        (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) ∧
      XSatBy E R false rc lv (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) ∧
      MeasLt R (measOf R rc lv (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ))
        (measOf R rc lv (Γ₁ ++ XItem.eq u v :: Γ₂)) ∧
      rFun (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) rc lv
        ≤ rFun (Γ₁ ++ XItem.eq u v :: Γ₂) rc lv :=
  ⟨.constrain hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars hmgu,
    XSatBy.constrain xs hlv hμ hnorm hsat,
    measLt_constrain hlv hfin hfin' hstrat hstrat' (xFactsStrat_constrain hstrat)
      (fun _ _ _ _ h => eqn_mem_constrain h),
    rFun_le_of_step xLevelsOk_constrain hfin hfin' rfl hlv (xFactsStrat_constrain hstrat)
      fun _ _ _ _ h => eqn_mem_constrain h⟩

end Constrain


/-! ## `lem:comp_prio`'s second case

When nothing is missing an equation any more and every first-order term of the system is already
`R`-reduced — the thesis' `t(λ,Σ) = ∅` — a pre-resolved satisfied system that is not *resolved*
owes an equality constraint (`exists_eq_of_not_resolved`). Its two sides being reduced, the solution
makes them **equal**, not merely convertible (`eq_of_conv_of_normal`, where `R` is the convergent
presentation of `E`), so they pose a unification problem — and `Constrain` is the rule that solves
it. -/

section Prio

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι]
  {E R : Rules S α} {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The equality constraint a reduced system still owes**, with the two sides' values made equal
by the solution: the unification problem `Constrain` solves. Which unifier of it the construction
records is left to `exists_constrain_of_unifier`. -/
theorem exists_eq_isubst_of_not_resolved {Γ : XSystem S α ι}
    (hER : ∀ p ∈ E, Conv R p.lhs p.rhs) (hconf : Confluent R)
    (hsat : XSatBy E R false rc lv Γ) (hpre : XPreResolved Γ) (hres : ¬ XResolved E R Γ)
    (hnorm : tMulti R lv Γ = 0) :
    ∃ (Γ₁ Γ₂ : XSystem S α ι) (τ : S.Srt) (u v : Val S α ι τ),
      Γ = Γ₁ ++ XItem.eq u v :: Γ₂ ∧ (∀ jt ∈ Γ₁, ¬ XItem.IsEq jt) ∧
      (∀ i : ι, Normal R (Val.isubst lv u i)) ∧ Val.isubst lv u = Val.isubst lv v := by
  obtain ⟨Γ₁, Γ₂, τ, u, v, rfl, hnoEq⟩ := exists_eq_of_not_resolved hpre hsat hres
  have hmem : XItem.eq u v ∈ Γ₁ ++ XItem.eq u v :: Γ₂ :=
    List.mem_append_right _ (List.mem_cons_self ..)
  -- both its sides are reduced, so the solution makes them equal, not merely convertible
  have hnu : ∀ i : ι, Normal R (Val.isubst lv u i) := fun i =>
    normal_of_tMulti_eq_zero hnorm hmem (q := ⟨τ, u⟩) (by simp [XItem.measVals]) i
  have hnv : ∀ i : ι, Normal R (Val.isubst lv v i) := fun i =>
    normal_of_tMulti_eq_zero hnorm hmem (q := ⟨τ, v⟩) (by simp [XItem.measVals]) i
  have heqv : Val.Eqv E (Val.isubst lv u) (Val.isubst lv v) := hsat.ok_of_eq rfl
  exact ⟨Γ₁, Γ₂, τ, u, v, rfl, hnoEq, hnu,
    funext fun i => eq_of_conv_of_normal hER hconf (heqv i) (hnu i) (hnv i)⟩

section Unifier

variable [Subsingleton ι]

/-- **The `Constrain` step, read at a given unifier**: everything the second case of the progression
lemma concludes, at a given most general unifier of the two values and a given listing of its
support. Splitting the case here leaves the *choice* of unifier to the caller — the abstract one
`exists_unifier_of_isubst_eq` builds, or the one §2.2's algorithm computes, which is what a
derivation the enumerators make has to record. This is `lem:comp_constrain`, the rule's own plank of
§4.4's completeness. -/
theorem exists_constrain_of_unifier {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {u v : Val S α ι τ}
    {μ : Subst S α α} {xs : List (Sigma α)} (hwf : XSysWF (Γ₁ ++ XItem.eq u v :: Γ₂))
    (hrc : RcOk rc (Γ₁ ++ XItem.eq u v :: Γ₂))
    (hstrat : XTotStratSys (Γ₁ ++ XItem.eq u v :: Γ₂))
    (hsep : ∀ p ∈ xValVars (Γ₁ ++ XItem.eq u v :: Γ₂), p ∉ xIntro (Γ₁ ++ XItem.eq u v :: Γ₂))
    (i₀ : ι) (hsat : XSatBy E R false rc lv (Γ₁ ++ XItem.eq u v :: Γ₂))
    (hnu : ∀ i : ι, Normal R (Val.isubst lv u i))
    (hunif : Val.isubst (diag μ) u = Val.isubst (diag μ) v)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ Val.vars u ∪ Val.vars v) (hnd : xs.Nodup)
    (himg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs)
    (hvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ Val.vars u ∪ Val.vars v)
    (hlv : compFo μ lv = lv) (hmgu : ∀ i : ι, Mgu μ [(⟨τ, u i, v i⟩ : Rule S α)]) :
    FoOk μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ∧
      (∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ XItem.eq u v :: Γ₂)) ∧
      (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧
        q ∉ xSolved (Γ₁ ++ XItem.eq u v :: Γ₂)) ∧
      XMainStep R (Γ₁ ++ XItem.eq u v :: Γ₂)
        (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) ∧
      RcOk rc (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) ∧
      XSatBy E R false rc lv (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) ∧
      MeasLt R (measOf R rc lv (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ))
        (measOf R rc lv (Γ₁ ++ XItem.eq u v :: Γ₂)) ∧
      rFun (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) rc lv
        ≤ rFun (Γ₁ ++ XItem.eq u v :: Γ₂) rc lv := by
  have hmem : XItem.eq u v ∈ Γ₁ ++ XItem.eq u v :: Γ₂ :=
    List.mem_append_right _ (List.mem_cons_self ..)
  have hfin : RFinite (Γ₁ ++ XItem.eq u v :: Γ₂) rc lv := rFinite_all i₀ _ rc lv
  have hfin' : ∀ Δ : XSystem S α ι, XMainStep R (Γ₁ ++ XItem.eq u v :: Γ₂) Δ →
      RFinite Δ rc lv := fun Δ _ => rFinite_all i₀ Δ rc lv
  -- the bookkeeping: what the unifier moves is a variable of the two sides, which `hsep` frees
  have hval : ∀ p ∈ Val.vars u ∪ Val.vars v,
      p ∈ xValVars (Γ₁ ++ XItem.eq u v :: Γ₂) := by
    rintro p (hp | hp)
    · exact Set.mem_biUnion hmem (Set.mem_union_left _ hp)
    · exact Set.mem_biUnion hmem (Set.mem_union_right _ hp)
  have hfresh : ∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ XItem.eq u v :: Γ₂) :=
    fun p hp => hsep p (hval p (hxs p hp))
  have hfo : FoOk μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) := fun p hp =>
    hsupp p fun hc => hfresh p hc (xIntro_constrain_subset (xSolved_subset_xIntro _ hp))
  have hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧
      q ∉ xSolved (Γ₁ ++ XItem.eq u v :: Γ₂) :=
    fun p hp q hq => ⟨himg p hp q hq, fun hc => hsep q (hval q (hvars p hp q hq))
      (xSolved_subset_xIntro _ hc)⟩
  -- and the rule's own lemma does the rest
  have hstep : XMainStep R (Γ₁ ++ XItem.eq u v :: Γ₂)
      (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) :=
    .constrain hunif hfo hsupp hxs hnd hfresh hμimg hvars hmgu
  obtain ⟨-, hsat', hlt, hle⟩ :=
    comp_constrain hunif hfo hsupp hxs hnd hfresh hμimg hvars hmgu hlv hnu hfin (hfin' _ hstep)
      hstrat (xTotStratSys_constrain hwf (hwf.constrain hnd hfresh) hstrat) hsat
  -- the step publishes the parameters the system published, so the recipes stay legal
  have hpars : xPars (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ)
      = xPars (Γ₁ ++ XItem.eq u v :: Γ₂) := by
    rw [xPars_append, xPars_xRecordsFo, Set.union_empty, xPars_substFo, xPars_append,
      xPars_append, xPars_cons_of_par_none rfl, xPars_nil, Set.union_empty,
      xPars_append, xPars_cons_of_par_none rfl]
  exact ⟨hfo, hfresh, hμimg, hstep, RcOk.mono hpars.subset hrc, hsat', hlt, hle⟩

section Abstract

variable [Nonempty ι]

/-- **The second case of the progression lemma**: a system whose terms are all reduced and which is
pre-resolved and satisfied but not resolved admits a `Constrain` step — the assignment survives it,
the measure drops, and nothing becomes missing. `hsep` is the same price as `Fail`'s, §4.1's
separation of the kinds of variable at the variables the unifier moves, and `hfin'` is `RFinite` at
the successor, which §4.5's counting gives for every reachable system.

The unifier it records is the abstract one; `exists_constrain_of_unifier` is the same case with
that choice left open. -/
theorem exists_constrain_of_not_resolved {Γ : XSystem S α ι}
    (hER : ∀ p ∈ E, Conv R p.lhs p.rhs) (hconf : Confluent R) (hwf : XSysWF Γ)
    (hrc : RcOk rc Γ)
    (hstrat : XTotStratSys Γ) (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ) (i₀ : ι)
    (hsat : XSatBy E R false rc lv Γ) (hpre : XPreResolved Γ) (hres : ¬ XResolved E R Γ)
    (hnorm : tMulti R lv Γ = 0) :
    ∃ (Γ₁ Γ₂ : XSystem S α ι) (τ : S.Srt) (u v : Val S α ι τ) (μ : Subst S α α)
      (xs : List (Sigma α)), Γ = Γ₁ ++ XItem.eq u v :: Γ₂ ∧
      Val.isubst (diag μ) u = Val.isubst (diag μ) v ∧
      FoOk μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ∧
      (∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2) ∧
      (∀ p ∈ xs, p ∈ Val.vars u ∪ Val.vars v) ∧ xs.Nodup ∧
      (∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ XItem.eq u v :: Γ₂)) ∧
      (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧ q ∉ xSolved (Γ₁ ++ XItem.eq u v :: Γ₂)) ∧
      (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ Val.vars u ∪ Val.vars v) ∧
      (∀ i : ι, Mgu μ [(⟨τ, u i, v i⟩ : Rule S α)]) ∧
      XMainStep R Γ (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) ∧
      RcOk rc (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) ∧
      XSatBy E R false rc lv (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) ∧
      MeasLt R (measOf R rc lv (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ))
        (measOf R rc lv Γ) ∧
      rFun (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) rc lv ≤ rFun Γ rc lv := by
  classical
  obtain ⟨Γ₁, Γ₂, τ, u, v, rfl, -, hnu, heq⟩ :=
    exists_eq_isubst_of_not_resolved hER hconf hsat hpre hres hnorm
  -- which with one index is a unification problem, and the assignment absorbs its solution
  obtain ⟨μ, xs, hunif, hsupp, hxs, hnd, himg, hvars, hlv, hmgu⟩ :=
    exists_unifier_of_isubst_eq heq
  obtain ⟨hfo, hfresh, hμimg, hstep, hrc', hsat', hlt, hle⟩ :=
    exists_constrain_of_unifier hwf hrc hstrat hsep i₀ hsat hnu hunif hsupp hxs hnd himg hvars
      hlv hmgu
  exact ⟨Γ₁, Γ₂, τ, u, v, μ, xs, rfl, hunif, hfo, hsupp, hxs, hnd, hfresh, hμimg, hvars,
    hmgu, hstep, hrc', hsat', hlt, hle⟩

end Abstract

end Unifier

end Prio

end Procedure
