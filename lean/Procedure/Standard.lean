import Procedure.Deduc

/-!
# §4.3.5: the derivations that follow a main rule

A *standard* derivation applies the pre-resolution rules as soon as they apply, so every main rule
is followed by a maximal run of `Coalesce`, `Imitate` and `Project`. §4.3.5 controls those runs, and
the first thing it needs is the other half of Lemma 4.15: when a system has **one** term that is not
pre-resolved, and one constraint asking for it, a pre-resolution step leaves only *strict* subterms
of it not pre-resolved. Two of the three rules can then apply — `Coalesce` needs two constraints on
the same term, which the hypothesis forbids — and for `Project` the strictness comes from the
unifier:
its support lies in the variables of two terms, *neither of which is a variable*, so its images are
instances of strict subterms.

This is where the encoding departs from the thesis' order: the statement is §4.3.1's, but its proof
needs to know that a variable is bound once, which here is well-formedness (§4.3.3) rather than a
property of sets. And "the value of an environment rule is not a variable" has to be read component
by component, because a value is a family of terms.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## Strict subterms of a value -/

section Strict

/-- A proper subterm below a node is a proper subterm. -/
theorem IsProperSubterm.of_subOrSelf {τ₁ τ₂ τ₃ : S.Srt} {a : Term S α τ₁} {b : Term S α τ₂}
    {c : Term S α τ₃} (hab : SubOrSelf a b) (hbc : IsProperSubterm b c) :
    IsProperSubterm a c := by
  cases hab with
  | refl _ => exact hbc
  | proper hp => exact hp.trans hbc

/-- A node of a term's dag is the term itself or one of its proper subterms. -/
theorem subOrSelf_of_mem_subterms : ∀ {τ : S.Srt} {t : Term S α τ}
    {q : (υ : S.Srt) × Term S α υ}, q ∈ t.subterms → SubOrSelf q.2 t
  | _, .var x, q, hq => by
    obtain rfl : q = ⟨_, Term.var x⟩ := hq
    exact .refl _
  | _, .app f hf ts, q, hq => by
    rcases hq with rfl | hq
    · exact .refl _
    · rw [Set.mem_iUnion] at hq
      obtain ⟨i, hi⟩ := hq
      exact SubOrSelf.proper (IsProperSubterm.of_subOrSelf (subOrSelf_of_mem_subterms hi)
        (IsProperSubterm.direct hf ts i))

/-- The **strict** subterms of the values of `T`, component by component: the thesis' `sst(T)`. -/
def termSubsStrict (T : Set (XVal S α ι)) : Set ((τ : S.Srt) × Term S α τ) :=
  {q | ∃ t ∈ T, ∃ i : ι, IsProperSubterm q.2 (t.2 i)}

/-- `T ⊆ sst(T')`: every value of `T` is, component by component, a strict subterm of a value
of `T'`. -/
def ValsInStrict (T T' : Set (XVal S α ι)) : Prop :=
  ∀ p ∈ T, ∀ i : ι, (⟨p.1, p.2 i⟩ : (τ : S.Srt) × Term S α τ) ∈ termSubsStrict T'

theorem ValsInStrict.mono_left {T₀ T T' : Set (XVal S α ι)} (h : T₀ ⊆ T)
    (h' : ValsInStrict T T') : ValsInStrict T₀ T' := fun p hp => h' p (h hp)

theorem ValsInStrict.mono_right {T T' T'' : Set (XVal S α ι)} (h : ValsInStrict T T')
    (h' : T' ⊆ T'') : ValsInStrict T T'' := by
  intro p hp i
  obtain ⟨t, ht, j, hj⟩ := h p hp i
  exact ⟨t, h' ht, j, hj⟩

/-- **A subterm of a strict subterm is a strict subterm**: this is what lets the induction of
§4.3.5 chain Lemma 4.15's two points, the sharp one at the first step and the loose one after. -/
theorem ValsIn.trans_strict {T T' T'' : Set (XVal S α ι)} (h : ValsIn T T')
    (h' : ValsInStrict T' T'') : ValsInStrict T T'' := by
  intro p hp i
  obtain ⟨t, ht, j, hj⟩ := h p hp i
  obtain ⟨u, hu, k, hk⟩ := h' t ht j
  exact ⟨u, hu, k, IsProperSubterm.of_subOrSelf (subOrSelf_of_mem_subterms hj) hk⟩

/-- And a strict subterm's instance is a strict subterm of the instance. -/
theorem ValsInStrict.subst {T T' : Set (XVal S α ι)} (h : ValsInStrict T T') (μ : Subst S α α) :
    ValsInStrict (valImg μ T) (valImg μ T') := by
  rintro p ⟨q, hq, rfl⟩ i
  obtain ⟨t, ht, j, hj⟩ := h q hq i
  refine ⟨⟨t.1, Val.isubst (diag μ) t.2⟩, mem_valImg ht, j, ?_⟩
  dsimp only
  rw [isubst_diag_apply, isubst_diag_apply]
  exact hj.subst μ

variable [DecidableEq (Sigma α)]

/-- **A variable of a term that is not a variable has its image a strict subterm of the image.**
This is what puts `Project`'s unifier inside the *strict* subterms: its support lies in the
variables of two terms, neither of which is a variable. -/
theorem isProperSubterm_subst_of_mem_varFinset {σ : Subst S α α} {p : Sigma α} {τ : S.Srt}
    {t : Term S α τ} (ht : ∀ x : α τ, t ≠ Term.var x) (hp : p ∈ t.varFinset) :
    IsProperSubterm (σ p.1 p.2) (t.subst σ) := by
  cases t with
  | var x => exact absurd rfl (ht x)
  | app f hf ts =>
    rw [Term.varFinset_app, Finset.mem_biUnion] at hp
    obtain ⟨i, -, hp⟩ := hp
    rw [Term.subst_app]
    exact IsProperSubterm.of_subOrSelf
      (subOrSelf_of_mem_subterms (q := ⟨p.1, σ p.1 p.2⟩) (mem_subterms_of_mem_varFinset hp))
      (IsProperSubterm.direct hf (fun j => (ts j).subst σ) i)

end Strict

/-! ## Lemma 4.15(ii) -/

section Single

variable [Kinds S] [DecidableEq (Sigma α)] {Γ Γ' : XSystem S α ι}

/-- **A constraint of a well-formed system occurs once**: no other item binds its variable. -/
theorem not_mem_ded_of_wf {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {t u : Val S α ι τ}
    (hwf : XSysWF (Γ₁ ++ XItem.ded X t :: Γ₂)) : XItem.ded X u ∉ Γ₁ ++ Γ₂ := by
  intro hc
  rcases List.mem_append.mp hc with h | h
  · obtain ⟨A, B, rfl⟩ := List.append_of_mem h
    exact hwf.intro_ne (Γ₁ := A) (it := XItem.ded X u) (Γ₂ := B) (it' := XItem.ded X t)
      (Γ₃ := Γ₂) (by simp) (XItem.mem_intro_of_bound rfl) (XItem.mem_intro_of_bound rfl)
  · obtain ⟨A, B, rfl⟩ := List.append_of_mem h
    exact hwf.intro_ne (Γ₁ := Γ₁) (it := XItem.ded X t) (Γ₂ := A) (it' := XItem.ded X u)
      (Γ₃ := B) rfl (XItem.mem_intro_of_bound rfl) (XItem.mem_intro_of_bound rfl)

/-- **The other constraints of such a system are pre-resolved**: under the hypotheses of
Lemma 4.15(ii), every constraint but the one on `t₀` asks for a variable, and no two of them ask for
the same one — so what is left when the rule consumes that constraint contributes nothing to
`nps`. -/
theorem xNps_eq_empty_of_single {τ₀ : S.Srt} {X : α τ₀} {t₀ : Val S α ι τ₀}
    {Γ₁ Γ₂ : XSystem S α ι} (hwf : XSysWF (Γ₁ ++ XItem.ded X t₀ :: Γ₂))
    (hsingle : ∀ p ∈ xNps (Γ₁ ++ XItem.ded X t₀ :: Γ₂), p = (⟨τ₀, t₀⟩ : XVal S α ι))
    (hone : ∀ Y : α τ₀, XItem.ded Y t₀ ∈ Γ₁ ++ XItem.ded X t₀ :: Γ₂ → Y = X) :
    xNps (Γ₁ ++ Γ₂) = ∅ := by
  have hsub : ∀ (υ : S.Srt) (Y : α υ) (u : Val S α ι υ), XItem.ded Y u ∈ Γ₁ ++ Γ₂ →
      XItem.ded Y u ∈ Γ₁ ++ XItem.ded X t₀ :: Γ₂ := by
    intro υ Y u hmem
    rcases List.mem_append.mp hmem with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  refine Set.eq_empty_iff_forall_notMem.mpr fun q hq => ?_
  have hq₀ : q = (⟨τ₀, t₀⟩ : XVal S α ι) := hsingle q (xNps_mono_ded hsub hq)
  subst hq₀
  rcases hq with ⟨Y, hmem, -⟩ | ⟨Y, Z, hY, -, -⟩
  · exact not_mem_ded_of_wf hwf (hone Y (hsub _ _ _ hmem) ▸ hmem)
  · exact not_mem_ded_of_wf hwf (hone Y (hsub _ _ _ hY) ▸ hY)

/-- **Lemma 4.15(ii)**: when a single value of the system is not pre-resolved, and a single
constraint asks for it, a pre-resolution step leaves only *strict* subterms of it, instantiated,
not pre-resolved. `Coalesce` cannot apply — it asks for two constraints on the same term — `Imitate`
leaves the arguments of the term, and `Project` the images of a unifier whose support lies in the
variables of two terms, neither of which is a variable. -/
theorem xNps_strict_of_single {τ₀ : S.Srt} {t₀ : Val S α ι τ₀} (hwf : XSysWF Γ)
    (hsingle : ∀ p ∈ xNps Γ, p = (⟨τ₀, t₀⟩ : XVal S α ι))
    (hone : ∀ (Y Z : α τ₀), XItem.ded Y t₀ ∈ Γ → XItem.ded Z t₀ ∈ Γ → Y = Z)
    (hΦ : ∀ (υ : S.Srt) (M : Term S α υ) (u : Val S α ι υ), XRule Γ M u →
      ∀ (i : ι) (y : α υ), u i ≠ Term.var y)
    (h : XStep Γ (some Γ')) :
    ∃ μ : Subst S α α, ValsInStrict (xNps Γ') (valImg μ {(⟨τ₀, t₀⟩ : XVal S α ι)}) := by
  cases h with
  | @coalesce Δ₁ Δ₂ Δ₃ τ X₁ X₂ t hne =>
    exfalso
    have hmem₁ : XItem.ded X₁ t ∈ Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.ded X₂ t :: Δ₃) :=
      List.mem_append_right _ (List.mem_cons_self ..)
    have hmem₂ : XItem.ded X₂ t ∈ Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.ded X₂ t :: Δ₃) :=
      List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_cons_self ..)))
    have hnps : (⟨τ, t⟩ : XVal S α ι) ∈
        xNps (Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.ded X₂ t :: Δ₃)) :=
      Or.inr ⟨X₁, X₂, hmem₁, hmem₂, fun hc => hne (by rw [hc])⟩
    have heq := hsingle _ hnps
    rw [Sigma.mk.injEq] at heq
    obtain ⟨rfl, heq2⟩ := heq
    have ht : t = t₀ := eq_of_heq heq2
    subst ht
    exact hne (by rw [hone X₁ X₂ hmem₁ hmem₂])
  | @imitate Δ₁ Δ₂ τ X f hf hpub Xs ts hXs hXsnd =>
    refine ⟨Term.idSubst, ?_⟩
    rintro ⟨υ, v⟩ hp i
    have hmemX : XItem.ded X (fun j => Term.app f hf fun k => ts k j) ∈
        Δ₁ ++ XItem.ded X (fun j => Term.app f hf fun k => ts k j) :: Δ₂ :=
      List.mem_append_right _ (List.mem_cons_self ..)
    have hnpsX : (⟨τ, fun j => Term.app f hf fun k => ts k j⟩ : XVal S α ι) ∈
        xNps (Δ₁ ++ XItem.ded X (fun j => Term.app f hf fun k => ts k j) :: Δ₂) :=
      Or.inl ⟨X, hmemX, fun x hx => absurd (congrFun hx i) (by simp)⟩
    have heq := hsingle _ hnpsX
    rw [Sigma.mk.injEq] at heq
    obtain ⟨rfl, heq2⟩ := heq
    have hfts : (fun j => Term.app f hf fun k => ts k j) = t₀ := eq_of_heq heq2
    subst hfts
    have hempty : xNps (Δ₁ ++ Δ₂) = ∅ :=
      xNps_eq_empty_of_single hwf hsingle fun Y hY => hone Y X hY hmemX
    -- the constraints of the new system are the old ones and the arguments of the term
    rw [xNps_xSubstSo] at hp
    have hold : ∀ (ω : S.Srt) (Y : α ω) (u : Val S α ι ω),
        XItem.ded Y u ∈ Δ₁ ++ (List.ofFn fun k => XItem.ded (Xs k) (ts k)) ++
          XItem.solSo X (Term.app f hf fun k => Term.var (Xs k)) :: Δ₂ →
        (∃ k, (⟨ω, u⟩ : XVal S α ι) = ⟨_, ts k⟩) ∨ XItem.ded Y u ∈ Δ₁ ++ Δ₂ := by
      intro ω Y u hmem
      rcases List.mem_append.mp hmem with h1 | h1
      · rcases List.mem_append.mp h1 with h2 | h2
        · exact Or.inr (List.mem_append_left _ h2)
        · obtain ⟨k, hk⟩ := List.mem_ofFn.mp h2
          rw [XItem.ded.injEq] at hk
          obtain ⟨rfl, -, hu⟩ := hk
          exact Or.inl ⟨k, by rw [eq_of_heq hu]⟩
      · rcases List.mem_cons.mp h1 with h2 | h2
        · exact absurd h2 (by simp)
        · exact Or.inr (List.mem_append_right _ h2)
    have hkey : ∃ k, (⟨υ, v⟩ : XVal S α ι) = ⟨_, ts k⟩ := by
      rcases hp with ⟨Y, hmem, hvarp⟩ | ⟨Y, Z, hY, hZ, hYZ⟩
      · rcases hold _ _ _ hmem with hk | hk
        · exact hk
        · have hmem' : (⟨υ, v⟩ : XVal S α ι) ∈ xNps (Δ₁ ++ Δ₂) := Or.inl ⟨Y, hk, hvarp⟩
          rw [hempty] at hmem'
          exact absurd hmem' (Set.notMem_empty _)
      · rcases hold _ _ _ hY with hk | hk
        · exact hk
        rcases hold _ _ _ hZ with hk' | hk'
        · exact hk'
        have hmem' : (⟨υ, v⟩ : XVal S α ι) ∈ xNps (Δ₁ ++ Δ₂) := Or.inr ⟨Y, Z, hk, hk', hYZ⟩
        rw [hempty] at hmem'
        exact absurd hmem' (Set.notMem_empty _)
    obtain ⟨k, hk⟩ := hkey
    rw [Sigma.mk.injEq] at hk
    obtain ⟨rfl, hk2⟩ := hk
    have hv : v = ts k := eq_of_heq hk2
    refine ⟨⟨τ, Val.isubst (diag (Term.idSubst : Subst S α α))
        (fun j => Term.app f hf fun l => ts l j)⟩, mem_valImg (Set.mem_singleton _), i, ?_⟩
    dsimp only
    rw [isubst_diag_id, hv]
    exact IsProperSubterm.direct hf (fun l => ts l i) k
  | @project Δ₁ Δ₂ τ X t M f hf ts μ xs hrule hleg hX hcovt hunif hμ hsupp hxs hnd hfresh =>
    refine ⟨μ, ?_⟩
    rintro ⟨υ, v⟩ hp i
    have hmemX : XItem.ded X (fun j => Term.app f hf fun k => ts k j) ∈
        Δ₁ ++ XItem.ded X (fun j => Term.app f hf fun k => ts k j) :: Δ₂ :=
      List.mem_append_right _ (List.mem_cons_self ..)
    have hnpsX : (⟨τ, fun j => Term.app f hf fun k => ts k j⟩ : XVal S α ι) ∈
        xNps (Δ₁ ++ XItem.ded X (fun j => Term.app f hf fun k => ts k j) :: Δ₂) :=
      Or.inl ⟨X, hmemX, fun x hx => absurd (congrFun hx i) (by simp)⟩
    have heq := hsingle _ hnpsX
    rw [Sigma.mk.injEq] at heq
    obtain ⟨rfl, heq2⟩ := heq
    have hfts : (fun j => Term.app f hf fun k => ts k j) = t₀ := eq_of_heq heq2
    subst hfts
    have hempty : xNps (Δ₁ ++ Δ₂) = ∅ :=
      xNps_eq_empty_of_single hwf hsingle fun Y hY => hone Y X hY hmemX
    have hrec : xNps (xSubstFo μ (xSubstSo (oneSubst X M) (Δ₁ ++ XItem.solSo X M :: Δ₂)) ++
        xRecordsFo xs μ) ⊆
          xNps (xSubstFo μ (xSubstSo (oneSubst X M) (Δ₁ ++ XItem.solSo X M :: Δ₂))) := by
      refine xNps_mono_ded fun ω Y u hmem => ?_
      rcases List.mem_append.mp hmem with h1 | h1
      · exact h1
      · obtain ⟨q, -, hq⟩ := List.mem_map.mp h1
        exact absurd hq (by simp)
    have hxsub : xNps (xSubstSo (oneSubst X M) (Δ₁ ++ XItem.solSo X M :: Δ₂))
        ⊆ xNps (Δ₁ ++ Δ₂) := by
      rw [xNps_xSubstSo]
      refine xNps_mono_ded fun ω Y u hmem => ?_
      rcases List.mem_append.mp hmem with h1 | h1
      · exact List.mem_append_left _ h1
      · rcases List.mem_cons.mp h1 with h2 | h2
        · exact absurd h2 (by simp)
        · exact List.mem_append_right _ h2
    rcases (xNps_xSubstFo hsupp) (hrec hp) with hcase | hcase
    · obtain ⟨q, hq, hveq⟩ := hcase
      have hmem' := hxsub hq
      rw [hempty] at hmem'
      exact absurd hmem' (Set.notMem_empty _)
    · obtain ⟨q, hq, hveq⟩ := hcase
      rw [Sigma.mk.injEq] at hveq
      obtain ⟨rfl, hveq2⟩ := hveq
      have hv : v = fun _ => μ q.1 q.2 := eq_of_heq hveq2
      refine ⟨⟨τ, Val.isubst (diag μ) (fun j => Term.app f hf fun l => ts l j)⟩,
        mem_valImg (Set.mem_singleton _), ?_⟩
      rcases hxs q hq with hvar | hvar
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hvar
        refine ⟨j, ?_⟩
        have h1 : IsProperSubterm (μ q.1 q.2) ((t j).subst μ) :=
          isProperSubterm_subst_of_mem_varFinset (fun y => hΦ _ M t hrule j y)
            (Finset.mem_coe.mp hj)
        have h2 : (t j).subst μ = (Term.app f hf fun l => ts l j).subst μ := by
          have h3 := congrFun hunif j
          rw [isubst_diag_apply, isubst_diag_apply] at h3
          exact h3
        rw [h2] at h1
        dsimp only
        rw [hv, isubst_diag_apply]
        exact h1
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hvar
        refine ⟨j, ?_⟩
        dsimp only
        rw [hv, isubst_diag_apply]
        exact isProperSubterm_subst_of_mem_varFinset (fun y => by simp) (Finset.mem_coe.mp hj)

end Single

end Procedure
