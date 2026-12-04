import Procedure.Correct
import Procedure.Resolved

/-!
# §4.3.1: the non-pre-resolved terms of a system

The first of §4.3's invariants is about the *first-order* side of a system. The thesis writes

```
nps(𝒞) = { t | ∃ (X ▷? t) ∈ 𝒞 with t ∉ 𝒳, or ∃ (X' ▷? t) ∈ 𝒞 with X' ≠ X }
```

for the terms of the deduction constraints that are **not pre-resolved** — those a constraint asks
for that are not a variable, and those two different constraints share — so that a system is
pre-resolved exactly when `nps(Σ) = ∅`, and the pre-resolution rules are the ones that shrink this
set. `lem:subst_nps` says a substitution creates no non-pre-resolved term outside its own image,
`lem:nps` that a pre-resolution step replaces `nps` by subterms of itself, and `prop:inv_calN` that
along any derivation `nps(Σ)` stays inside the subterms of the normalisation constraints `𝒩` — which
is what tells §4.4 that `Narrowing`'s replacement never touches a deduction constraint.

`nps` is a set of *terms with their sort*, `XVal`, the first-order counterpart of `XFact`, and
`ValSub` is the inductive subterm relation on `XVal` matching the shape the rules act on.

This is `lem:nps`.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type}

/-- A term with its sort: what the thesis calls a first-order term of a system. -/
abbrev XVal (S : Signature) (α : S.Srt → Type) : Type := (τ : S.Srt) × Term S α τ

/-! ## Sub-values -/

/-- `u` is a **subterm** of `t`, packaged on `XVal`. -/
inductive ValSub : XVal S α → XVal S α → Prop
  | /-- A term is a subterm of itself. -/
    refl (t : XVal S α) : ValSub t t
  | /-- And so is a subterm of one of its arguments. -/
    arg {τ : S.Srt} {f : S.Op} (hf : S.resSort f = τ)
      (ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) (i : Fin (S.arity f))
      {u : XVal S α} (h : ValSub ⟨S.argSort f i, ts i⟩ u) :
      ValSub ⟨τ, .app f hf ts⟩ u

/-- A **strict** subterm: one step down at least. -/
inductive ValSubStrict : XVal S α → XVal S α → Prop
  | arg {τ : S.Srt} {f : S.Op} (hf : S.resSort f = τ)
      (ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) (i : Fin (S.arity f))
      {u : XVal S α} (h : ValSub ⟨S.argSort f i, ts i⟩ u) :
      ValSubStrict ⟨τ, .app f hf ts⟩ u

theorem ValSub.of_strict {t u : XVal S α} (h : ValSubStrict t u) : ValSub t u := by
  cases h with
  | arg hf ts i h => exact .arg hf ts i h

theorem ValSub.trans {t u v : XVal S α} (h : ValSub t u) (h' : ValSub u v) : ValSub t v := by
  induction h with
  | refl _ => exact h'
  | arg hf ts i _ ih => exact .arg hf ts i (ih h')

/-! ## `st(𝒩)` -/

/-- The subterms of a set of terms: the thesis' `st(T)`. -/
def termSubs (T : Set (XVal S α)) : Set (XVal S α) :=
  {q | ∃ t ∈ T, q ∈ t.2.subterms}

theorem mem_termSubs_self {T : Set (XVal S α)} {t : XVal S α} (h : t ∈ T) :
    t ∈ termSubs T :=
  ⟨t, h, Term.self_mem_subterms _⟩

theorem termSubs_mono {T T' : Set (XVal S α)} (h : T ⊆ T') : termSubs T ⊆ termSubs T' := by
  rintro q ⟨t, ht, hi⟩
  exact ⟨t, h ht, hi⟩

/-- A subterm of something in `st(T)` is in `st(T)`. -/
theorem mem_termSubs_of_mem_subterms {T : Set (XVal S α)}
    {q r : XVal S α} (hq : q ∈ termSubs T) (hr : r ∈ q.2.subterms) :
    r ∈ termSubs T := by
  obtain ⟨t, ht, hi⟩ := hq
  exact ⟨t, ht, Term.subterms_subset hi hr⟩

/-- `ValSub` implies membership in `Term.subterms`. -/
theorem mem_subterms_of_valSub {t u : XVal S α} (h : ValSub t u) :
    u ∈ t.2.subterms := by
  induction h with
  | refl _ => exact Term.self_mem_subterms _
  | @arg τ f hf ts k u hsub ih =>
    refine Term.subterms_subset (q := ⟨S.argSort f k, ts k⟩) ?_ ih
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨k, Term.self_mem_subterms _⟩)

/-- So a subterm of something in `T` lies in `st(T)`. -/
theorem mem_termSubs_of_valSub {T : Set (XVal S α)} {t u : XVal S α} (ht : t ∈ T)
    (h : ValSub t u) : u ∈ termSubs T :=
  ⟨t, ht, mem_subterms_of_valSub h⟩

/-- **A variable's image is a subterm of the instance**: `supp(μ)μ ⊆ st(tμ)`. -/
theorem mem_subterms_of_mem_varFinset [DecidableEq (Sigma α)] {σ : Subst S α α} {p : Sigma α} :
    ∀ {τ : S.Srt} {t : Term S α τ}, p ∈ t.varFinset →
      (⟨p.1, σ p.1 p.2⟩ : XVal S α) ∈ (t.subst σ).subterms
  | _, .var x, h => by
    rw [Term.varFinset_var, Finset.mem_singleton] at h
    subst h
    exact Term.self_mem_subterms _
  | _, .app f hf ts, h => by
    rw [Term.varFinset_app] at h
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp h
    rw [Term.subst_app]
    exact Set.mem_insert_of_mem _
      (Set.mem_iUnion.mpr ⟨i, mem_subterms_of_mem_varFinset hi⟩)

/-- `T` lies inside the subterms of `T'`: the thesis' `T ⊆ st(T')`. -/
def ValsIn (T T' : Set (XVal S α)) : Prop :=
  ∀ p ∈ T, p ∈ termSubs T'

theorem ValsIn.rfl' (T : Set (XVal S α)) : ValsIn T T := fun _ hp => mem_termSubs_self hp

theorem ValsIn.trans {T T' T'' : Set (XVal S α)} (h : ValsIn T T') (h' : ValsIn T' T'') :
    ValsIn T T'' := by
  intro p hp
  obtain ⟨t, ht, hi⟩ := h p hp
  exact mem_termSubs_of_mem_subterms (h' t ht) hi

theorem ValsIn.mono_left {T₀ T T' : Set (XVal S α)} (h : T₀ ⊆ T) (h' : ValsIn T T') :
    ValsIn T₀ T' := fun p hp => h' p (h hp)

theorem ValsIn.mono_right {T T' T'' : Set (XVal S α)} (h' : ValsIn T T') (h : T' ⊆ T'') :
    ValsIn T T'' := fun p hp => termSubs_mono h (h' p hp)

theorem ValsIn.of_subset {T T' : Set (XVal S α)} (h : T ⊆ T') : ValsIn T T' :=
  (ValsIn.rfl' T').mono_left h

/-! ## The non-pre-resolved terms -/

/-- **The terms of the deduction constraints that are not pre-resolved**: those a constraint asks
for that are not a variable, and those two distinct constraints share. -/
def xNps (Γ : XSystem S α) : Set (XVal S α) :=
  {p | (∃ X : α p.1, XItem.ded X p.2 ∈ Γ ∧ ∀ x : α p.1, p.2 ≠ Term.var x) ∨
    ∃ X Y : α p.1, XItem.ded X p.2 ∈ Γ ∧ XItem.ded Y p.2 ∈ Γ ∧ X ≠ Y}

/-- **A reordering does not change them**, the reading being a set. -/
theorem xNps_perm {Γ Δ : XSystem S α} (h : Γ.Perm Δ) : xNps Γ = xNps Δ := by
  ext p
  simp only [xNps, Set.mem_ofPred_eq, h.mem_iff]

/-- The terms the normalisation constraints carry. -/
def xNormVals (Γ : XSystem S α) : Set (XVal S α) := {p | XItem.norm p.2 ∈ Γ}

/-- `nps` is monotone in the system, as the thesis notes. -/
theorem xNps_mono {Γ Δ : XSystem S α} (h : Γ ⊆ Δ) : xNps Γ ⊆ xNps Δ := by
  rintro p (⟨X, hmem, hvar⟩ | ⟨X, Y, hX, hY, hne⟩)
  · exact Or.inl ⟨X, h hmem, hvar⟩
  · exact Or.inr ⟨X, Y, h hX, h hY, hne⟩

theorem xNormVals_mono {Γ Δ : XSystem S α} (h : Γ ⊆ Δ) : xNormVals Γ ⊆ xNormVals Δ :=
  fun _ hp => h hp

/-- Only the deduction constraints matter: a system whose constraints are among another's has no
more non-pre-resolved terms. -/
theorem xNps_mono_ded {Γ Δ : XSystem S α}
    (h : ∀ (τ : S.Srt) (X : α τ) (t : Term S α τ), XItem.ded X t ∈ Δ → XItem.ded X t ∈ Γ) :
    xNps Δ ⊆ xNps Γ := by
  rintro p (⟨X, hmem, hvar⟩ | ⟨X, Y, hX, hY, hne⟩)
  · exact Or.inl ⟨X, h _ _ _ hmem, hvar⟩
  · exact Or.inr ⟨X, Y, h _ _ _ hX, h _ _ _ hY, hne⟩

/-- Substituting the *recipes* changes no constraint's term. -/
@[simp] theorem xNps_xSubstSo (ρ : Subst S α α) (Γ : XSystem S α) :
    xNps (xSubstSo ρ Γ) = xNps Γ := by
  refine Set.Subset.antisymm (xNps_mono_ded fun τ X t hmem => ?_)
    (xNps_mono_ded fun τ X t hmem => ?_)
  · obtain ⟨it, hit, heq⟩ := List.mem_map.mp hmem
    cases it with
    | ded X' t' =>
      have heq' : XItem.ded X' t' = XItem.ded X t := heq
      simp only [XItem.ded.injEq] at heq'
      obtain ⟨rfl, h2, h3⟩ := heq'
      rw [← eq_of_heq h2, ← eq_of_heq h3]
      exact hit
    | _ => exact absurd heq (by simp [XItem.substSo])
  · exact List.mem_map.mpr ⟨XItem.ded X t, hmem, rfl⟩

/-! ## The image of a set of terms -/

/-- The instances under `μ` of a set of terms: the thesis' `Tσ`. -/
def valImg (μ : Subst S α α) (T : Set (XVal S α)) : Set (XVal S α) :=
  {q | ∃ p ∈ T, q = ⟨p.1, p.2.subst μ⟩}

/-- The images of a list of variables: the thesis' `supp(μ)μ`. -/
def varImg (μ : Subst S α α) (xs : List (Sigma α)) : Set (XVal S α) :=
  {q | ∃ p ∈ xs, q = ⟨p.1, μ p.1 p.2⟩}

theorem mem_valImg {μ : Subst S α α} {T : Set (XVal S α)} {p : XVal S α} (h : p ∈ T) :
    (⟨p.1, p.2.subst μ⟩ : XVal S α) ∈ valImg μ T := ⟨p, h, rfl⟩

theorem valImg_mono {μ : Subst S α α} {T T' : Set (XVal S α)} (h : T ⊆ T') :
    valImg μ T ⊆ valImg μ T' := by
  rintro q ⟨p, hp, rfl⟩
  exact ⟨p, h hp, rfl⟩

/-- **Instantiating preserves the reading**: from `T ⊆ st(T')` follows `Tμ ⊆ st(T'μ)`. -/
theorem ValsIn.subst {T T' : Set (XVal S α)} (h : ValsIn T T') (μ : Subst S α α) :
    ValsIn (valImg μ T) (valImg μ T') := by
  rintro p ⟨q, hq, rfl⟩
  obtain ⟨t, ht, hj⟩ := h q hq
  exact ⟨⟨t.1, t.2.subst μ⟩, mem_valImg ht, Term.mem_subterms_subst μ hj⟩

/-! ## `lem:subst_nps`: substituting creates nothing new outside the substitution's image -/

section Subst

variable {μ : Subst S α α}

/-- A constraint of a substituted system comes from a constraint of the system. -/
theorem mem_xSubstFo_ded {Γ : XSystem S α} {τ : S.Srt} {X : α τ} {v : Term S α τ}
    (h : XItem.ded X v ∈ xSubstFo μ Γ) :
    ∃ t : Term S α τ, XItem.ded X t ∈ Γ ∧ v = t.subst μ := by
  obtain ⟨it, hit, heq⟩ := List.mem_map.mp h
  cases it with
  | ded X' t' =>
    rw [XItem.substFo] at heq
    simp only [XItem.ded.injEq] at heq
    obtain ⟨rfl, h2, h3⟩ := heq
    refine ⟨t', ?_, ?_⟩
    · rw [← eq_of_heq h2]
      exact hit
    · exact (eq_of_heq h3).symm
  | _ => exact absurd heq (by simp [XItem.substFo])

/-- **`lem:subst_nps`.** A first-order substitution creates no non-pre-resolved term beyond the
instances of what was already one and the images of the variables it moves: if `tμ` is not
pre-resolved in `Σμ` while `t` was pre-resolved in `Σ`, then `t` is a variable the substitution
moves. -/
theorem xNps_xSubstFo {Γ : XSystem S α} {xs : List (Sigma α)}
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = .var p.2) :
    xNps (xSubstFo μ Γ) ⊆ valImg μ (xNps Γ) ∪ varImg μ xs := by
  rintro ⟨τ, v⟩ hq
  rw [xNps, Set.mem_ofPred_eq] at hq
  dsimp only at hq
  rcases hq with ⟨X, hmem, hvar⟩ | ⟨X, Y, hX, hY, hne⟩
  · obtain ⟨t, hmem', hv⟩ := mem_xSubstFo_ded hmem
    subst v
    by_cases ht : ∃ x : α τ, t = Term.var x
    · -- the constraint asked for a variable, so the substitution moved it
      obtain ⟨x, rfl⟩ := ht
      refine Or.inr ⟨⟨τ, x⟩, ?_, rfl⟩
      by_contra hx
      refine hvar x ?_
      exact hsupp ⟨τ, x⟩ hx
    · -- it asked for something else, which was already not pre-resolved
      exact Or.inl ⟨⟨τ, t⟩, Or.inl ⟨X, hmem', fun x hx => ht ⟨x, hx⟩⟩, rfl⟩
  · obtain ⟨t, htmem, hv⟩ := mem_xSubstFo_ded hX
    obtain ⟨t', htmem', ht'⟩ := mem_xSubstFo_ded hY
    subst v
    by_cases htt : t = t'
    · -- the same constraint twice, so it was already not pre-resolved
      subst htt
      exact Or.inl ⟨⟨τ, t⟩, Or.inr ⟨X, Y, htmem, htmem', hne⟩, rfl⟩
    · -- two different constraints the substitution identified
      by_cases hvt : ∃ x : α τ, t = Term.var x
      · obtain ⟨x, rfl⟩ := hvt
        by_cases hvt' : ∃ x' : α τ, t' = Term.var x'
        · obtain ⟨x', rfl⟩ := hvt'
          -- two distinct variables with the same image: one of them is moved
          by_cases hx : (⟨τ, x⟩ : Sigma α) ∈ xs
          · exact Or.inr ⟨⟨τ, x⟩, hx, rfl⟩
          · refine Or.inr ⟨⟨τ, x'⟩, ?_, ?_⟩
            · by_contra hx'
              refine htt ?_
              have h1 : μ τ x = Term.var x := hsupp ⟨τ, x⟩ hx
              have h2 : μ τ x' = Term.var x' := hsupp ⟨τ, x'⟩ hx'
              have h3 : μ τ x = μ τ x' := ht'
              rw [h1, h2] at h3
              exact h3
            · exact congrArg (Sigma.mk τ) ht'
        · exact Or.inl ⟨⟨τ, t'⟩, Or.inl ⟨Y, htmem', fun x' hx' => hvt' ⟨x', hx'⟩⟩,
            congrArg (Sigma.mk τ) ht'⟩
      · exact Or.inl ⟨⟨τ, t⟩, Or.inl ⟨X, htmem, fun x hx => hvt ⟨x, hx⟩⟩, rfl⟩

end Subst

/-! ## `lem:nps`: a pre-resolution step leaves only subterms of what was there

`Coalesce` removes a constraint and touches no term, `Imitate` replaces a constraint by the ones
asking for its arguments, and `Project` removes one and applies the unifier — whose support, by
§4.1's convention, stays inside the variables of the two terms it unified, so its images are
subterms of the instance of the constraint's term. The thesis' three conclusions are
`nps(Σ') ⊆ st(nps(Σ))σ'`; read via `ValsIn`, the last one is `ValsIn` against `valImg`.
-/

section Lemma415

variable [DecidableEq (Sigma α)] {μ : Subst S α α}

/-- **Coalesce** (`lem:nps`(i)): its constraints are among the old ones, so its non-pre-resolved
terms are literally the old ones — no `st`, no instance. -/
theorem xNps_coalesce {Γ₁ Γ₂ Γ₃ : XSystem S α} {τ : S.Srt} {X₁ X₂ : α τ} {t : Term S α τ} :
    xNps (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)))
      ⊆ xNps (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) := by
  rw [xNps_xSubstSo]
  refine xNps_mono_ded fun υ Y u hmem => ?_
  rcases List.mem_append.mp hmem with h | h
  · exact List.mem_append.mpr (Or.inl h)
  · rcases List.mem_cons.mp h with heq | h1
    · exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inl heq)))
    · refine List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ ?_))
      rcases List.mem_append.mp h1 with h2 | h2
      · exact List.mem_append.mpr (Or.inl h2)
      · rcases List.mem_cons.mp h2 with heq | h3
        · exact absurd heq (by simp)
        · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h3))

/-- **Imitate** (`lem:nps`(i)): the constraints it creates ask for the arguments of the one it
removed, which was not a variable — so they are strict subterms of a non-pre-resolved term. -/
theorem xNps_imitate {Γ₁ Γ₂ : XSystem S α} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)} :
    ValsIn (xNps (xSubstSo (oneSubst X (.app f hf fun i => .var (Xs i)))
        (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (.app f hf fun i => .var (Xs i)) :: Γ₂)))
      (xNps (Γ₁ ++ XItem.ded X (.app f hf ts) :: Γ₂)) := by
  rw [xNps_xSubstSo]
  intro p hp
  -- the constraint the step removed is not pre-resolved: it asks for an application
  have hold : (⟨τ, Term.app f hf ts⟩ : XVal S α)
      ∈ xNps (Γ₁ ++ XItem.ded X (Term.app f hf ts) :: Γ₂) :=
    Or.inl ⟨X, List.mem_append.mpr (Or.inr (List.mem_cons_self ..)),
      fun _ hx => by simp at hx⟩
  -- and every constraint of the result is an old one or asks for one of its arguments
  have hnew : ∀ (υ : S.Srt) (Y : α υ) (u : Term S α υ),
      XItem.ded Y u ∈ Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂ →
      XItem.ded Y u ∈ Γ₁ ++ XItem.ded X (Term.app f hf ts) :: Γ₂ ∨
        ∃ k, (⟨υ, u⟩ : XVal S α) = ⟨S.argSort f k, ts k⟩ := by
    intro υ Y u hu
    rcases List.mem_append.mp hu with h | h
    · rcases List.mem_append.mp h with h1 | h1
      · exact Or.inl (List.mem_append.mpr (Or.inl h1))
      · obtain ⟨k, hk⟩ := List.mem_ofFn.mp h1
        have hk' : XItem.ded (Xs k) (ts k) = XItem.ded Y u := hk
        simp only [XItem.ded.injEq] at hk'
        obtain ⟨rfl, -, h3⟩ := hk'
        exact Or.inr ⟨k, by rw [← eq_of_heq h3]⟩
    · rcases List.mem_cons.mp h with heq | h1
      · exact absurd heq (by simp)
      · exact Or.inl (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h1)))
  -- so `p` was already not pre-resolved, or it is one of the arguments
  have hkey : p ∈ xNps (Γ₁ ++ XItem.ded X (Term.app f hf ts) :: Γ₂) ∨
      ∃ k, p = (⟨S.argSort f k, ts k⟩ : XVal S α) := by
    rcases hp with ⟨Y, hu, hvar⟩ | ⟨Y, Z, hY, hZ, hne⟩
    · rcases hnew _ _ _ hu with h | ⟨k, hk⟩
      · exact Or.inl (Or.inl ⟨Y, h, hvar⟩)
      · exact Or.inr ⟨k, hk⟩
    · rcases hnew _ _ _ hY with h | ⟨k, hk⟩
      · rcases hnew _ _ _ hZ with h1 | ⟨k, hk⟩
        · exact Or.inl (Or.inr ⟨Y, Z, h, h1, hne⟩)
        · exact Or.inr ⟨k, hk⟩
      · exact Or.inr ⟨k, hk⟩
  rcases hkey with h | ⟨k, rfl⟩
  · exact mem_termSubs_self h
  · exact mem_termSubs_of_valSub hold (.arg hf ts k (.refl _))

/-- **The unifier's own images.** When its support stays inside the variables of the two terms it
unifies — §4.1's convention — every binding it makes is a subterm of the instance of either, so of
any set containing the second one. This is the thesis' `supp(μ)μ ⊆ st(vμ)`. -/
theorem valsIn_varImg {τ : S.Srt} {u v : Term S α τ} {xs : List (Sigma α)}
    {T : Set (XVal S α)} (hunif : u.subst μ = v.subst μ)
    (hxs : ∀ p ∈ xs, p ∈ ↑u.varFinset ∪ ↑v.varFinset) (hv : (⟨τ, v⟩ : XVal S α) ∈ T) :
    ValsIn (varImg μ xs) (valImg μ T) := by
  rintro p ⟨q, hq, rfl⟩
  refine ⟨⟨τ, v.subst μ⟩, mem_valImg hv, ?_⟩
  rcases Finset.mem_union.mp (hxs q hq) with h | h
  · rw [← hunif]
    exact mem_subterms_of_mem_varFinset h
  · exact mem_subterms_of_mem_varFinset h

/-- **Project** (`lem:nps`(i)): what is left is the old constraints instantiated, plus the unifier's
own images, which are subterms of the constraint's instantiated term. -/
theorem xNps_project {Γ₁ Γ₂ : XSystem S α} {τ : S.Srt} {X : α τ} {t : Term S α τ}
    {M : Term S α τ} {f : S.Op} {hf : S.resSort f = τ}
    {ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)} {xs : List (Sigma α)}
    (hunif : t.subst μ = (Term.app f hf ts).subst μ)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = .var p.2)
    (hxs : ∀ p ∈ xs, p ∈ ↑t.varFinset ∪ ↑(Term.app f hf ts).varFinset) :
    ValsIn (xNps (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
        xRecordsFo xs μ))
      (valImg μ (xNps (Γ₁ ++ XItem.ded X (.app f hf ts) :: Γ₂))) := by
  -- the records the rule appends carry no constraint
  have hrec : xNps (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
      xRecordsFo xs μ)
        ⊆ xNps (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))) := by
    refine xNps_mono_ded fun υ Y u hmem => ?_
    rcases List.mem_append.mp hmem with h | h
    · exact h
    · obtain ⟨q, -, hq⟩ := List.mem_map.mp h
      exact absurd hq (by simp)
  -- and the constraints the substitution acts on are the old ones, minus the one it read
  have hxsub : xNps (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
      ⊆ xNps (Γ₁ ++ XItem.ded X (Term.app f hf ts) :: Γ₂) := by
    rw [xNps_xSubstSo]
    refine xNps_mono_ded fun υ Y u hmem => ?_
    rcases List.mem_append.mp hmem with h | h
    · exact List.mem_append.mpr (Or.inl h)
    · rcases List.mem_cons.mp h with heq | h1
      · exact absurd heq (by simp)
      · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h1))
  -- the constraint the rule read is not pre-resolved
  intro p hp
  have hold : (⟨τ, Term.app f hf ts⟩ : XVal S α)
      ∈ xNps (Γ₁ ++ XItem.ded X (Term.app f hf ts) :: Γ₂) :=
    Or.inl ⟨X, List.mem_append.mpr (Or.inr (List.mem_cons_self ..)),
      fun _ hx => by simp at hx⟩
  rcases (xNps_xSubstFo hsupp) (hrec hp) with h | h
  · -- an old constraint's term, instantiated
    obtain ⟨q, hq, rfl⟩ := h
    exact mem_termSubs_self (mem_valImg (hxsub hq))
  · -- a variable of the unification, whose image is a subterm of the instance
    exact valsIn_varImg hunif hxs hold _ h

end Lemma415

/-! ## `nps` measures the distance to `def:syst_particuliers` -/

section PreResolved

/-- Two distinct items of a list appear in one order or the other. -/
theorem exists_split {β : Type*} : ∀ {l : List β} {a b : β}, a ∈ l → b ∈ l → a ≠ b →
    ∃ l₁ l₂ l₃ : List β, l = l₁ ++ a :: (l₂ ++ b :: l₃) ∨ l = l₁ ++ b :: (l₂ ++ a :: l₃)
  | [], _, _, ha, _, _ => absurd ha (by simp)
  | c :: t, a, b, ha, hb, hne => by
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' : b ∈ t := by
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact absurd rfl hne
        · exact hb'
      obtain ⟨t₁, t₂, ht⟩ := List.append_of_mem hb'
      exact ⟨[], t₁, t₂, Or.inl (by rw [ht]; simp)⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · obtain ⟨t₁, t₂, ht⟩ := List.append_of_mem ha'
        exact ⟨[], t₁, t₂, Or.inr (by rw [ht]; simp)⟩
      · obtain ⟨l₁, l₂, l₃, h⟩ := exists_split ha' hb' hne
        rcases h with h | h
        · exact ⟨c :: l₁, l₂, l₃, Or.inl (by rw [h]; simp)⟩
        · exact ⟨c :: l₁, l₂, l₃, Or.inr (by rw [h]; simp)⟩

variable [Kinds S] [DecidableEq (Sigma α)] {Γ : XSystem S α}

/-- **A system is pre-resolved exactly when nothing in it is not pre-resolved**, which is the remark
§4.3.1 opens with: `nps` measures the distance to `def:syst_particuliers`. Well-formedness is what
rules out the one system the thesis' sets rule out by themselves — the same constraint listed twice.
-/
theorem xNps_eq_empty_iff (hwf : XSysWF Γ) : xNps Γ = ∅ ↔ XPreResolved Γ := by
  constructor
  · intro hnps
    have hempty : ∀ q : XVal S α, q ∉ xNps Γ := by
      intro q hq
      rw [hnps] at hq
      exact absurd hq (Set.notMem_empty q)
    refine ⟨?_, ?_⟩
    · intro it hit
      cases it with
      | ded X t =>
        by_contra hc
        exact hempty ⟨_, t⟩ (Or.inl ⟨X, hit, fun x hx => hc ⟨x, hx⟩⟩)
      | _ => trivial
    · intro Γ₁ Γ₂ Γ₃ it it' hdec
      have hmem : it ∈ Γ := by
        rw [hdec]
        exact List.mem_append_right _ (List.mem_cons_self ..)
      have hmem' : it' ∈ Γ := by
        rw [hdec]
        exact List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..)))
      rw [Set.disjoint_left]
      intro p hp hp'
      cases it with
      | ded X t =>
        cases it' with
        | ded X' t' =>
          have hvar : ∀ (υ : S.Srt) (Y : α υ) (u : Term S α υ), XItem.ded Y u ∈ Γ →
              ∃ y : α υ, u = Term.var y := by
            intro υ Y u hu
            by_contra hc
            exact hempty ⟨υ, u⟩ (Or.inl ⟨Y, hu, fun y hy => hc ⟨y, hy⟩⟩)
          obtain ⟨x, rfl⟩ := hvar _ _ _ hmem
          obtain ⟨x', rfl⟩ := hvar _ _ _ hmem'
          have hx : p = (⟨_, x⟩ : Sigma α) := by
            simp only [XItem.covered, Term.varFinset_var, Finset.coe_singleton,
              Set.mem_singleton_iff] at hp
            exact hp
          have hx' : p = (⟨_, x'⟩ : Sigma α) := by
            simp only [XItem.covered, Term.varFinset_var, Finset.coe_singleton,
              Set.mem_singleton_iff] at hp'
            exact hp'
          obtain ⟨rfl, hxv⟩ := Sigma.mk.injEq .. ▸ hx.symm.trans hx'
          have hx'' : x = x' := by simpa using hxv
          subst hx''
          have hne : X ≠ X' := fun hc =>
            hwf.bound_ne hdec (p := ⟨_, X⟩) rfl (by rw [XItem.bound, ← hc])
          exact hempty ⟨_, Term.var x⟩ (Or.inr ⟨X, X', hmem, hmem', hne⟩)
        | _ => simp [XItem.covered] at hp'
      | _ => simp [XItem.covered] at hp
  · intro hres
    ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro (⟨X, hmem, hvar⟩ | ⟨X, Y, hX, hY, hne⟩)
    · obtain ⟨x, hx⟩ := hres.varRhs _ hmem
      exact hvar x hx
    · obtain ⟨x, hx⟩ := hres.varRhs _ hX
      have hxmem : (⟨p.1, x⟩ : Sigma α) ∈ XItem.covered (XItem.ded X p.2) := by
        rw [XItem.covered, hx]
        simp
      have hne' : XItem.ded X p.2 ≠ XItem.ded Y p.2 := by
        intro hc
        simp only [XItem.ded.injEq] at hc
        exact hne (eq_of_heq hc.2.1)
      obtain ⟨Γ₁, Γ₂, Γ₃, h⟩ := exists_split hX hY hne'
      rcases h with h | h
      · exact Set.disjoint_left.mp (hres.disj Γ₁ Γ₂ Γ₃ _ _ h) hxmem hxmem
      · exact Set.disjoint_left.mp (hres.disj Γ₁ Γ₂ Γ₃ _ _ h) hxmem hxmem

end PreResolved

end Procedure
