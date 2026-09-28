import Procedure.Correct

/-!
# §4.3.1: the non-pre-resolved terms of a system

The first of §4.3's invariants is about the *first-order* side of a system. The thesis writes

```
nps(𝒞) = { t | ∃ (X ⊩ t) ∈ 𝒞 with t ∉ 𝒳, or ∃ (X' ⊩ t) ∈ 𝒞 with X' ≠ X }
```

for the terms of the deduction constraints that are **not pre-resolved** — those a constraint asks
for that are not a variable, and those two different constraints share — so that a system is
pre-resolved exactly when `nps(Σ) = ∅`, and the pre-resolution rules are the ones that shrink this
set. Lemma 4.14 says a substitution creates no non-pre-resolved term outside its own image,
Lemma 4.15 that a pre-resolution step replaces `nps` by subterms of itself, and Proposition 4.16
that along any derivation `nps(Σ)` stays inside the subterms of the normalisation constraints `𝒩` —
which is what tells §4.4 that `Narrowing`'s replacement never touches a deduction constraint.

Two encoding points. A value here is a family of terms indexed by `ι`, so "the subterm at a
position" only makes sense when the family is headed by the same symbol in every component; that is
`ValSub`, and it is exactly the shape the rules match on (`Imitate` and `Project` read a constraint
as `f(t₁,…,tₙ)` read diagonally). And `nps` is a set of *values with their sort*, `XVal`, the
first-order counterpart of `XFact`.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-- A value with its sort: what the thesis calls a first-order term of a system. -/
abbrev XVal (S : Signature) (α : S.Srt → Type) (ι : Type) : Type := (τ : S.Srt) × Val S α ι τ

/-! ## Sub-values -/

/-- `u` is a **sub-value** of `t`: the same position in every component. A value being a family of
terms, this asks the family to be headed by one symbol at each step down — which is how the rules
read a constraint, and how `Narrowing` reads the subterm it rewrites. -/
inductive ValSub : XVal S α ι → XVal S α ι → Prop
  | /-- A value is a sub-value of itself. -/
    refl (t : XVal S α ι) : ValSub t t
  | /-- And so is a sub-value of one of its arguments. -/
    arg {τ : S.Srt} {f : S.Op} (hf : S.resSort f = τ)
      (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)) (i : Fin (S.arity f))
      {u : XVal S α ι} (h : ValSub ⟨S.argSort f i, ts i⟩ u) :
      ValSub ⟨τ, fun j => .app f hf fun k => ts k j⟩ u

/-- A **strict** sub-value: one step down at least. -/
inductive ValSubStrict : XVal S α ι → XVal S α ι → Prop
  | arg {τ : S.Srt} {f : S.Op} (hf : S.resSort f = τ)
      (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)) (i : Fin (S.arity f))
      {u : XVal S α ι} (h : ValSub ⟨S.argSort f i, ts i⟩ u) :
      ValSubStrict ⟨τ, fun j => .app f hf fun k => ts k j⟩ u

theorem ValSub.of_strict {t u : XVal S α ι} (h : ValSubStrict t u) : ValSub t u := by
  cases h with
  | arg hf ts i h => exact .arg hf ts i h

theorem ValSub.trans {t u v : XVal S α ι} (h : ValSub t u) (h' : ValSub u v) : ValSub t v := by
  induction h with
  | refl _ => exact h'
  | arg hf ts i _ ih => exact .arg hf ts i (ih h')

/-- The sub-values of a set of values. -/
def valSubs (T : Set (XVal S α ι)) : Set (XVal S α ι) := {u | ∃ t ∈ T, ValSub t u}

theorem mem_valSubs_self {T : Set (XVal S α ι)} {t : XVal S α ι} (h : t ∈ T) : t ∈ valSubs T :=
  ⟨t, h, .refl t⟩

theorem valSubs_mono {T T' : Set (XVal S α ι)} (h : T ⊆ T') : valSubs T ⊆ valSubs T' := by
  rintro u ⟨t, ht, hsub⟩
  exact ⟨t, h ht, hsub⟩

theorem valSubs_valSubs {T : Set (XVal S α ι)} : valSubs (valSubs T) ⊆ valSubs T := by
  rintro u ⟨t, ⟨s, hs, hst⟩, htu⟩
  exact ⟨s, hs, hst.trans htu⟩

/-- Instantiating commutes with taking sub-values. -/
theorem valSub_isubst {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {t u : XVal S α ι}
    (h : ValSub t u) :
    ValSub ⟨t.1, Val.isubst lv t.2⟩ ⟨u.1, Val.isubst lv u.2⟩ := by
  induction h with
  | refl _ => exact .refl _
  | @arg τ f hf ts i u _ ih =>
    have hval : Val.isubst lv (fun j => Term.app f hf fun k => ts k j)
        = fun j => Term.app f hf fun k => Val.isubst lv (ts k) j := rfl
    rw [hval]
    exact .arg hf (fun k => Val.isubst lv (ts k)) i ih

/-! ## The non-pre-resolved terms -/

/-- **The terms of the deduction constraints that are not pre-resolved**: those a constraint asks
for that are not a variable, and those two distinct constraints share. -/
def xNps (Γ : XSystem S α ι) : Set (XVal S α ι) :=
  {p | (∃ X : α p.1, XItem.ded X p.2 ∈ Γ ∧ ∀ x : α p.1, p.2 ≠ fun _ => Term.var x) ∨
    ∃ X Y : α p.1, XItem.ded X p.2 ∈ Γ ∧ XItem.ded Y p.2 ∈ Γ ∧ X ≠ Y}

/-- The values the normalisation constraints carry. -/
def xNormVals (Γ : XSystem S α ι) : Set (XVal S α ι) := {p | XItem.norm p.2 ∈ Γ}

/-- `nps` is monotone in the system, as the thesis notes. -/
theorem xNps_mono {Γ Δ : XSystem S α ι} (h : Γ ⊆ Δ) : xNps Γ ⊆ xNps Δ := by
  rintro p (⟨X, hmem, hvar⟩ | ⟨X, Y, hX, hY, hne⟩)
  · exact Or.inl ⟨X, h hmem, hvar⟩
  · exact Or.inr ⟨X, Y, h hX, h hY, hne⟩

theorem xNormVals_mono {Γ Δ : XSystem S α ι} (h : Γ ⊆ Δ) : xNormVals Γ ⊆ xNormVals Δ :=
  fun _ hp => h hp

/-- Only the deduction constraints matter: a system whose constraints are among another's has no
more non-pre-resolved terms. -/
theorem xNps_mono_ded {Γ Δ : XSystem S α ι}
    (h : ∀ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Δ → XItem.ded X t ∈ Γ) :
    xNps Δ ⊆ xNps Γ := by
  rintro p (⟨X, hmem, hvar⟩ | ⟨X, Y, hX, hY, hne⟩)
  · exact Or.inl ⟨X, h _ _ _ hmem, hvar⟩
  · exact Or.inr ⟨X, Y, h _ _ _ hX, h _ _ _ hY, hne⟩

/-- Substituting the *recipes* changes no constraint's term. -/
@[simp] theorem xNps_xSubstSo (ρ : Subst S α α) (Γ : XSystem S α ι) :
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

/-! ## Lemma 4.14: substituting creates nothing new outside the substitution's image -/

section Subst

variable {μ : Subst S α α}

/-- A constraint of a substituted system comes from a constraint of the system. -/
theorem mem_xSubstFo_ded {Γ : XSystem S α ι} {τ : S.Srt} {X : α τ} {v : Val S α ι τ}
    (h : XItem.ded X v ∈ xSubstFo μ Γ) :
    ∃ t : Val S α ι τ, XItem.ded X t ∈ Γ ∧ v = Val.isubst (diag μ) t := by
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

/-- **Lemma 4.14.** A first-order substitution creates no non-pre-resolved term beyond the
instances of what was already one and the images of the variables it moves: if `tμ` is not
pre-resolved in `Σμ` while `t` was pre-resolved in `Σ`, then `t` is a variable the substitution
moves. -/
theorem xNps_xSubstFo {Γ : XSystem S α ι} {xs : List (Sigma α)}
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = .var p.2) :
    xNps (xSubstFo μ Γ) ⊆
      {q : XVal S α ι | ∃ p ∈ xNps Γ, q = ⟨p.1, Val.isubst (diag μ) p.2⟩} ∪
      {q : XVal S α ι | ∃ p ∈ xs, q = ⟨p.1, fun _ => μ p.1 p.2⟩} := by
  rintro ⟨τ, v⟩ hq
  rw [xNps, Set.mem_ofPred_eq] at hq
  dsimp only at hq
  rcases hq with ⟨X, hmem, hvar⟩ | ⟨X, Y, hX, hY, hne⟩
  · obtain ⟨t, hmem', hv⟩ := mem_xSubstFo_ded hmem
    subst v
    by_cases ht : ∃ x : α τ, t = fun _ => Term.var x
    · -- the constraint asked for a variable, so the substitution moved it
      obtain ⟨x, rfl⟩ := ht
      refine Or.inr ⟨⟨τ, x⟩, ?_, rfl⟩
      by_contra hx
      refine hvar x ?_
      have h1 : μ τ x = Term.var x := hsupp ⟨τ, x⟩ hx
      change (fun _ => μ τ x : Val S α ι τ) = fun _ => Term.var x
      rw [h1]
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
      by_cases hvt : ∃ x : α τ, t = fun _ => Term.var x
      · obtain ⟨x, rfl⟩ := hvt
        by_cases hvt' : ∃ x' : α τ, t' = fun _ => Term.var x'
        · obtain ⟨x', rfl⟩ := hvt'
          -- two distinct variables with the same image: one of them is moved
          by_cases hx : (⟨τ, x⟩ : Sigma α) ∈ xs
          · exact Or.inr ⟨⟨τ, x⟩, hx, rfl⟩
          · refine Or.inr ⟨⟨τ, x'⟩, ?_, ?_⟩
            · by_contra hx'
              refine htt ?_
              have h1 : μ τ x = Term.var x := hsupp ⟨τ, x⟩ hx
              have h2 : μ τ x' = Term.var x' := hsupp ⟨τ, x'⟩ hx'
              have h3 : (fun _ => μ τ x : Val S α ι τ) = fun _ => μ τ x' := ht'
              rw [h1, h2] at h3
              exact h3
            · have h1 : μ τ x = Term.var x := hsupp ⟨τ, x⟩ hx
              have h3 : (fun _ => μ τ x : Val S α ι τ) = fun _ => μ τ x' := ht'
              rw [← h3]
              rfl
        · exact Or.inl ⟨⟨τ, t'⟩, Or.inl ⟨Y, htmem', fun x' hx' => hvt' ⟨x', hx'⟩⟩,
            congrArg (Sigma.mk τ) ht'⟩
      · exact Or.inl ⟨⟨τ, t⟩, Or.inl ⟨X, htmem, fun x hx => hvt ⟨x, hx⟩⟩, rfl⟩

end Subst

end Procedure
