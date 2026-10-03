import Procedure.Fresh
import Procedure.Strat

/-!
# The two kinds of variable stay disjoint (§4.1)

`Procedure/Fresh.lean` asks a system for `XKindsOk` before it builds §4.1.1's fresh constants: a
constraint's second-order variable occurs in no value, *unless it is the variable it deduces*, which
is how chapter 3 writes a constraint (`ofItem` turns `X ▷? x` into `XItem.ded x (fun _ => .var x)`,
one variable on both sides — the same encoding choice the marking's fourth kind is about). Without
that condition the pairing the construction needs is not well defined, so Proposition 4.5(1) in its
unconditional form (`xSatisfiable_of_resolved'`) could not be applied to a system reached by a
derivation, and the correctness statement had to take the constants as data.

This file is the missing invariant: **the rules keep the two kinds disjoint**, from an initial
system, so the constants exist for every system a derivation reaches
(`exists_freshConsts_of_derivation`) and the procedure's answer is correct with nothing assumed of
the system it reached (`sol_of_resolved_derivation'`).

The argument is uniform, and rests on the same two premises as §4.3.5: the variables a rule invents
are fresh for `var(Σ)`, and the unifiers create no variables — their support *and* their images stay
inside the terms they unify. Two lemmas about `xSubstFo μ Σ ++ xRecordsFo xs μ` carry all four
unifying rules: the value variables of what a step produces stay inside any set that holds the old
ones, the support and the images (`mem_of_mem_xValVars_substFo`), and a variable the unifier moves
leaves the values for good (`not_mem_xValVars_substFo`).
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section Reading

/-! ## Reading a constraint through a step -/

/-- A substituted item is a constraint only if it was one, its value substituted. -/
theorem eq_ded_substFo {μ : Subst S α α} {jt : XItem S α ι} {τ : S.Srt} {X : α τ}
    {t' : Val S α ι τ} (h : XItem.substFo μ jt = XItem.ded X t') :
    ∃ t : Val S α ι τ, jt = XItem.ded X t ∧ t' = Val.isubst (diag μ) t := by
  cases jt with
  | ded Y t =>
    rw [XItem.substFo, XItem.ded.injEq] at h
    obtain ⟨rfl, hY, ht⟩ := h
    obtain rfl : Y = X := eq_of_heq hY
    exact ⟨t, rfl, (eq_of_heq ht).symm⟩
  | _ => exact absurd h (by simp [XItem.substFo])

/-- And a second-order substitution leaves the constraints alone. -/
theorem eq_ded_substSo {ρ : Subst S α α} {jt : XItem S α ι} {τ : S.Srt} {X : α τ}
    {t' : Val S α ι τ} (h : XItem.substSo ρ jt = XItem.ded X t') : jt = XItem.ded X t' := by
  cases jt with
  | ded Y t => exact h
  | _ => exact absurd h (by simp [XItem.substSo])

/-- A narrowed item is a constraint only if it was one, its value replaced. -/
theorem eq_ded_narrows {ρ : ElemRepl S α} {jt : XItem S α ι} {τ : S.Srt} {X : α τ}
    {t' : Val S α ι τ} (h : XItem.Narrows ρ jt (XItem.ded X t')) :
    ∃ t : Val S α ι τ, jt = XItem.ded X t ∧ ∀ i, SynReplaces ρ (t i) (t' i) := by
  cases h with
  | ded X h => exact ⟨_, rfl, h⟩

/-- A constraint of a system whose recipes are substituted is one of the system. -/
theorem mem_of_mem_xSubstSo {ρ : Subst S α α} {Δ : XSystem S α ι} {τ : S.Srt} {X : α τ}
    {t : Val S α ι τ} (h : XItem.ded X t ∈ xSubstSo ρ Δ) : XItem.ded X t ∈ Δ := by
  obtain ⟨jt, hjt, hje⟩ := List.mem_map.mp h
  exact eq_ded_substSo hje ▸ hjt

end Reading

section KindsInv

variable [DecidableEq (Sigma α)]

/-! ## The value variables of a substituted system -/

/-- **Where the value variables of a substituted system come from.** A set that holds the old
values' variables and the unifier's support, and that the unifier's images stay inside, holds the
value variables of what the step produces. -/
theorem mem_of_mem_xValVars_substFo {μ : Subst S α α} {xs : List (Sigma α)} {Δ : XSystem S α ι}
    {V : Set (Sigma α)} (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ V) (hΔ : xValVars Δ ⊆ V)
    (hxs : ∀ p ∈ xs, p ∈ V) {p : Sigma α}
    (hp : p ∈ xValVars (xSubstFo μ Δ ++ xRecordsFo xs μ)) : p ∈ V := by
  obtain ⟨it, hit, hp⟩ := Set.mem_iUnion₂.mp hp
  -- what the unifier puts at a variable of the set stays in it
  have himg : ∀ q ∈ V, ∀ r ∈ (μ q.1 q.2).varFinset, r ∈ V := by
    intro q hq r hr
    by_cases hqxs : q ∈ xs
    · exact hμvars q hqxs r hr
    · rw [hsupp q hqxs, Term.varFinset_var, Finset.mem_singleton] at hr
      have hr' : r = q := hr
      exact hr' ▸ hq
  rcases List.mem_append.mp hit with hit | hit
  · obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
    rw [XItem.valVars_substFo] at hp
    obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.mp hp
    exact himg q (hΔ (Set.mem_biUnion hjt hq)) p (Finset.mem_coe.mp hpq)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hit
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
    exact himg q (hxs q hq) p (Finset.mem_coe.mp hj)

/-- **And a variable the unifier moves leaves the values for good**: the images avoid the support,
so nothing puts it back. -/
theorem not_mem_xValVars_substFo {μ : Subst S α α} {xs : List (Sigma α)} {Δ : XSystem S α ι}
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs) {p : Sigma α} (hpxs : p ∈ xs) :
    p ∉ xValVars (xSubstFo μ (ι := ι) Δ ++ xRecordsFo xs μ) := by
  intro hp
  obtain ⟨it, hit, hp⟩ := Set.mem_iUnion₂.mp hp
  rcases List.mem_append.mp hit with hit | hit
  · obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
    rw [XItem.valVars_substFo] at hp
    obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.mp hp
    by_cases hqxs : q ∈ xs
    · exact hμimg q hqxs p (Finset.mem_coe.mp hpq) hpxs
    · rw [hsupp q hqxs, Term.varFinset_var, Finset.mem_coe, Finset.mem_singleton] at hpq
      have hpq' : p = q := hpq
      exact hqxs (hpq' ▸ hpxs)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hit
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
    exact hμimg q hq p (Finset.mem_coe.mp hj) hpxs

/-! ## The two shapes a rule has

Nine of the ten rules produce a system of one of two shapes: the old one with items added or
replaced, adding no value the old system did not have, or that substituted by a unifier with the
bindings recorded. One lemma each carries them.
-/

/-- **A rule that adds no value keeps the two kinds disjoint**: its constraints are the old ones, or
new ones whose variable no value mentions. -/
theorem xKindsOk_of_no_new_values {Γ Γ' : XSystem S α ι} (hval : xValVars Γ' ⊆ xValVars Γ)
    (hded : ∀ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Γ' →
      XItem.ded X t ∈ Γ ∨ (⟨τ, X⟩ : Sigma α) ∉ xValVars Γ)
    (h : XKindsOk Γ) : XKindsOk Γ' := by
  intro it hit τ X t heq
  subst heq
  rcases hded τ X t hit with hj | hX
  · rcases h _ hj X t rfl with hX | ht
    · exact Or.inl fun hc => hX (hval hc)
    · exact Or.inr ht
  · exact Or.inl fun hc => hX (hval hc)

/-- **And so does a rule that unifies.** `V` is the set the unifier works inside: it holds the old
values' variables, the support and the images, and every variable in it is either one the old values
mentioned or one the rule invented — fresh for `var(Σ)`. The constraints of the system the step
substitutes are the old ones, up to a transformation that leaves a constraint on a variable alone —
`Narrowing` replaces inside the values, and a variable has no redex — or new ones whose variable is
outside `V`. -/
theorem xKindsOk_substFo {Γ Δ : XSystem S α ι} {μ : Subst S α α} {xs : List (Sigma α)}
    {V : Set (Sigma α)} (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ V)
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs)
    (hΔ : xValVars Δ ⊆ V) (hxs : ∀ p ∈ xs, p ∈ V)
    (hV : ∀ p ∈ V, p ∈ xValVars Γ ∨ p ∉ xVars Γ)
    (hded : ∀ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Δ →
      (∃ t₀ : Val S α ι τ, XItem.ded X t₀ ∈ Γ ∧
        (t₀ = (fun _ => Term.var X) → t = fun _ => Term.var X)) ∨ (⟨τ, X⟩ : Sigma α) ∉ V)
    (h : XKindsOk Γ) : XKindsOk (xSubstFo μ Δ ++ xRecordsFo xs μ) := by
  intro it hit τ X t'' heq
  subst heq
  -- the constraint comes from the substituted system, the records being resolutions
  have hjt : ∃ t : Val S α ι τ, XItem.ded X t ∈ Δ ∧ t'' = Val.isubst (diag μ) t := by
    rcases List.mem_append.mp hit with hit | hit
    · obtain ⟨jt, hjt, hje⟩ := List.mem_map.mp hit
      obtain ⟨t, rfl, ht⟩ := eq_ded_substFo hje
      exact ⟨t, hjt, ht⟩
    · obtain ⟨q, -, hq⟩ := List.mem_map.mp hit
      exact absurd hq (by simp)
  obtain ⟨t, htΔ, rfl⟩ := hjt
  -- a variable of the set the unifier moves is gone from the values for good
  have hgone : (⟨τ, X⟩ : Sigma α) ∈ xs →
      (⟨τ, X⟩ : Sigma α) ∉ xValVars (xSubstFo μ (ι := ι) Δ ++ xRecordsFo xs μ) :=
    fun hX => not_mem_xValVars_substFo hsupp hμimg hX
  have hout : (⟨τ, X⟩ : Sigma α) ∉ V →
      (⟨τ, X⟩ : Sigma α) ∉ xValVars (xSubstFo μ (ι := ι) Δ ++ xRecordsFo xs μ) :=
    fun hX hc => hX (mem_of_mem_xValVars_substFo hsupp hμvars hΔ hxs hc)
  rcases hded τ X t htΔ with ⟨t₀, ht₀, ht₀t⟩ | hX
  · -- an old constraint: what the old system said about its variable still holds
    have hXded : (⟨τ, X⟩ : Sigma α) ∈ xVars Γ :=
      mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _
        (List.mem_map.mpr ⟨XItem.ded X t₀, ht₀, rfl⟩)))
    rcases h _ ht₀ X t₀ rfl with hX | ht₀eq
    · refine Or.inl (hout fun hc => ?_)
      rcases hV _ hc with hc' | hc'
      · exact hX hc'
      · exact hc' hXded
    · -- its value is the variable itself, and the unifier either keeps it or removes it
      rw [ht₀t ht₀eq]
      by_cases hXxs : (⟨τ, X⟩ : Sigma α) ∈ xs
      · exact Or.inl (hgone hXxs)
      · refine Or.inr ?_
        rw [isubst_var]
        funext i
        exact hsupp (⟨τ, X⟩ : Sigma α) hXxs
  · exact Or.inl (hout hX)

/-! ## Bookkeeping about the values -/

/-- The value variables of a system are those of its items. -/
theorem xValVars_subset_of_items {Δ : XSystem S α ι} {V : Set (Sigma α)}
    (h : ∀ jt ∈ Δ, XItem.valVars jt ⊆ V) : xValVars Δ ⊆ V := by
  intro p hp
  obtain ⟨jt, hjt, hp⟩ := Set.mem_iUnion₂.mp hp
  exact h jt hjt hp

theorem valVars_subset_xValVars {Γ : XSystem S α ι} {it : XItem S α ι} (hit : it ∈ Γ) :
    XItem.valVars it ⊆ xValVars Γ := fun _ hp => Set.mem_biUnion hit hp

/-- **Where the values of a narrowed system live**: the replacement puts the rewrite rule's
right-hand side in, whose variables are the left-hand side's, and the step records the redex's
arguments, whose variables the system already had. -/
theorem xValVars_narrows {Γ Γ'' : XSystem S α ι} {ρ₀ : ElemRepl S α}
    {l : Term S α (S.resSort ρ₀.head)}
    (hrvars : ρ₀.target.varFinset ⊆ l.varFinset)
    (hnar : List.Forall₂ (XItem.Narrows ρ₀) Γ Γ'')
    (ht₀vars : ∀ p ∈ (Term.app ρ₀.head rfl ρ₀.args).varFinset, p ∈ xValVars Γ) :
    xValVars (Γ'' ++ xNorms (ι := ι) ρ₀) ⊆ xValVars Γ ∪ ↑l.varFinset := by
  refine xValVars_subset_of_items fun jt hjt => ?_
  rcases List.mem_append.mp hjt with hj | hj
  · obtain ⟨it, hit, hnarrow⟩ := exists_mem_of_forall₂_right hnar hj
    intro p hp
    have hval : ∀ {υ : S.Srt} {u u' : Val S α ι υ}, (∀ i, SynReplaces ρ₀ (u i) (u' i)) →
        (∀ q ∈ Val.vars u, q ∈ XItem.valVars it) → p ∈ Val.vars u' →
        p ∈ xValVars Γ ∪ (↑l.varFinset : Set (Sigma α)) := by
      intro υ u u' hrep hsub hpu
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hpu
      rcases varFinset_synReplaces (hrep i) (Finset.mem_coe.mp hi) with hold | ⟨hp', -⟩
      · exact Or.inl (Set.mem_biUnion hit
          (hsub p (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hold⟩)))
      · exact Or.inr (Finset.mem_coe.mpr (hrvars hp'))
    cases hnarrow with
    | pub w => exact absurd hp (by simp [XItem.valVars])
    | ded X hr => exact hval hr (fun _ hq => hq) hp
    | know M hr => exact hval hr (fun _ hq => hq) hp
    | eq hu hv =>
      rcases hp with hp | hp
      · exact hval hu (fun _ hq => Or.inl hq) hp
      · exact hval hv (fun _ hq => Or.inr hq) hp
    | neq hu hv =>
      rcases hp with hp | hp
      · exact hval hu (fun _ hq => Or.inl hq) hp
      · exact hval hv (fun _ hq => Or.inr hq) hp
    | norm u => exact Or.inl (Set.mem_biUnion hit hp)
    | solFo x u => exact Or.inl (Set.mem_biUnion hit hp)
    | eqn Zs M N => exact absurd hp (by simp [XItem.valVars])
    | solSo X M => exact absurd hp (by simp [XItem.valVars])
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
    intro p hp
    obtain ⟨j, hj'⟩ := Set.mem_iUnion.mp hp
    refine Or.inl (ht₀vars p ?_)
    rw [Term.varFinset_app, Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i, Finset.mem_coe.mp hj'⟩

/-- **The separation, read item by item.** -/
theorem sep_of_items {Γ Δ : XSystem S α ι}
    (hval : ∀ jt ∈ Δ, XItem.valVars jt ⊆ xValVars Γ)
    (hintro : ∀ jt ∈ Δ, ∀ p ∈ XItem.intro jt, p ∈ xIntro Γ ∨ p ∉ xValVars Δ)
    (h : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ) : ∀ p ∈ xValVars Δ, p ∉ xIntro Δ := by
  intro p hp hc
  obtain ⟨jt, hjt, hpjt⟩ := Set.mem_iUnion₂.mp hc
  rcases hintro jt hjt p hpjt with h1 | h1
  · exact h p (xValVars_subset_of_items hval hp) h1
  · exact h1 hp

/-- A second-order substitution leaves the values alone. -/
theorem xValVars_xSubstSo (ρ : Subst S α α) (Δ : XSystem S α ι) :
    xValVars (xSubstSo ρ Δ) = xValVars Δ := by
  ext p
  constructor
  · intro hp
    obtain ⟨it, hit, hp⟩ := Set.mem_iUnion₂.mp hp
    obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
    rw [XItem.valVars_substSo] at hp
    exact Set.mem_biUnion hjt hp
  · intro hp
    obtain ⟨jt, hjt, hp⟩ := Set.mem_iUnion₂.mp hp
    refine Set.mem_biUnion (List.mem_map.mpr ⟨jt, hjt, rfl⟩) ?_
    rw [XItem.valVars_substSo]
    exact hp

/-! ### §4.1's separation of the kinds, as an invariant

The condition `hsep` of `lem:comp_project`'s encoding — no variable a value mentions is one the
system introduces — is the price §4.1's three kinds of variable are paid with (finding 53). It is a
condition on the system alone, and the pre-resolution rules keep it: they add no value the old
system did not have, and what they introduce is either a variable the old system already introduced
or one the step invents, which no value of the new system mentions.
-/

/-- **Coalesce keeps it**: the constraint it resolves becomes a record, which carries no value and
introduces the same variable. -/
theorem sep_coalesce {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ} {t : Val S α ι τ}
    (h : ∀ p ∈ xValVars (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)),
      p ∉ xIntro (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))) :
    ∀ p ∈ xValVars (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))),
      p ∉ xIntro (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) := by
  -- the two systems have the same items but for the one the step replaces
  have hmem : ∀ jt ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃),
      jt ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) ∨
        jt = XItem.solSo X₂ (Term.var X₁) := by
    intro jt hjt
    rcases List.mem_append.mp hjt with hj | hj
    · exact Or.inl (List.mem_append_left _ hj)
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact Or.inl (List.mem_append_right _ (List.mem_cons_self ..))
      · rcases List.mem_append.mp hj with hj | hj
        · exact Or.inl (List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_append_left _ hj)))
        · rcases List.mem_cons.mp hj with rfl | hj
          · exact Or.inr rfl
          · exact Or.inl (List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (List.mem_cons_of_mem _ hj))))
  have hX₂ : (⟨τ, X₂⟩ : Sigma α)
      ∈ xIntro (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) :=
    mem_xIntro_of_mem (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_cons_self ..)))) (by simp)
  refine sep_of_items (fun jt hjt => ?_) (fun jt hjt p hp => Or.inl ?_) h
  · obtain ⟨kt, hkt, rfl⟩ := List.mem_map.mp hjt
    rw [XItem.valVars_substSo]
    rcases hmem kt hkt with hk | rfl
    · exact valVars_subset_xValVars hk
    · simp [XItem.valVars]
  · obtain ⟨kt, hkt, rfl⟩ := List.mem_map.mp hjt
    rw [XItem.intro_substSo] at hp
    rcases hmem kt hkt with hk | rfl
    · exact mem_xIntro_of_mem hk hp
    · rw [XItem.intro_solSo, Set.mem_singleton_iff] at hp
      exact hp ▸ hX₂

/-- **Imitate keeps it**: the values it inserts are the arguments of the one it resolves, and the
variables it introduces are fresh for the whole system. -/
theorem sep_imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hXs : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉
      xVars (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (h : ∀ p ∈ xValVars (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂),
      p ∉ xIntro (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)) :
    ∀ p ∈ xValVars (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)),
      p ∉ xIntro (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)) := by
  set Γ : XSystem S α ι := Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂
    with hΓ
  have hitX : XItem.ded X (fun j => Term.app f hf fun i => ts i j) ∈ Γ := by
    rw [hΓ]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  -- the items of the new system: the old ones, the arguments' constraints, and the record
  have hmem : ∀ jt ∈ Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
      XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂,
      jt ∈ Γ ∨ (∃ i, jt = XItem.ded (Xs i) (ts i)) ∨
        jt = XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) := by
    intro jt hjt
    rcases List.mem_append.mp hjt with hj | hj
    · rcases List.mem_append.mp hj with hj | hj
      · exact Or.inl (by rw [hΓ]; exact List.mem_append_left _ hj)
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
        exact Or.inr (Or.inl ⟨i, rfl⟩)
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (by rw [hΓ]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hj))
  -- an argument's variables are the resolved value's
  have hargs : ∀ i, XItem.valVars (XItem.ded (Xs i) (ts i) : XItem S α ι) ⊆ xValVars Γ := by
    intro i p hp
    refine valVars_subset_xValVars hitX ?_
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    rw [Finset.mem_coe, Term.varFinset_app, Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i, Finset.mem_coe.mp hj⟩
  have hvalΔ : ∀ jt ∈ xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
      (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂),
      XItem.valVars jt ⊆ xValVars Γ := by
    intro jt hjt
    obtain ⟨kt, hkt, rfl⟩ := List.mem_map.mp hjt
    rw [XItem.valVars_substSo]
    rcases hmem kt hkt with hk | ⟨i, rfl⟩ | rfl
    · exact valVars_subset_xValVars hk
    · exact hargs i
    · simp [XItem.valVars]
  refine sep_of_items hvalΔ (fun jt hjt p hp => ?_) h
  obtain ⟨kt, hkt, rfl⟩ := List.mem_map.mp hjt
  rw [XItem.intro_substSo] at hp
  rcases hmem kt hkt with hk | ⟨i, rfl⟩ | rfl
  · exact Or.inl (mem_xIntro_of_mem hk hp)
  · rw [XItem.intro_ded, Set.mem_singleton_iff] at hp
    subst hp
    refine Or.inr fun hc => hXs i ?_
    exact Set.mem_union_left _ (Set.mem_union_left _ (xValVars_subset_of_items hvalΔ hc))
  · rw [XItem.intro_solSo, Set.mem_singleton_iff] at hp
    exact Or.inl (hp ▸ mem_xIntro_of_mem hitX (by simp))

/-- **Project keeps it**: the values it substitutes keep their variables inside the two it unifies,
which are the system's own, and what it records is a variable the unifier has removed from the
values for good. -/
theorem sep_project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {t : Val S α ι τ}
    {M : Term S α τ} {f : S.Op} {hf : S.resSort f = τ}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)} {μ : Subst S α α}
    {xs : List (Sigma α)}
    (hrule : XRule (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) M t)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ Val.vars t ∪
      Val.vars (fun j => Term.app f hf fun i => ts i j : Val S α ι τ))
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs)
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ Val.vars t ∪ Val.vars (fun j => Term.app f hf fun i => ts i j : Val S α ι τ))
    (h : ∀ p ∈ xValVars (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂),
      p ∉ xIntro (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)) :
    ∀ p ∈ xValVars (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
        xRecordsFo xs μ),
      p ∉ xIntro (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
        xRecordsFo xs μ) := by
  set Γ : XSystem S α ι := Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂
    with hΓ
  have hXded : XItem.ded X (fun j => Term.app f hf fun i => ts i j : Val S α ι τ) ∈ Γ := by
    rw [hΓ]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  -- the two values the unifier works on are the system's own
  have htwo : ∀ p ∈ Val.vars t ∪
      Val.vars (fun j => Term.app f hf fun i => ts i j : Val S α ι τ), p ∈ xValVars Γ := by
    intro p hp
    rcases Set.mem_union _ _ _ |>.mp hp with hp | hp
    · exact Set.mem_biUnion hrule hp
    · exact Set.mem_biUnion hXded hp
  have hmem : ∀ jt ∈ Γ₁ ++ XItem.solSo X M :: Γ₂, jt ∈ Γ ∨ jt = XItem.solSo X M := by
    intro jt hjt
    rcases List.mem_append.mp hjt with hj | hj
    · exact Or.inl (by rw [hΓ]; exact List.mem_append_left _ hj)
    rcases List.mem_cons.mp hj with rfl | hj
    · exact Or.inr rfl
    · exact Or.inl (by rw [hΓ]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hj))
  -- the values of the substituted system stay inside the old ones' variables
  have hsub : xValVars (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ⊆ xValVars Γ := by
    rw [xValVars_xSubstSo]
    refine xValVars_subset_of_items fun jt hjt => ?_
    rcases hmem jt hjt with hj | rfl
    · exact valVars_subset_xValVars hj
    · simp [XItem.valVars]
  intro p hp hc
  have hpΓ : p ∈ xValVars Γ :=
    mem_of_mem_xValVars_substFo hsupp (fun q hq r hr => htwo r (hμvars q hq r hr)) hsub
      (fun q hq => htwo q (hxs q hq)) hp
  -- what the step introduces: the old variables, and the records' own
  rw [xIntro_append, xIntro_substFo, xIntro_substSo] at hc
  rcases hc with hc | hc
  · obtain ⟨jt, hjt, hpjt⟩ := Set.mem_iUnion₂.mp hc
    rcases hmem jt hjt with hj | rfl
    · exact h p hpΓ (mem_xIntro_of_mem hj hpjt)
    · rw [XItem.intro_solSo, Set.mem_singleton_iff] at hpjt
      exact h p hpΓ (hpjt ▸ mem_xIntro_of_mem hXded (by simp))
  · -- a record's variable is one the unifier moved, and those are gone from the values
    obtain ⟨jt, hjt, hpjt⟩ := Set.mem_iUnion₂.mp hc
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hjt
    rw [XItem.intro_solFo, Set.mem_singleton_iff] at hpjt
    exact not_mem_xValVars_substFo hsupp hμimg (hpjt ▸ hq) hp


/-- **`Constrain` keeps the two kinds separated.** It removes an equality constraint and
substitutes the unifier it found; the variables that unifier moves are the two values' own and are
gone from the values after it, so the records it leaves introduce nothing a value still mentions. -/
theorem sep_constrain {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {u v : Val S α ι τ}
    {μ : Subst S α α} {xs : List (Sigma α)}
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ Val.vars u ∪ Val.vars v)
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs)
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ Val.vars u ∪ Val.vars v)
    (h : ∀ p ∈ xValVars (Γ₁ ++ XItem.eq u v :: Γ₂),
      p ∉ xIntro (Γ₁ ++ XItem.eq u v :: Γ₂)) :
    ∀ p ∈ xValVars (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ),
      p ∉ xIntro (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) := by
  set Γ : XSystem S α ι := Γ₁ ++ XItem.eq u v :: Γ₂ with hΓ
  have heq : XItem.eq u v ∈ Γ := by
    rw [hΓ]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  have htwo : ∀ p ∈ Val.vars u ∪ Val.vars v, p ∈ xValVars Γ := fun p hp =>
    Set.mem_biUnion heq hp
  have hmem : ∀ jt ∈ Γ₁ ++ Γ₂ ++ [XItem.norm u], jt ∈ Γ ∨ jt = XItem.norm u := by
    intro jt hjt
    rcases List.mem_append.mp hjt with hj | hj
    · rcases List.mem_append.mp hj with hk | hk
      · exact Or.inl (by rw [hΓ]; exact List.mem_append_left _ hk)
      · exact Or.inl (by rw [hΓ]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hk))
    · exact Or.inr (by simpa using hj)
  have hsub : xValVars (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ⊆ xValVars Γ := by
    refine xValVars_subset_of_items fun jt hjt => ?_
    rcases hmem jt hjt with hj | rfl
    · exact valVars_subset_xValVars hj
    · exact fun q hq => htwo q (Set.mem_union_left _ hq)
  intro p hp hc
  have hpΓ : p ∈ xValVars Γ :=
    mem_of_mem_xValVars_substFo hsupp (fun q hq r hr => htwo r (hμvars q hq r hr)) hsub
      (fun q hq => htwo q (hxs q hq)) hp
  rw [xIntro_append, xIntro_substFo] at hc
  rcases hc with hc | hc
  · obtain ⟨jt, hjt, hpjt⟩ := Set.mem_iUnion₂.mp hc
    rcases hmem jt hjt with hj | rfl
    · exact h p hpΓ (mem_xIntro_of_mem hj hpjt)
    · exact absurd hpjt (by simp [XItem.intro, XItem.bound])
  · obtain ⟨jt, hjt, hpjt⟩ := Set.mem_iUnion₂.mp hc
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hjt
    rw [XItem.intro_solFo, Set.mem_singleton_iff] at hpjt
    exact not_mem_xValVars_substFo hsupp hμimg (hpjt ▸ hq) hp

/-- **`Narrowing` keeps the two kinds separated.** The values it leaves are the old ones with the
rewrite rule's right-hand side put in — whose variables are the rule's own, fresh for the system —
and then the unifier applied; the variables that unifier moves are gone from the values, so the
records it leaves introduce nothing a value still mentions. -/
theorem sep_narrowing {Γ Γ'' : XSystem S α ι} {ρ₀ : ElemRepl S α}
    {l : Term S α (S.resSort ρ₀.head)} {μ : Subst S α α} {xs : List (Sigma α)}
    (hrvars : ρ₀.target.varFinset ⊆ l.varFinset)
    (hnar : List.Forall₂ (XItem.Narrows ρ₀) Γ Γ'')
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ (Term.app ρ₀.head rfl ρ₀.args).varFinset ∪ l.varFinset)
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs)
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ (Term.app ρ₀.head rfl ρ₀.args).varFinset ∪ l.varFinset)
    (hlfresh : ∀ p ∈ l.varFinset, p ∉ xVars Γ)
    (ht₀vars : ∀ p ∈ (Term.app ρ₀.head rfl ρ₀.args).varFinset, p ∈ xValVars Γ)
    (h : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ) :
    ∀ p ∈ xValVars (xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo xs μ),
      p ∉ xIntro (xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo xs μ) := by
  have hredex : ∀ p ∈ (Term.app ρ₀.head rfl ρ₀.args).varFinset ∪ l.varFinset,
      p ∈ xValVars Γ ∪ (↑l.varFinset : Set (Sigma α)) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact Or.inl (ht₀vars p hp)
    · exact Or.inr (Finset.mem_coe.mpr hp)
  intro p hp hc
  have hpV : p ∈ xValVars Γ ∪ (↑l.varFinset : Set (Sigma α)) :=
    mem_of_mem_xValVars_substFo hsupp (fun q hq r hr => hredex r (hμvars q hq r hr))
      (xValVars_narrows hrvars hnar ht₀vars) (fun q hq => hredex q (hxs q hq)) hp
  rw [xIntro_append, xIntro_substFo, xIntro_append, xIntro_forall₂ hnar] at hc
  -- the blocks the rule adds introduce nothing, and the records introduce what the unifier moved
  rcases hc with (hc | hc) | hc
  · rcases hpV with hpΓ | hpl
    · exact h p hpΓ hc
    · exact hlfresh p (Finset.mem_coe.mp hpl) (mem_xVars_of_mem_xIntro hc)
  · obtain ⟨jt, hjt, hpjt⟩ := Set.mem_iUnion₂.mp hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hjt
    exact absurd hpjt (by simp)
  · obtain ⟨jt, hjt, hpjt⟩ := Set.mem_iUnion₂.mp hc
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hjt
    rw [XItem.intro_solFo, Set.mem_singleton_iff] at hpjt
    exact not_mem_xValVars_substFo hsupp hμimg (hpjt ▸ hq) hp

/-! ## The pre-resolution rules -/

/-- **Coalesce keeps the two kinds disjoint.** It adds no value — the constraint it resolves loses
the one it had — and its constraints are the old ones. -/
theorem xKindsOk_coalesce {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ} {t : Val S α ι τ}
    (h : XKindsOk (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))) :
    XKindsOk (xSubstSo (oneSubst X₂ (Term.var X₁))
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) := by
  set Γ := Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) with hΓ
  -- the items of the new system, before the substitution
  have hmem : ∀ jt ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃),
      jt ∈ Γ ∨ jt = XItem.solSo X₂ (Term.var X₁) := by
    intro jt hjt
    rcases List.mem_append.mp hjt with hj | hj
    · exact Or.inl (List.mem_append_left _ hj)
    rcases List.mem_cons.mp hj with rfl | hj
    · exact Or.inl (List.mem_append_right _ (List.mem_cons_self ..))
    rcases List.mem_append.mp hj with hj | hj
    · exact Or.inl (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hj)))
    rcases List.mem_cons.mp hj with rfl | hj
    · exact Or.inr rfl
    · exact Or.inl (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_cons_of_mem _ hj))))
  refine xKindsOk_of_no_new_values ?_ ?_ h
  · rw [xValVars_xSubstSo]
    refine xValVars_subset_of_items fun jt hjt => ?_
    rcases hmem jt hjt with hj | rfl
    · exact valVars_subset_xValVars hj
    · simp [XItem.valVars]
  · intro υ X t' hit
    rcases hmem _ (mem_of_mem_xSubstSo hit) with hj | hj
    · exact Or.inl hj
    · exact absurd hj (by simp)

/-- **Imitate keeps them disjoint.** The values it inserts are the arguments of the value it
resolves, and the variables its constraints ask for are fresh for every variable the system
mentions. -/
theorem xKindsOk_imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hXs : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉
      xVars (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (h : XKindsOk (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)) :
    XKindsOk (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
      (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)) := by
  set Γ := Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂ with hΓ
  have hXded : XItem.ded X (fun j => Term.app f hf fun i => ts i j : Val S α ι τ) ∈ Γ :=
    List.mem_append_right _ (List.mem_cons_self ..)
  -- an argument's variables are variables of the value it comes from
  have hts : ∀ i, Val.vars (ts i) ⊆ xValVars Γ := by
    intro i p hp
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
    refine Set.mem_biUnion hXded (Set.mem_iUnion.mpr ⟨j, ?_⟩)
    rw [Finset.mem_coe, Term.varFinset_app, Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i, Finset.mem_coe.mp hj⟩
  have hmem : ∀ jt ∈ Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
      XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂,
      jt ∈ Γ ∨ (∃ i, jt = XItem.ded (Xs i) (ts i)) ∨
        jt = XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) := by
    intro jt hjt
    rcases List.mem_append.mp hjt with hj | hj
    · rcases List.mem_append.mp hj with hj | hj
      · exact Or.inl (List.mem_append_left _ hj)
      · exact Or.inr (Or.inl ((List.mem_ofFn.mp hj).imp fun i hi => hi.symm))
    rcases List.mem_cons.mp hj with rfl | hj
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (List.mem_append_right _ (List.mem_cons_of_mem _ hj))
  refine xKindsOk_of_no_new_values ?_ ?_ h
  · rw [xValVars_xSubstSo]
    refine xValVars_subset_of_items fun jt hjt => ?_
    rcases hmem jt hjt with hj | ⟨i, rfl⟩ | rfl
    · exact valVars_subset_xValVars hj
    · exact hts i
    · simp [XItem.valVars]
  · intro υ Y t' hit
    rcases hmem _ (mem_of_mem_xSubstSo hit) with hj | ⟨i, hj⟩ | hj
    · exact Or.inl hj
    · rw [XItem.ded.injEq] at hj
      obtain ⟨rfl, hY, -⟩ := hj
      obtain rfl : Y = Xs i := eq_of_heq hY
      exact Or.inr fun hc => hXs i (mem_xVars_of_mem_xValVars hc)
    · exact absurd hj (by simp)

/-- **Project keeps them disjoint.** Its unifier works inside the two values it unifies, both of
which the system already had, and the constraint it resolves is the only one it touches. -/
theorem xKindsOk_project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {t : Val S α ι τ}
    {M : Term S α τ} {f : S.Op} {hf : S.resSort f = τ}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)} {μ : Subst S α α}
    {xs : List (Sigma α)}
    (hrule : XRule (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) M t)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ Val.vars t ∪
      Val.vars (fun j => Term.app f hf fun i => ts i j : Val S α ι τ))
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs)
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ Val.vars t ∪ Val.vars (fun j => Term.app f hf fun i => ts i j : Val S α ι τ))
    (h : XKindsOk (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)) :
    XKindsOk (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
      xRecordsFo xs μ) := by
  set Γ := Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂ with hΓ
  have hXded : XItem.ded X (fun j => Term.app f hf fun i => ts i j : Val S α ι τ) ∈ Γ :=
    List.mem_append_right _ (List.mem_cons_self ..)
  -- the two values the unifier works on are the system's own
  have htwo : ∀ p ∈ Val.vars t ∪
      Val.vars (fun j => Term.app f hf fun i => ts i j : Val S α ι τ), p ∈ xValVars Γ := by
    intro p hp
    rcases Set.mem_union _ _ _ |>.mp hp with hp | hp
    · exact Set.mem_biUnion hrule hp
    · exact Set.mem_biUnion hXded hp
  have hmem : ∀ jt ∈ Γ₁ ++ XItem.solSo X M :: Γ₂, jt ∈ Γ ∨ jt = XItem.solSo X M := by
    intro jt hjt
    rcases List.mem_append.mp hjt with hj | hj
    · exact Or.inl (List.mem_append_left _ hj)
    rcases List.mem_cons.mp hj with rfl | hj
    · exact Or.inr rfl
    · exact Or.inl (List.mem_append_right _ (List.mem_cons_of_mem _ hj))
  refine xKindsOk_substFo (V := xValVars Γ) hsupp (fun p hp q hq => htwo q (hμvars p hp q hq))
    hμimg ?_ (fun p hp => htwo p (hxs p hp)) (fun p hp => Or.inl hp) ?_ h
  · rw [xValVars_xSubstSo]
    refine xValVars_subset_of_items fun jt hjt => ?_
    rcases hmem jt hjt with hj | rfl
    · exact valVars_subset_xValVars hj
    · simp [XItem.valVars]
  · intro υ Y t' hit
    rcases hmem _ (mem_of_mem_xSubstSo hit) with hj | hj
    · exact Or.inl ⟨t', hj, fun h => h⟩
    · exact absurd hj (by simp)

/-! ## The main rules -/

/-- **Constrain keeps the two kinds disjoint.** Its unifier works inside the equation it solves, and
the normalisation condition it records is one of the two values. -/
theorem xKindsOk_constrain {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {u v : Val S α ι τ}
    {μ : Subst S α α} {xs : List (Sigma α)}
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ Val.vars u ∪ Val.vars v)
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs)
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ Val.vars u ∪ Val.vars v)
    (h : XKindsOk (Γ₁ ++ XItem.eq u v :: Γ₂)) :
    XKindsOk (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) := by
  set Γ := Γ₁ ++ XItem.eq u v :: Γ₂ with hΓ
  have heq : XItem.eq u v ∈ Γ := List.mem_append_right _ (List.mem_cons_self ..)
  have htwo : ∀ p ∈ Val.vars u ∪ Val.vars v, p ∈ xValVars Γ := fun p hp => Set.mem_biUnion heq hp
  have hmem : ∀ jt ∈ Γ₁ ++ Γ₂ ++ [XItem.norm u], jt ∈ Γ ∨ jt = XItem.norm u := by
    intro jt hjt
    rcases List.mem_append.mp hjt with hj | hj
    · rcases List.mem_append.mp hj with hj | hj
      · exact Or.inl (List.mem_append_left _ hj)
      · exact Or.inl (List.mem_append_right _ (List.mem_cons_of_mem _ hj))
    · exact Or.inr (by simpa using hj)
  refine xKindsOk_substFo (V := xValVars Γ) hsupp (fun p hp q hq => htwo q (hμvars p hp q hq))
    hμimg ?_ (fun p hp => htwo p (hxs p hp)) (fun p hp => Or.inl hp) ?_ h
  · refine xValVars_subset_of_items fun jt hjt => ?_
    rcases hmem jt hjt with hj | rfl
    · exact valVars_subset_xValVars hj
    · exact fun p hp => htwo p (Or.inl hp)
  · intro υ Y t' hit
    rcases hmem _ hit with hj | hj
    · exact Or.inl ⟨t', hj, fun h => h⟩
    · exact absurd hj (by simp)

/-- **Discard keeps them disjoint.** The equation it records has no value at all. -/
theorem xKindsOk_discard {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M N : Term S α τ}
    {t : Val S α ι τ} (h : XKindsOk (Γ₁ ++ XItem.know M t :: Γ₂)) :
    XKindsOk (Γ₁ ++ XItem.eqn [] N M :: Γ₂) := by
  set Γ := Γ₁ ++ XItem.know M t :: Γ₂ with hΓ
  have hmem : ∀ jt ∈ Γ₁ ++ (XItem.eqn [] N M : XItem S α ι) :: Γ₂,
      jt ∈ Γ ∨ jt = XItem.eqn [] N M := by
    intro jt hjt
    rcases List.mem_append.mp hjt with hj | hj
    · exact Or.inl (List.mem_append_left _ hj)
    rcases List.mem_cons.mp hj with rfl | hj
    · exact Or.inr rfl
    · exact Or.inl (List.mem_append_right _ (List.mem_cons_of_mem _ hj))
  refine xKindsOk_of_no_new_values ?_ ?_ h
  · refine xValVars_subset_of_items fun jt hjt => ?_
    rcases hmem jt hjt with hj | rfl
    · exact valVars_subset_xValVars hj
    · simp [XItem.valVars]
  · intro υ Y t' hit
    rcases hmem _ hit with hj | hj
    · exact Or.inl hj
    · exact absurd hj (by simp)

/-- **Relate keeps them disjoint.** The value of the constraint it opens is the matched rule's own,
and the variable it asks for is fresh for every variable the system mentions. -/
theorem xKindsOk_relate {Γ : XSystem S α ι} {τ : S.Srt} {X₀ : α τ} {M₀ : Term S α τ}
    {t₀ : Val S α ι τ} (hrule : XRule Γ M₀ t₀) (hX₀ : (⟨τ, X₀⟩ : Sigma α) ∉ xVars Γ)
    (h : XKindsOk Γ) :
    XKindsOk (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) := by
  have ht₀ : Val.vars t₀ ⊆ xValVars Γ := by
    exact valVars_subset_xValVars hrule
  have hmem : ∀ jt ∈ Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀],
      jt ∈ Γ ∨ jt = XItem.ded X₀ t₀ ∨ jt = XItem.eqn [] (Term.var X₀) M₀ ∨
        jt = XItem.norm t₀ := by
    intro jt hjt
    rcases List.mem_append.mp hjt with hj | hj
    · exact Or.inl hj
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact Or.inr (Or.inl rfl)
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Or.inr (Or.inr (Or.inl rfl))
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact absurd hj (by simp)
  refine xKindsOk_of_no_new_values ?_ ?_ h
  · refine xValVars_subset_of_items fun jt hjt => ?_
    rcases hmem jt hjt with hj | rfl | rfl | rfl
    · exact valVars_subset_xValVars hj
    · exact ht₀
    · simp [XItem.valVars]
    · exact ht₀
  · intro υ Y t' hit
    rcases hmem _ hit with hj | hj | hj | hj
    · exact Or.inl hj
    · rw [XItem.ded.injEq] at hj
      obtain ⟨rfl, hY, -⟩ := hj
      obtain rfl : Y = X₀ := eq_of_heq hY
      exact Or.inr fun hc => hX₀ (mem_xVars_of_mem_xValVars hc)
    · exact absurd hj (by simp)
    · exact absurd hj (by simp)

/-- **Narrowing keeps them disjoint.** What the replacement puts inside the values are the rewrite
rule's own variables, fresh for the system, and a constraint on a variable is left alone: there is
no redex in a variable. -/
theorem xKindsOk_narrowing {Γ Γ'' : XSystem S α ι} {ρ₀ : ElemRepl S α}
    {l : Term S α (S.resSort ρ₀.head)} {μ : Subst S α α} {xs : List (Sigma α)}
    (hrvars : ρ₀.target.varFinset ⊆ l.varFinset)
    (hnar : List.Forall₂ (XItem.Narrows ρ₀) Γ Γ'')
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ (Term.app ρ₀.head rfl ρ₀.args).varFinset ∪ l.varFinset)
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs)
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ (Term.app ρ₀.head rfl ρ₀.args).varFinset ∪ l.varFinset)
    (hlfresh : ∀ p ∈ l.varFinset, p ∉ xVars Γ)
    (ht₀vars : ∀ p ∈ (Term.app ρ₀.head rfl ρ₀.args).varFinset, p ∈ xValVars Γ)
    (h : XKindsOk Γ) :
    XKindsOk (xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo xs μ) := by
  set V : Set (Sigma α) := xValVars Γ ∪ ↑l.varFinset with hV
  have hredex : ∀ p ∈ (Term.app ρ₀.head rfl ρ₀.args).varFinset ∪ l.varFinset, p ∈ V := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact Or.inl (ht₀vars p hp)
    · exact Or.inr (Finset.mem_coe.mpr hp)
  refine xKindsOk_substFo (V := V) hsupp (fun p hp q hq => hredex q (hμvars p hp q hq)) hμimg
    (xValVars_narrows hrvars hnar ht₀vars) (fun p hp => hredex p (hxs p hp)) ?_ ?_ h
  · -- what the set holds: the old values' variables, and the rule's own
    intro p hp
    rcases hp with hp | hp
    · exact Or.inl hp
    · exact Or.inr (hlfresh p (Finset.mem_coe.mp hp))
  · -- and its constraints are the old ones, their values replaced
    intro υ Y t' hit
    rcases List.mem_append.mp hit with hj | hj
    · obtain ⟨it, hit', hnarrow⟩ := exists_mem_of_forall₂_right hnar hj
      obtain ⟨t₀, rfl, hrep⟩ := eq_ded_narrows hnarrow
      refine Or.inl ⟨t₀, hit', fun ht₀ => ?_⟩
      funext i
      have := hrep i
      rw [ht₀] at this
      exact Replaces.var_inv this
    · obtain ⟨i, hj'⟩ := List.mem_ofFn.mp hj
      exact absurd hj' (by simp)

/-! ## The initial system -/

/-- **An initial system has the two kinds disjoint** — trivially, since `ofItem` writes every
constraint with the value its variable deduces. -/
theorem xKindsOk_ofCSystem {Γ₀ : CSystem S α ι} : XKindsOk (ofCSystem Γ₀) := by
  intro it hit τ X t heq
  obtain ⟨jt, -, hmem⟩ := List.mem_flatMap.mp hit
  cases jt with
  | ded x =>
    obtain rfl : it = XItem.ded x (fun _ => (Term.var x : Term S α _)) := by
      simpa [ofItem] using hmem
    rw [XItem.ded.injEq] at heq
    obtain ⟨rfl, hX, ht⟩ := heq
    obtain rfl : x = X := eq_of_heq hX
    exact Or.inr (eq_of_heq ht).symm
  | pub w t =>
    simp only [ofItem, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> exact absurd heq (by simp)
  | eq u v =>
    obtain rfl : it = XItem.eq u v := by simpa [ofItem] using hmem
    exact absurd heq (by simp)
  | neq u v =>
    obtain rfl : it = XItem.neq u v := by simpa [ofItem] using hmem
    exact absurd heq (by simp)

variable [Kinds S]

/-- **The two `Context` rules keep the kinds separated**, read at the block either of them inserts.
The values it carries are built from the holes' matched terms, whose variables `hqfresh` puts
outside the system, and what it introduces are the fresh variables the step invents, which `hYnew`
puts outside the system *and* outside the unifier's support — so no value of the new system
mentions them. -/
theorem sep_context_block {Γ₁ Γ₂ B : XSystem S α ι} {τ₀ : S.Srt} {l : Term S α τ₀}
    (d : Decomp l) {rcp : Subst S (Hole S α) α} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {μ : Subst S α α} {xs : List (Sigma α)}
    (hBval : ∀ jt ∈ B, XItem.valVars jt ⊆ ⋃ q ∈ d.pars, ↑(q.2).varFinset)
    (hBintro : ∀ p ∈ xIntro B, ∃ q ∈ d.ys ++ d.zs, p = (⟨q.1, Ys q⟩ : Sigma α))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs)
    (hμvars : ∀ p ∈ xs, ∀ p' ∈ (μ p.1 p.2).varFinset,
      ∃ q ∈ d.ls, p' ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
      xVars (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs} ∪ ⋃ q' ∈ d.pars, ↑(q'.2).varFinset)
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (h : ∀ p ∈ xValVars (Γ₁ ++ Γ₂), p ∉ xIntro (Γ₁ ++ Γ₂)) :
    ∀ p ∈ xValVars (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo xs μ),
      p ∉ xIntro (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo xs μ) := by
  have hLmem : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset,
      p ∈ xValVars (Γ₁ ++ Γ₂) ∪ ⋃ q' ∈ d.pars, (↑(q'.2).varFinset : Set (Sigma α)) :=
    fun q hq p hp => Or.inr (Set.mem_biUnion hq (Finset.mem_coe.mpr hp))
  have htv : ∀ q ∈ d.ls, Val.vars (tv q.1 q.2) ⊆ xValVars (Γ₁ ++ Γ₂) := by
    intro q hq
    exact valVars_subset_xValVars (hrules q hq)
  have hset : ∀ p : Sigma α, (∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset) →
      p ∈ xValVars (Γ₁ ++ Γ₂) ∪ ⋃ q' ∈ d.pars, (↑(q'.2).varFinset : Set (Sigma α)) := by
    rintro p ⟨q, hq, hp⟩
    rcases hp with hp | hp
    · exact Or.inl (htv q hq hp)
    · exact hLmem q (List.mem_append_left _ (List.mem_append_left _ hq)) p (Finset.mem_coe.mp hp)
  have hmem : ∀ jt ∈ Γ₁ ++ B ++ Γ₂, jt ∈ Γ₁ ++ Γ₂ ∨ jt ∈ B := by
    intro jt hjt
    rcases List.mem_append.mp hjt with hj | hj
    · rcases List.mem_append.mp hj with hj | hj
      · exact Or.inl (List.mem_append_left _ hj)
      · exact Or.inr hj
    · exact Or.inl (List.mem_append_right _ hj)
  have hvalsub : xValVars (Γ₁ ++ B ++ Γ₂)
      ⊆ xValVars (Γ₁ ++ Γ₂) ∪ ⋃ q' ∈ d.pars, (↑(q'.2).varFinset : Set (Sigma α)) := by
    refine xValVars_subset_of_items fun jt hjt => ?_
    rcases hmem jt hjt with hj | hj
    · exact fun p hp => Or.inl (Set.mem_biUnion hj hp)
    · exact fun p hp => Or.inr (hBval jt hj hp)
  intro p hp hc
  have hpV := mem_of_mem_xValVars_substFo hsupp
    (fun q hq r hr => hset r (hμvars q hq r hr)) hvalsub (fun q hq => hset q (hxs q hq)) hp
  rw [xIntro_append, xIntro_substFo] at hc
  rcases hc with hc | hc
  · obtain ⟨jt, hjt, hpjt⟩ := Set.mem_iUnion₂.mp hc
    rcases hmem jt hjt with hj | hj
    · -- an item of the old system introduces it, and both halves of the set exclude that
      rcases hpV with hpval | hppar
      · exact h p hpval (Set.mem_iUnion₂.mpr ⟨jt, hj, hpjt⟩)
      · obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.mp hppar
        exact hqfresh q hq p (Finset.mem_coe.mp hpq)
          (mem_xVars_of_mem_xIntro (Set.mem_iUnion₂.mpr ⟨jt, hj, hpjt⟩))
    · -- or the block does, and then it is one of the fresh variables the step invented
      obtain ⟨q, hq, rfl⟩ := hBintro p (Set.mem_iUnion₂.mpr ⟨jt, hj, hpjt⟩)
      rcases hpV with hpval | hppar
      · exact hYnew q hq (Or.inl (Or.inl (mem_xVars_of_mem_xValVars hpval)))
      · exact hYnew q hq (Or.inr hppar)
  · obtain ⟨jt, hjt, hpjt⟩ := Set.mem_iUnion₂.mp hc
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hjt
    rw [XItem.intro_solFo, Set.mem_singleton_iff] at hpjt
    exact not_mem_xValVars_substFo hsupp hμimg (hpjt ▸ hq) hp

/-- **`Context-1` keeps them separated**, its block being one of the two. -/
theorem sep_context₁ {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l)
    {rcp rcp' : Subst S (Hole S α) α} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (hrvars : ↑r.varFinset ⊆ d.lsVars)
    {Ys : (q : Sigma (Hole S α)) → α q.1} {μ : Subst S α α} {xs : List (Sigma α)}
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs)
    (hμvars : ∀ p ∈ xs, ∀ p' ∈ (μ p.1 p.2).varFinset,
      ∃ q ∈ d.ls, p' ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
      xVars (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs} ∪ ⋃ q' ∈ d.pars, ↑(q'.2).varFinset)
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (h : ∀ p ∈ xValVars (Γ₁ ++ Γ₂), p ∉ xIntro (Γ₁ ++ Γ₂)) :
    ∀ p ∈ xValVars (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ),
      p ∉ xIntro (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) :=
  sep_context_block d (d.valVars_block₁ Ys rcp rcp' hrvars)
    (fun _ hp => d.mem_intro_block₁ Ys rcp rcp' r hp) hrules hsupp hxs hμimg hμvars hYnew
    hqfresh h

/-- **And `Context-2` the same**, its block being the other. -/
theorem sep_context₂ {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {rcp : Subst S (Hole S α) α} {ctx' : Term S (Hole S α) τ₀}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {μ : Subst S α α} {xs : List (Sigma α)}
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs)
    (hμvars : ∀ p ∈ xs, ∀ p' ∈ (μ p.1 p.2).varFinset,
      ∃ q ∈ d.ls, p' ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
      xVars (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs} ∪ ⋃ q' ∈ d.pars, ↑(q'.2).varFinset)
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (h : ∀ p ∈ xValVars (Γ₁ ++ Γ₂), p ∉ xIntro (Γ₁ ++ Γ₂)) :
    ∀ p ∈ xValVars (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ),
      p ∉ xIntro (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) :=
  sep_context_block d (d.valVars_block₂ Ys rcp ctx')
    (fun _ hp => d.mem_intro_block₂ Ys rcp ctx' hp) hrules hsupp hxs hμimg hμvars hYnew
    hqfresh h

/-- **Context-1 keeps the two kinds disjoint.** The values it inserts are the terms its
decomposition's holes hold and the rewrite rule's right-hand side, whose variables are the rule's
own and fresh for the system; the variables its constraints ask for are fresh for those too. -/
theorem xKindsOk_context₁ {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l)
    {rcp rcp' : Subst S (Hole S α) α} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {μ : Subst S α α} {xs : List (Sigma α)}
    (hrvars : ↑r.varFinset ⊆ d.lsVars)
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs)
    (hμvars : ∀ p ∈ xs, ∀ p' ∈ (μ p.1 p.2).varFinset,
      ∃ q ∈ d.ls, p' ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
      xVars (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs} ∪ ⋃ q' ∈ d.pars, ↑(q'.2).varFinset)
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (h : XKindsOk (Γ₁ ++ Γ₂)) :
    XKindsOk (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) := by
  set Γ := Γ₁ ++ Γ₂ with hΓ
  set V : Set (Sigma α) := xValVars Γ ∪ ⋃ q ∈ d.pars, ↑(q.2).varFinset with hV
  have hlsPars : ∀ q ∈ d.ls, q ∈ d.pars :=
    fun q hq => List.mem_append_left _ (List.mem_append_left _ hq)
  have hysPars : ∀ q ∈ d.ys, q ∈ d.pars :=
    fun q hq => List.mem_append_left _ (List.mem_append_right _ hq)
  have hLmem : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∈ V := fun q hq p hp =>
    Or.inr (Set.mem_biUnion hq (Finset.mem_coe.mpr hp))
  have htv : ∀ q ∈ d.ls, Val.vars (tv q.1 q.2) ⊆ xValVars Γ := by
    intro q hq
    exact valVars_subset_xValVars (hrules q hq)
  have hset : ∀ p : Sigma α,
      (∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset) → p ∈ V := by
    rintro p ⟨q, hq, hp⟩
    rcases Set.mem_union _ _ _ |>.mp hp with hp | hp
    · exact Or.inl (htv q hq hp)
    · exact hLmem q (hlsPars q hq) p (Finset.mem_coe.mp hp)
  have hYout : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ V := by
    intro q hq hc
    rcases hc with hc | hc
    · exact hYnew q hq (Or.inl (Or.inl (mem_xVars_of_mem_xValVars hc)))
    · exact hYnew q hq (Or.inr hc)
  -- the block the step inserts
  have hblock : ∀ jt ∈ d.block₁ (ι := ι) Ys rcp rcp' r, XItem.valVars jt ⊆ V ∧
      ∀ (υ : S.Srt) (Y : α υ) (t : Val S α ι υ), jt = XItem.ded Y t → (⟨υ, Y⟩ : Sigma α) ∉ V := by
    intro jt hjt
    rw [Decomp.block₁] at hjt
    rcases List.mem_append.mp hjt with hj | hj
    · rcases List.mem_append.mp hj with hj | hj
      · rw [Decomp.constraints] at hj
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hj
        refine ⟨fun p hp => ?_, fun υ Y t hde => ?_⟩
        · obtain ⟨j, hj'⟩ := Set.mem_iUnion.mp hp
          exact hLmem q (hysPars q hq) p (Finset.mem_coe.mp hj')
        · rw [XItem.ded.injEq] at hde
          obtain ⟨rfl, hY, -⟩ := hde
          obtain rfl : Y = Ys q := (eq_of_heq hY).symm
          exact hYout q (List.mem_append_left _ hq)
      · rw [Decomp.norms] at hj
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hj
        refine ⟨fun p hp => ?_, fun υ Y t hde => absurd hde (by simp)⟩
        obtain ⟨j, hj'⟩ := Set.mem_iUnion.mp hp
        exact hLmem q (hlsPars q hq) p (Finset.mem_coe.mp hj')
    rcases List.mem_cons.mp hj with rfl | hj
    · refine ⟨fun p hp => ?_, fun υ Y t hde => absurd hde (by simp)⟩
      obtain ⟨j, hj'⟩ := Set.mem_iUnion.mp hp
      obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.mp (hrvars hj')
      exact hLmem q (hlsPars q hq) p (Finset.mem_coe.mp hpq)
    · obtain rfl : jt = XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp') := by
        simpa using hj
      exact ⟨by simp [XItem.valVars], fun υ Y t hde => absurd hde (by simp)⟩
  have hmem : ∀ jt ∈ Γ₁ ++ d.block₁ (ι := ι) Ys rcp rcp' r ++ Γ₂,
      jt ∈ Γ ∨ jt ∈ d.block₁ (ι := ι) Ys rcp rcp' r := by
    intro jt hjt
    rcases List.mem_append.mp hjt with hj | hj
    · rcases List.mem_append.mp hj with hj | hj
      · exact Or.inl (List.mem_append_left _ hj)
      · exact Or.inr hj
    · exact Or.inl (List.mem_append_right _ hj)
  refine xKindsOk_substFo (V := V) hsupp (fun p hp q hq => hset q (hμvars p hp q hq)) hμimg ?_
    (fun p hp => hset p (hxs p hp)) ?_ ?_ h
  · refine xValVars_subset_of_items fun jt hjt => ?_
    rcases hmem jt hjt with hj | hj
    · exact fun p hp => Or.inl (Set.mem_biUnion hj hp)
    · exact (hblock jt hj).1
  · intro p hp
    rcases hp with hp | hp
    · exact Or.inl hp
    · obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.mp hp
      exact Or.inr (hqfresh q hq p (Finset.mem_coe.mp hpq))
  · intro υ Y t hit
    rcases hmem _ hit with hj | hj
    · exact Or.inl ⟨t, hj, fun h => h⟩
    · exact Or.inr ((hblock _ hj).2 υ Y t rfl)

/-- **Context-2 keeps them disjoint**, the same way: it inserts the same constraints and
normalisation conditions and derives no rule, so the rewrite rule's right-hand side never enters the
values. -/
theorem xKindsOk_context₂ {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {ctx' : Term S (Hole S α) τ₀} {rcp : Subst S (Hole S α) α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {μ : Subst S α α} {xs : List (Sigma α)}
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs)
    (hμvars : ∀ p ∈ xs, ∀ p' ∈ (μ p.1 p.2).varFinset,
      ∃ q ∈ d.ls, p' ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
      xVars (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs} ∪ ⋃ q' ∈ d.pars, ↑(q'.2).varFinset)
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (h : XKindsOk (Γ₁ ++ Γ₂)) :
    XKindsOk (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) := by
  set Γ := Γ₁ ++ Γ₂ with hΓ
  set V : Set (Sigma α) := xValVars Γ ∪ ⋃ q ∈ d.pars, ↑(q.2).varFinset with hV
  have hlsPars : ∀ q ∈ d.ls, q ∈ d.pars :=
    fun q hq => List.mem_append_left _ (List.mem_append_left _ hq)
  have hysPars : ∀ q ∈ d.ys, q ∈ d.pars :=
    fun q hq => List.mem_append_left _ (List.mem_append_right _ hq)
  have hLmem : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∈ V := fun q hq p hp =>
    Or.inr (Set.mem_biUnion hq (Finset.mem_coe.mpr hp))
  have htv : ∀ q ∈ d.ls, Val.vars (tv q.1 q.2) ⊆ xValVars Γ := by
    intro q hq
    exact valVars_subset_xValVars (hrules q hq)
  have hset : ∀ p : Sigma α,
      (∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset) → p ∈ V := by
    rintro p ⟨q, hq, hp⟩
    rcases Set.mem_union _ _ _ |>.mp hp with hp | hp
    · exact Or.inl (htv q hq hp)
    · exact hLmem q (hlsPars q hq) p (Finset.mem_coe.mp hp)
  have hYout : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ V := by
    intro q hq hc
    rcases hc with hc | hc
    · exact hYnew q hq (Or.inl (Or.inl (mem_xVars_of_mem_xValVars hc)))
    · exact hYnew q hq (Or.inr hc)
  have hblock : ∀ jt ∈ d.block₂ (ι := ι) Ys rcp ctx', XItem.valVars jt ⊆ V ∧
      ∀ (υ : S.Srt) (Y : α υ) (t : Val S α ι υ), jt = XItem.ded Y t → (⟨υ, Y⟩ : Sigma α) ∉ V := by
    intro jt hjt
    rw [Decomp.block₂] at hjt
    rcases List.mem_append.mp hjt with hj | hj
    · rcases List.mem_append.mp hj with hj | hj
      · rw [Decomp.constraints] at hj
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hj
        refine ⟨fun p hp => ?_, fun υ Y t hde => ?_⟩
        · obtain ⟨j, hj'⟩ := Set.mem_iUnion.mp hp
          exact hLmem q (hysPars q hq) p (Finset.mem_coe.mp hj')
        · rw [XItem.ded.injEq] at hde
          obtain ⟨rfl, hY, -⟩ := hde
          obtain rfl : Y = Ys q := (eq_of_heq hY).symm
          exact hYout q (List.mem_append_left _ hq)
      · rw [Decomp.norms] at hj
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hj
        refine ⟨fun p hp => ?_, fun υ Y t hde => absurd hde (by simp)⟩
        obtain ⟨j, hj'⟩ := Set.mem_iUnion.mp hp
        exact hLmem q (hlsPars q hq) p (Finset.mem_coe.mp hj')
    · obtain rfl : jt = XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (ctx'.subst rcp) := by
        simpa using hj
      exact ⟨by simp [XItem.valVars], fun υ Y t hde => absurd hde (by simp)⟩
  have hmem : ∀ jt ∈ Γ₁ ++ d.block₂ (ι := ι) Ys rcp ctx' ++ Γ₂,
      jt ∈ Γ ∨ jt ∈ d.block₂ (ι := ι) Ys rcp ctx' := by
    intro jt hjt
    rcases List.mem_append.mp hjt with hj | hj
    · rcases List.mem_append.mp hj with hj | hj
      · exact Or.inl (List.mem_append_left _ hj)
      · exact Or.inr hj
    · exact Or.inl (List.mem_append_right _ hj)
  refine xKindsOk_substFo (V := V) hsupp (fun p hp q hq => hset q (hμvars p hp q hq)) hμimg ?_
    (fun p hp => hset p (hxs p hp)) ?_ ?_ h
  · refine xValVars_subset_of_items fun jt hjt => ?_
    rcases hmem jt hjt with hj | hj
    · exact fun p hp => Or.inl (Set.mem_biUnion hj hp)
    · exact (hblock jt hj).1
  · intro p hp
    rcases hp with hp | hp
    · exact Or.inl hp
    · obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.mp hp
      exact Or.inr (hqfresh q hq p (Finset.mem_coe.mp hpq))
  · intro υ Y t hit
    rcases hmem _ hit with hj | hj
    · exact Or.inl ⟨t, hj, fun h => h⟩
    · exact Or.inr ((hblock _ hj).2 υ Y t rfl)


/-! ## Along a derivation -/

/-- **A pre-resolution rule keeps §4.1's separation of the kinds**, so the condition the three
completeness lemmas carry is an invariant of the phase and not a hypothesis of each step. -/
theorem sep_of_step {Γ Γ' : XSystem S α ι} (hstep : XStep Γ (some Γ'))
    (h : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ) : ∀ p ∈ xValVars Γ', p ∉ xIntro Γ' := by
  cases hstep with
  | coalesce hne => exact sep_coalesce h
  | imitate hf hpub Xs ts hXs hXsnd => exact sep_imitate hXs h
  | project hf ts hrule hleg hX hcovt hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars =>
    exact sep_project hrule hsupp hxs (fun p hp q hq => (hμimg p hp q hq).1) hμvars h

/-- **A pre-resolution rule keeps the two kinds disjoint.** -/
theorem xKindsOk_of_step {Γ Γ' : XSystem S α ι} (hstep : XStep Γ (some Γ')) (h : XKindsOk Γ) :
    XKindsOk Γ' := by
  cases hstep with
  | coalesce hne => exact xKindsOk_coalesce h
  | imitate hf hpub Xs ts hXs hXsnd => exact xKindsOk_imitate hXs h
  | project hf ts hrule hleg hX hcovt hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars =>
    exact xKindsOk_project hrule hsupp hxs (fun p hp q hq => (hμimg p hp q hq).1) hμvars h

/-- **And so does a main rule.** -/
theorem xKindsOk_of_mainStep {R : Rules S α} {Γ Γ' : XSystem S α ι} (hstep : XMainStep R Γ Γ')
    (h : XKindsOk Γ) : XKindsOk Γ' := by
  cases hstep with
  | narrowing hR hl hrvars hunif hnar hμ hsupp hxs hnorm hxsnd hxsfresh hμimg hvfo hlfresh
      ht₀vars hμvars =>
    exact xKindsOk_narrowing hrvars hnar hsupp hxs (fun p hp q hq => (hμimg p hp q hq).1) hμvars
      hlfresh (fun p hp => xPhiVars_subset_xValVars _ (ht₀vars p hp)) h
  | constrain hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars =>
    exact xKindsOk_constrain hsupp hxs (fun p hp q hq => (hμimg p hp q hq).1) hμvars h
  | @context₁ Γ₁ Γ₂ τ₀ l r hR d hproper hr rcp rcp' zc tv Ys hrules hfresh hsame hzpub hzc hzfix
      μ xs hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars =>
    have hrvars : ↑r.varFinset ⊆ d.lsVars := by
      rcases hr with ⟨q, hq, hsub, -⟩ | ⟨hcl, -⟩
      · exact fun p hp => Set.mem_biUnion hq (Finset.mem_coe.mpr
          (Term.varFinset_subset_of_mem_subterms hsub (Finset.mem_coe.mp hp)))
      · intro p hp
        rw [Finset.mem_coe, hcl] at hp
        exact absurd hp (by simp)
    exact xKindsOk_context₁ d hrvars hrules hsupp hxs
      (fun p hp q hq => (hμimg p hp q hq).1) hμvars hYnew hqfresh h
  | @context₂ Γ₁ Γ₂ τ₀ l r hR d hproper ctx' hpub' hinst' hvars' rcp tv Ys hrules hfresh μ xs
      hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars =>
    exact xKindsOk_context₂ d hrules hsupp hxs (fun p hp q hq => (hμimg p hp q hq).1) hμvars
      hYnew hqfresh h
  | relate X₀ hrule hX₀ => exact xKindsOk_relate hrule hX₀ h
  | discard hded hN hprec => exact xKindsOk_discard h

/-- **One rule of the procedure, and then a whole derivation.** -/
theorem xKindsOk_of_trans {R : Rules S α} {Γ Γ' : XSystem S α ι} (hstep : XTrans R Γ Γ')
    (h : XKindsOk Γ) : XKindsOk Γ' := by
  cases hstep with
  | pre hstep => exact xKindsOk_of_step hstep h
  | main hstep => exact xKindsOk_of_mainStep hstep h

theorem xKindsOk_of_transStar {R : Rules S α} {Γ Γ' : XSystem S α ι}
    (hder : XTransStar R Γ Γ') (h : XKindsOk Γ) : XKindsOk Γ' := by
  induction hder with
  | refl => exact h
  | tail _ hstep ih => exact xKindsOk_of_trans hstep ih

/-- **So every system a derivation reaches has them disjoint.** -/
theorem xKindsOk_of_derivation {R : Rules S α} {Γ₀ : CSystem S α ι} {Γ : XSystem S α ι}
    (hder : XTransStar R (ofCSystem Γ₀) Γ) : XKindsOk Γ :=
  xKindsOk_of_transStar hder xKindsOk_ofCSystem

/-! ## Proposition 4.5(1) and the procedure's answer, unconditionally

With the invariant, §4.1.1's construction applies to a system a derivation reaches: the constants it
needs exist, so the correctness statement assumes nothing of that system beyond its being resolved.
-/

/-- **The data of §4.1.1's construction exists for a system a derivation reaches.** -/
theorem exists_freshConsts_of_derivation [Nonempty ι] [Finite ι] [Nonempty S.Srt] {E R : Rules S α}
    {Γ₀ : CSystem S α ι} {Γ : XSystem S α ι} (hinf : FreeConstsInfinite E) (hwf₀ : SysWF Γ₀)
    (hder : XTransStar R (ofCSystem Γ₀) Γ) (hpre : XPreResolved Γ) :
    Nonempty (FreshConsts E Γ) :=
  exists_freshConsts hinf (xSysWF_of_derivation hwf₀ hder) hpre (xKindsOk_of_derivation hder)

/-- **The procedure's answer is correct**, with nothing assumed of the system it reached but that it
is resolved: a derivation from an intruder constraint system that reaches a resolved system says the
initial system had a solution. This is `sol_of_resolved_derivation` with §4.1.1's constants built
rather than given. -/
theorem sol_of_resolved_derivation' [Nonempty ι] [Finite ι] [Nonempty S.Srt]
    [∀ τ : S.Srt, Infinite (α τ)] {E R : Rules S α} {Γ₀ : CSystem S α ι} {Γ : XSystem S α ι}
    (hinf : FreeConstsInfinite E) (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs)
    (hRfree : ∀ p ∈ R, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem E f) (hwf₀ : SysWF Γ₀)
    (hder : XTransStar R (ofCSystem Γ₀) Γ) (hres : XResolved E R Γ) : ∃ θ, Sol E Γ₀ θ := by
  obtain ⟨hc⟩ := exists_freshConsts_of_derivation hinf hwf₀ hder hres.pre
  exact sol_of_resolved_derivation hRE hRfree hwf₀ hder hres hc

end KindsInv

end Procedure
