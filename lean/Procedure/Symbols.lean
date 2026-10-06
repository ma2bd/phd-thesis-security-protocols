import Procedure.Correct
import Procedure.Resolved
import Procedure.Vnps

/-!
# The symbols the values of a derivation may use (§4.6)

`prop:resume`'s third condition asks that the assignment it exhibits use only symbols the initial
system and the rewrite rules have, together with public free constants. This file is the invariant
behind it: **no rule of the procedure invents a symbol in a value.** Everything a step writes into
the *values* of a system is built from

* the values the system has already,
* the rewrite rule it fires at — `Narrowing`'s right-hand side, which it writes at the redex, and a
  `Context` rule's right-hand side and the terms at the holes of its decomposition,
* and the unifier it applies, whose images are built from the problem's own terms
  (`Mgu.eqnOccursOp_of_occurs`) — one more thing the rules' recording most-generality buys
  (finding 124).

The reading is the values' alone, as `XItem.valVars` is for the variables, and that is not a
weakening of convenience: a *recipe* may genuinely carry a symbol the system does not have, the
attacker being free to apply any public symbol, and `Discard` writes such a recipe into the system
(`N ⋈ M` for an `N` deducing the same value). §4.6 reads the bound at `λ`, which is the values, so
the values are what has to be bounded.

The fresh *variables* a rule invents are not symbols, so they do not enter; nor do §4.1's fixed
constants, which `Context-1` puts in a recipe and never in a value.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## A symbol of a value -/

/-- **A symbol occurring in one of an item's values**, the recipes left unread — the symbol
counterpart of `XItem.valVars`. -/
def XItem.ValOccursOp (f : S.Op) : XItem S α ι → Prop
  | .pub _ => False
  | .ded _ t => ∃ i, Occurs f (t i)
  | .eq u v => (∃ i, Occurs f (u i)) ∨ ∃ i, Occurs f (v i)
  | .neq u v => (∃ i, Occurs f (u i)) ∨ ∃ i, Occurs f (v i)
  | .know _ t => ∃ i, Occurs f (t i)
  | .eqn _ _ _ => False
  | .norm t => ∃ i, Occurs f (t i)
  | .solFo _ t => ∃ i, Occurs f (t i)
  | .solSo _ _ => False

/-- And in one of a system's. -/
def xValOccursOp (f : S.Op) (Γ : XSystem S α ι) : Prop := ∃ it ∈ Γ, XItem.ValOccursOp f it

section Readings

variable {f : S.Op} {μ : Subst S α α}

theorem xValOccursOp.mono {Γ Δ : XSystem S α ι} (h : xValOccursOp f Γ)
    (hsub : ∀ it ∈ Γ, it ∈ Δ) : xValOccursOp f Δ := by
  obtain ⟨it, hit, hf⟩ := h
  exact ⟨it, hsub it hit, hf⟩

theorem xValOccursOp_append {Γ Δ : XSystem S α ι} :
    xValOccursOp f (Γ ++ Δ) ↔ xValOccursOp f Γ ∨ xValOccursOp f Δ := by
  constructor
  · rintro ⟨it, hit, hf⟩
    exact (List.mem_append.mp hit).imp (fun h => ⟨it, h, hf⟩) fun h => ⟨it, h, hf⟩
  · rintro (⟨it, hit, hf⟩ | ⟨it, hit, hf⟩)
    · exact ⟨it, List.mem_append_left _ hit, hf⟩
    · exact ⟨it, List.mem_append_right _ hit, hf⟩

theorem xValOccursOp_cons {it : XItem S α ι} {Γ : XSystem S α ι} :
    xValOccursOp f (it :: Γ) ↔ XItem.ValOccursOp f it ∨ xValOccursOp f Γ := by
  constructor
  · rintro ⟨jt, hjt, hf⟩
    rcases List.mem_cons.mp hjt with rfl | h
    · exact Or.inl hf
    · exact Or.inr ⟨jt, h, hf⟩
  · rintro (hf | ⟨jt, hjt, hf⟩)
    · exact ⟨it, List.mem_cons_self .., hf⟩
    · exact ⟨jt, List.mem_cons_of_mem _ hjt, hf⟩

/-- A symbol of a value's instance is the value's or the substitution's. -/
theorem occurs_isubst_diag {τ : S.Srt} {t : Val S α ι τ} {i : ι}
    (h : Occurs f (Val.isubst (diag μ) t i)) :
    (∃ j, Occurs f (t j)) ∨ ∃ (υ : S.Srt) (y : α υ), Occurs f (μ υ y) :=
  (occurs_subst h).imp (fun h' => ⟨i, h'⟩) id

/-- A symbol of a substituted item's values is the item's or the substitution's. -/
theorem valOccursOp_substFo {it : XItem S α ι} (h : XItem.ValOccursOp f (XItem.substFo μ it)) :
    XItem.ValOccursOp f it ∨ ∃ (υ : S.Srt) (y : α υ), Occurs f (μ υ y) := by
  cases it with
  | pub w => exact absurd h (by simp [XItem.substFo, XItem.ValOccursOp])
  | ded X t =>
    obtain ⟨i, hi⟩ := h
    exact (occurs_isubst_diag hi).imp id id
  | eq u v =>
    rcases h with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact (occurs_isubst_diag hi).imp Or.inl id
    · exact (occurs_isubst_diag hi).imp Or.inr id
  | neq u v =>
    rcases h with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact (occurs_isubst_diag hi).imp Or.inl id
    · exact (occurs_isubst_diag hi).imp Or.inr id
  | know M t =>
    obtain ⟨i, hi⟩ := h
    exact (occurs_isubst_diag hi).imp id id
  | eqn Zs M N => exact absurd h (by simp [XItem.substFo, XItem.ValOccursOp])
  | norm t =>
    obtain ⟨i, hi⟩ := h
    exact (occurs_isubst_diag hi).imp id id
  | solFo x t =>
    obtain ⟨i, hi⟩ := h
    exact (occurs_isubst_diag hi).imp id id
  | solSo X M => exact absurd h (by simp [XItem.substFo, XItem.ValOccursOp])

/-- And so for a whole system. -/
theorem xValOccursOp_substFo {Γ : XSystem S α ι} (h : xValOccursOp f (xSubstFo μ Γ)) :
    xValOccursOp f Γ ∨ ∃ (υ : S.Srt) (y : α υ), Occurs f (μ υ y) := by
  obtain ⟨it, hit, hf⟩ := h
  obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
  exact (valOccursOp_substFo hf).imp (fun h' => ⟨jt, hjt, h'⟩) id

/-- **Substituting the recipes changes no value**, so it changes no value's symbols either. -/
theorem valOccursOp_substSo {ρ : Subst S α α} {it : XItem S α ι} :
    XItem.ValOccursOp f (XItem.substSo ρ it) ↔ XItem.ValOccursOp f it := by
  cases it <;> rfl

theorem xValOccursOp_substSo {ρ : Subst S α α} {Γ : XSystem S α ι}
    (h : xValOccursOp f (xSubstSo ρ Γ)) : xValOccursOp f Γ := by
  obtain ⟨it, hit, hf⟩ := h
  obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
  exact ⟨jt, hjt, valOccursOp_substSo.mp hf⟩

/-- The records a step writes carry the unifier's symbols and nothing else. -/
theorem xValOccursOp_xRecordsFo {xs : List (Sigma α)}
    (h : xValOccursOp f (xRecordsFo (ι := ι) xs μ)) :
    ∃ (υ : S.Srt) (y : α υ), Occurs f (μ υ y) := by
  obtain ⟨it, hit, hf⟩ := h
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hit
  obtain ⟨i, hi⟩ := hf
  exact ⟨p.1, p.2, hi⟩

end Readings

/-! ## The pre-resolution rules -/

section PreRules

variable [Kinds S] [DecidableEq (Sigma α)] [Nonempty ι] {f : S.Op} {Γ Δ : XSystem S α ι}

/-- **A pre-resolution step writes no new symbol into the values.** `Coalesce` and `Imitate` only
move values the system has — `Imitate` splitting one into its arguments — and `Project` writes the
unifier's images, whose symbols are those of the two values it unifies
(`Mgu.eqnOccursOp_of_occurs`). -/
theorem xValOccursOp_of_xStep (hstep : XStep Γ (some Δ)) (hf : xValOccursOp f Δ) :
    xValOccursOp f Γ := by
  cases hstep with
  | @coalesce Γ₁ Γ₂ Γ₃ τ X₁ X₂ t hne =>
    have h := xValOccursOp_substSo hf
    rw [xValOccursOp_append, xValOccursOp_cons, xValOccursOp_append, xValOccursOp_cons] at h
    rcases h with h | h | h | h | h
    · exact h.mono fun it hit => List.mem_append_left _ hit
    · exact ⟨XItem.ded X₁ t, List.mem_append_right _ (List.mem_cons_self ..), h⟩
    · exact h.mono fun it hit =>
        List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hit))
    · exact absurd h (by simp [XItem.ValOccursOp])
    · exact h.mono fun it hit => List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_cons_of_mem _ hit)))
  | @imitate Γ₁ Γ₂ τ X g hg hpub Xs ts hXs hXsnd =>
    have h := xValOccursOp_substSo hf
    rw [xValOccursOp_append, xValOccursOp_append, xValOccursOp_cons] at h
    rcases h with (h | h) | h | h
    · exact h.mono fun it hit => List.mem_append_left _ hit
    · -- the arguments the step splits the value into are its own
      obtain ⟨it, hit, hf'⟩ := h
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hit
      obtain ⟨j, hj⟩ := hf'
      exact ⟨_, List.mem_append_right _ (List.mem_cons_self ..), ⟨j, Occurs.arg _ i hj⟩⟩
    · exact absurd h (by simp [XItem.ValOccursOp])
    · exact h.mono fun it hit => List.mem_append_right _ (List.mem_cons_of_mem _ hit)
  | @project Γ₁ Γ₂ τ X t M g hg ts μ xs hrule hleg hX hcovt hunif hμ hsupp hxs hxsnd hxsfresh
      hμimg hμvars hmgu =>
    -- the unifier's symbols are those of the two values it unifies: a rule's and the
    -- constraint's own
    have hμops : ∀ (υ : S.Srt) (y : α υ), Occurs f (μ υ y) →
        xValOccursOp f (Γ₁ ++ XItem.ded X (fun j => Term.app g hg fun i => ts i j) :: Γ₂) := by
      intro υ y hy
      obtain ⟨e, he, hfe⟩ :=
        (hmgu (Classical.arbitrary ι)).eqnOccursOp_of_occurs (p := ⟨υ, y⟩) hy
      rw [List.mem_singleton] at he
      subst he
      rcases hfe with hfe | hfe
      · exact ⟨XItem.know M t, hrule, ⟨_, hfe⟩⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_cons_self ..),
          ⟨Classical.arbitrary ι, hfe⟩⟩
    rw [xValOccursOp_append] at hf
    rcases hf with h | h
    · rcases xValOccursOp_substFo h with h' | ⟨υ, y, hy⟩
      · have h'' := xValOccursOp_substSo h'
        rw [xValOccursOp_append, xValOccursOp_cons] at h''
        rcases h'' with h₃ | h₃ | h₃
        · exact h₃.mono fun it hit => List.mem_append_left _ hit
        · exact absurd h₃ (by simp [XItem.ValOccursOp])
        · exact h₃.mono fun it hit =>
            List.mem_append_right _ (List.mem_cons_of_mem _ hit)
      · exact hμops υ y hy
    · obtain ⟨υ, y, hy⟩ := xValOccursOp_xRecordsFo h
      exact hμops υ y hy

end PreRules

/-! ## What the main rules write

A main rule may write the rewrite rule's own terms into the values: `Narrowing` puts its right-hand
side at the redex, and the two `Context` rules put the terms at the holes of the decomposition — the
`yᵢ` as constraints, the `lᵢ` as normality conditions — and, at `Context-1`, the right-hand side as
the value of the rule it adds. All of those are subterms of the rewrite rule
(`Decomp.mem_subterms_of_mem_pars`), which is what the second clause below reads.
-/

section MainRules

variable {f : S.Op} {R : Rules S α} {Γ Δ : XSystem S α ι}

/-- **The symbols a derivation's values may use**: those of the system it starts from, and those of
the rewrite rules. -/
def XOpsFrom (R : Rules S α) (Γ : XSystem S α ι) (f : S.Op) : Prop :=
  xValOccursOp f Γ ∨ ∃ rule ∈ R, Occurs f rule.lhs ∨ Occurs f rule.rhs

theorem XOpsFrom.mono {Γ Δ : XSystem S α ι} (h : XOpsFrom R Γ f)
    (hsub : ∀ it ∈ Γ, it ∈ Δ) : XOpsFrom R Δ f :=
  h.imp (fun h' => h'.mono hsub) id

theorem exists_of_forall₂_right {A B : Type*} {r : A → B → Prop} :
    ∀ {l : List A} {m : List B}, List.Forall₂ r l m → ∀ b ∈ m, ∃ a ∈ l, r a b
  | _, _, .nil => fun b hb => absurd hb (by simp)
  | _, _, .cons hab h => fun b hb => by
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨a, ha, hr⟩ := exists_of_forall₂_right h b hb'
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

/-- **A narrowed item's values carry the item's symbols and the replacement's.** -/
theorem valOccursOp_of_narrows {e : ElemRepl S α} {it jt : XItem S α ι}
    (h : XItem.Narrows e it jt) (hf : XItem.ValOccursOp f jt) :
    XItem.ValOccursOp f it ∨ Occurs f e.target := by
  cases h with
  | pub w => exact absurd hf (by simp [XItem.ValOccursOp])
  | ded X hall =>
    obtain ⟨i, hi⟩ := hf
    exact (occurs_of_replaces (hall i) hi).imp (fun h' => ⟨i, h'⟩) id
  | eq hu hv =>
    rcases hf with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact (occurs_of_replaces (hu i) hi).imp (fun h' => Or.inl ⟨i, h'⟩) id
    · exact (occurs_of_replaces (hv i) hi).imp (fun h' => Or.inr ⟨i, h'⟩) id
  | neq hu hv =>
    rcases hf with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact (occurs_of_replaces (hu i) hi).imp (fun h' => Or.inl ⟨i, h'⟩) id
    · exact (occurs_of_replaces (hv i) hi).imp (fun h' => Or.inr ⟨i, h'⟩) id
  | know M hall =>
    obtain ⟨i, hi⟩ := hf
    exact (occurs_of_replaces (hall i) hi).imp (fun h' => ⟨i, h'⟩) id
  | eqn Zs M N => exact absurd hf (by simp [XItem.ValOccursOp])
  | norm t => exact Or.inl hf
  | solFo x t => exact Or.inl hf
  | solSo X M => exact absurd hf (by simp [XItem.ValOccursOp])

/-- **A symbol of one of the system's terms is a symbol of one of its values.** -/
theorem valOccursOp_of_mem_xSt {Γ : XSystem S α ι} {i : ι} {w : STerm S α}
    (hw : w ∈ xSt Γ i) (hf : Occurs f w.2) : xValOccursOp f Γ := by
  obtain ⟨q, hq, hw'⟩ := Set.mem_iUnion₂.mp hw
  obtain ⟨it, hit, hq'⟩ := List.mem_flatMap.mp hq
  have hocc : Occurs f (q.2 i) := Term.occurs_of_mem_subterms hw' hf
  refine ⟨it, hit, ?_⟩
  cases it with
  | pub w' => exact absurd hq' (by simp [XItem.measVals])
  | ded X t =>
    obtain rfl := List.mem_singleton.mp hq'
    exact ⟨i, hocc⟩
  | know M t =>
    obtain rfl := List.mem_singleton.mp hq'
    exact ⟨i, hocc⟩
  | eq u v =>
    rcases List.mem_cons.mp hq' with rfl | hq''
    · exact Or.inl ⟨i, hocc⟩
    · obtain rfl := List.mem_singleton.mp hq''
      exact Or.inr ⟨i, hocc⟩
  | neq u v =>
    rcases List.mem_cons.mp hq' with rfl | hq''
    · exact Or.inl ⟨i, hocc⟩
    · obtain rfl := List.mem_singleton.mp hq''
      exact Or.inr ⟨i, hocc⟩
  | eqn Zs M N => exact absurd hq' (by simp [XItem.measVals])
  | norm t => exact absurd hq' (by simp [XItem.measVals])
  | solFo x t => exact absurd hq' (by simp [XItem.measVals])
  | solSo X M => exact absurd hq' (by simp [XItem.measVals])

variable [Kinds S] [DecidableEq (Sigma α)] [Nonempty ι]

/-- **A main rule writes no symbol into the values that the system and the rewrite rules do not
have already.** `Narrowing` writes the rule's right-hand side at the redex, `Relate` and `Discard`
move what the system has, `Constrain` writes the value it unifies, and the two `Context` rules write
the terms at the holes of the decomposition and — at `Context-1` — the rule's right-hand side; the
unifiers add nothing of their own (`Mgu.eqnOccursOp_of_occurs`). -/
theorem xOpsFrom_of_xMainStep (hstep : XMainStep R Γ Δ) (hf : xValOccursOp f Δ) :
    XOpsFrom R Γ f := by
  cases hstep with
  | @narrowing Γ₀ Γ₁ e l μ xs hR hl hrvars hunif hnar hμ hsupp hxs hnorm hxsnd hxsfresh hμimg
      hvfo hlfresh ht₀vars hμvars hmgu ht₀st =>
    -- the redex is one of the system's terms, so its symbols are the system's own
    obtain ⟨j₀, hj₀⟩ := ht₀st
    have hredex : Occurs f (Term.app e.head rfl e.args) → xValOccursOp f Γ := fun h =>
      valOccursOp_of_mem_xSt hj₀ h
    have hμops : ∀ (υ : S.Srt) (y : α υ), Occurs f (μ υ y) → XOpsFrom R Γ f := by
      intro υ y hy
      obtain ⟨e₀, he₀, hfe⟩ := hmgu.eqnOccursOp_of_occurs (p := ⟨υ, y⟩) hy
      rw [List.mem_singleton] at he₀
      subst he₀
      rcases hfe with hfe | hfe
      · exact Or.inl (hredex hfe)
      · exact Or.inr ⟨⟨_, l, e.target⟩, hR, Or.inl hfe⟩
    rw [xValOccursOp_append] at hf
    rcases hf with h | h
    · rcases xValOccursOp_substFo h with h' | ⟨υ, y, hy⟩
      · rw [xValOccursOp_append] at h'
        rcases h' with h'' | h''
        · -- the narrowed system: the replacement puts the rule's right-hand side in
          obtain ⟨jt, hjt, hfj⟩ := h''
          obtain ⟨it, hit, hnar'⟩ := exists_of_forall₂_right hnar jt hjt
          rcases valOccursOp_of_narrows hnar' hfj with h₃ | h₃
          · exact Or.inl ⟨it, hit, h₃⟩
          · exact Or.inr ⟨⟨_, l, e.target⟩, hR, Or.inr h₃⟩
        · -- the normality conditions it records are the redex's arguments
          obtain ⟨jt, hjt, hfj⟩ := h''
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hjt
          obtain ⟨k, hk⟩ := hfj
          exact Or.inl (hredex (Occurs.arg _ i hk))
      · exact hμops υ y hy
    · obtain ⟨υ, y, hy⟩ := xValOccursOp_xRecordsFo h
      exact hμops υ y hy
  | @constrain Γ₁ Γ₂ τ u v μ xs hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars hmgu =>
    have hμops : ∀ (υ : S.Srt) (y : α υ), Occurs f (μ υ y) →
        xValOccursOp f (Γ₁ ++ XItem.eq u v :: Γ₂) := by
      intro υ y hy
      obtain ⟨e₀, he₀, hfe⟩ :=
        (hmgu (Classical.arbitrary ι)).eqnOccursOp_of_occurs (p := ⟨υ, y⟩) hy
      rw [List.mem_singleton] at he₀
      subst he₀
      exact ⟨XItem.eq u v, List.mem_append_right _ (List.mem_cons_self ..),
        hfe.imp (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩⟩
    rw [xValOccursOp_append] at hf
    rcases hf with h | h
    · rcases xValOccursOp_substFo h with h' | ⟨υ, y, hy⟩
      · rw [xValOccursOp_append, xValOccursOp_append] at h'
        rcases h' with (h'' | h'') | h''
        · exact Or.inl (h''.mono fun it hit => List.mem_append_left _ hit)
        · exact Or.inl (h''.mono fun it hit =>
            List.mem_append_right _ (List.mem_cons_of_mem _ hit))
        · obtain ⟨jt, hjt, hfj⟩ := h''
          rw [List.mem_singleton] at hjt
          subst hjt
          exact Or.inl ⟨XItem.eq u v, List.mem_append_right _ (List.mem_cons_self ..),
            Or.inl hfj⟩
      · exact Or.inl (hμops υ y hy)
    · obtain ⟨υ, y, hy⟩ := xValOccursOp_xRecordsFo h
      exact Or.inl (hμops υ y hy)
  | @relate Γ₀ τ X₀ M₀ t₀ hrule hX₀ =>
    rw [xValOccursOp_append] at hf
    rcases hf with h | h
    · exact Or.inl h
    · -- the three items it adds: the one value among them is the rule's own
      obtain ⟨jt, hjt, hfj⟩ := h
      rcases List.mem_cons.mp hjt with rfl | hjt'
      · exact Or.inl ⟨XItem.know M₀ t₀, hrule, hfj⟩
      · rcases List.mem_cons.mp hjt' with rfl | hjt''
        · exact absurd hfj (by simp [XItem.ValOccursOp])
        · rw [List.mem_singleton] at hjt''
          subst hjt''
          exact Or.inl ⟨XItem.know M₀ t₀, hrule, hfj⟩
  | @discard Γ₁ Γ₂ τ M N t hded hN hprec =>
    rw [xValOccursOp_append, xValOccursOp_cons] at hf
    rcases hf with h | h | h
    · exact Or.inl (h.mono fun it hit => List.mem_append_left _ hit)
    · exact absurd h (by simp [XItem.ValOccursOp])
    · exact Or.inl (h.mono fun it hit => List.mem_append_right _ (List.mem_cons_of_mem _ hit))
  | @context₂ Γ₁ Γ₂ τ₀ l r hR d hproper ctx' hpub' hinst' hvars' rcp tv Ys hrules hfresh μ xs
      hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars hmgu
      hμfix =>
    have hhole : ∀ q ∈ d.pars, Occurs f q.2 → XOpsFrom R (Γ₁ ++ Γ₂) f := fun q hq hq' =>
      Or.inr ⟨⟨τ₀, l, r⟩, hR, Or.inl (Term.occurs_of_mem_subterms
        (d.mem_subterms_of_mem_pars hq) hq')⟩
    have hμops : ∀ (υ : S.Srt) (y : α υ), Occurs f (μ υ y) → XOpsFrom R (Γ₁ ++ Γ₂) f := by
      intro υ y hy
      obtain ⟨e₀, he₀, hfe⟩ :=
        (hmgu (Classical.arbitrary ι)).eqnOccursOp_of_occurs (p := ⟨υ, y⟩) hy
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he₀
      rcases hfe with hfe | hfe
      · exact Or.inl ⟨XItem.know (rcp q.1 q.2) (tv q.1 q.2), hrules q hq, ⟨_, hfe⟩⟩
      · exact hhole q (List.mem_append_left _ (List.mem_append_left _ hq)) hfe
    rw [xValOccursOp_append] at hf
    rcases hf with h | h
    · rcases xValOccursOp_substFo h with h' | ⟨υ, y, hy⟩
      · rw [xValOccursOp_append, xValOccursOp_append] at h'
        rcases h' with (h'' | h'') | h''
        · exact Or.inl (h''.mono fun it hit => List.mem_append_left _ hit)
        · rw [Decomp.block₂, xValOccursOp_append, xValOccursOp_append] at h''
          rcases h'' with (h₃ | h₃) | h₃
          · obtain ⟨jt, hjt, hfj⟩ := h₃
            rw [Decomp.constraints] at hjt
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hjt
            obtain ⟨i, hi⟩ := hfj
            exact hhole q (List.mem_append_left _ (List.mem_append_right _ hq)) hi
          · obtain ⟨jt, hjt, hfj⟩ := h₃
            rw [Decomp.norms] at hjt
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hjt
            obtain ⟨i, hi⟩ := hfj
            exact hhole q (List.mem_append_left _ (List.mem_append_left _ hq)) hi
          · obtain ⟨jt, hjt, hfj⟩ := h₃
            rw [List.mem_singleton] at hjt
            subst hjt
            exact absurd hfj (by simp [XItem.ValOccursOp])
        · exact Or.inl (h''.mono fun it hit => List.mem_append_right _ hit)
      · exact hμops υ y hy
    · obtain ⟨υ, y, hy⟩ := xValOccursOp_xRecordsFo h
      exact hμops υ y hy
  | @context₁ Γ₁ Γ₂ τ₀ l r hR d hproper hr rcp rcp' zc tv Ys hrules hfresh hsame hzpub hzc
      hzfix μ xs hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh
      hμvars hmgu hμfix =>
    have hhole : ∀ q ∈ d.pars, Occurs f q.2 → XOpsFrom R (Γ₁ ++ Γ₂) f := fun q hq hq' =>
      Or.inr ⟨⟨τ₀, l, r⟩, hR, Or.inl (Term.occurs_of_mem_subterms
        (d.mem_subterms_of_mem_pars hq) hq')⟩
    have hμops : ∀ (υ : S.Srt) (y : α υ), Occurs f (μ υ y) → XOpsFrom R (Γ₁ ++ Γ₂) f := by
      intro υ y hy
      obtain ⟨e₀, he₀, hfe⟩ :=
        (hmgu (Classical.arbitrary ι)).eqnOccursOp_of_occurs (p := ⟨υ, y⟩) hy
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he₀
      rcases hfe with hfe | hfe
      · exact Or.inl ⟨XItem.know (rcp q.1 q.2) (tv q.1 q.2), hrules q hq, ⟨_, hfe⟩⟩
      · exact hhole q (List.mem_append_left _ (List.mem_append_left _ hq)) hfe
    rw [xValOccursOp_append] at hf
    rcases hf with h | h
    · rcases xValOccursOp_substFo h with h' | ⟨υ, y, hy⟩
      · rw [xValOccursOp_append, xValOccursOp_append] at h'
        rcases h' with (h'' | h'') | h''
        · exact Or.inl (h''.mono fun it hit => List.mem_append_left _ hit)
        · rw [Decomp.block₁, xValOccursOp_append, xValOccursOp_append] at h''
          rcases h'' with (h₃ | h₃) | h₃
          · obtain ⟨jt, hjt, hfj⟩ := h₃
            rw [Decomp.constraints] at hjt
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hjt
            obtain ⟨i, hi⟩ := hfj
            exact hhole q (List.mem_append_left _ (List.mem_append_right _ hq)) hi
          · obtain ⟨jt, hjt, hfj⟩ := h₃
            rw [Decomp.norms] at hjt
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hjt
            obtain ⟨i, hi⟩ := hfj
            exact hhole q (List.mem_append_left _ (List.mem_append_left _ hq)) hi
          · -- the rule it adds: its value is the rewrite rule's right-hand side
            obtain ⟨jt, hjt, hfj⟩ := h₃
            rcases List.mem_cons.mp hjt with rfl | hjt'
            · obtain ⟨i, hi⟩ := hfj
              exact Or.inr ⟨⟨τ₀, l, r⟩, hR, Or.inr hi⟩
            · rw [List.mem_singleton] at hjt'
              subst hjt'
              exact absurd hfj (by simp [XItem.ValOccursOp])
        · exact Or.inl (h''.mono fun it hit => List.mem_append_right _ hit)
      · exact hμops υ y hy
    · obtain ⟨υ, y, hy⟩ := xValOccursOp_xRecordsFo h
      exact hμops υ y hy

/-- **The invariant, along a whole derivation** (§4.6's third condition): every symbol in a value of
a system the procedure reaches is one of the initial system's values or one of the rewrite rules'.
Nothing is assumed of the derivation — it follows no strategy — because no rule writes anything
else.

The *recipes* are a different matter and the statement says nothing of them: `Discard` writes a
recipe deducing a value it already has, and the attacker is free to build it with any public
symbol. §4.6 reads its bound at `λ`, which is the values. -/
theorem xOpsFrom_of_derivation {Γ Λ : XSystem S α ι} (h : XTransStar R Γ Λ) :
    xValOccursOp f Λ → XOpsFrom R Γ f := by
  induction h with
  | refl => exact Or.inl
  | @tail Δ Θ hder hstep ih =>
    intro hf
    cases hstep with
    | pre hpre => exact ih (xValOccursOp_of_xStep hpre hf)
    | main hmain =>
      rcases xOpsFrom_of_xMainStep hmain hf with h' | h'
      · exact ih h'
      · exact Or.inr h'

/-- **And along a standard one**, which is the derivation soundness and completeness speak of. -/
theorem xOpsFrom_of_stdStar {Γ Λ : XSystem S α ι} (h : XStdStar R Γ Λ)
    (hf : xValOccursOp f Λ) : XOpsFrom R Γ f :=
  xOpsFrom_of_derivation h.toTransStar hf

end MainRules

/-! ## The symbols of the canonical solution (§4.6's third condition)

§4.1.1's construction reads an assignment off a resolved system: the records of `σ` give the
variables they resolve the values they record, and every other variable keeps its own fresh constant
(`canonFrom`). So the symbols of that assignment are the system's own — the records being value
items — together with the constants the construction invents, which are public (`FreshConsts.pub`)
and, where the construction inverts them, free in `E` (`FreshConsts.back_free`).
-/

section Canon

variable [DecidableEq (Sigma α)] {f : S.Op}

/-- **The canonical assignment's symbols are the system's values' and the construction's own.** -/
theorem occurs_canonFrom_lv {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    {Δ : XSystem S α ι}
    (h : ∃ (τ : S.Srt) (x : α τ) (i : ι), Occurs f ((canonFrom rc lv Δ).2 τ x i)) :
    (∃ (υ : S.Srt) (y : α υ) (j : ι), Occurs f (lv υ y j)) ∨ xValOccursOp f Δ := by
  induction Δ using List.reverseRecOn with
  | nil =>
    obtain ⟨τ, x, i, hx⟩ := h
    exact Or.inl ⟨τ, x, i, hx⟩
  | append_singleton Δ it ih =>
    obtain ⟨τ, x, i, hx⟩ := h
    rw [canonFrom_append] at hx
    have hmono : xValOccursOp f Δ → xValOccursOp f (Δ ++ [it]) := fun h' =>
      h'.mono fun jt hjt => List.mem_append_left _ hjt
    cases it with
    | solFo y t =>
      by_cases hxy : (⟨τ, x⟩ : Sigma α) = ⟨_, y⟩
      · -- the value is the record's, instantiated by the assignment read so far
        obtain ⟨rfl, hx'⟩ := Sigma.mk.injEq .. ▸ hxy
        cases eq_of_heq hx'
        dsimp only [canonStep] at hx
        rw [updSubst_self] at hx
        rcases occurs_subst hx with h' | ⟨υ, z, h'⟩
        · exact Or.inr ⟨XItem.solFo x t, List.mem_append_right _ (List.mem_cons_self ..),
            ⟨i, h'⟩⟩
        · exact (ih ⟨υ, z, i, h'⟩).imp id hmono
      · dsimp only [canonStep] at hx
        rw [updSubst_of_ne _ _ _ _ hxy] at hx
        exact (ih ⟨τ, x, i, hx⟩).imp id hmono
    | solSo X M =>
      dsimp only [canonStep] at hx
      exact (ih ⟨τ, x, i, hx⟩).imp id hmono
    | pub w =>
      dsimp only [canonStep] at hx
      exact (ih ⟨τ, x, i, hx⟩).imp id hmono
    | ded X t =>
      dsimp only [canonStep] at hx
      exact (ih ⟨τ, x, i, hx⟩).imp id hmono
    | eq u v =>
      dsimp only [canonStep] at hx
      exact (ih ⟨τ, x, i, hx⟩).imp id hmono
    | neq u v =>
      dsimp only [canonStep] at hx
      exact (ih ⟨τ, x, i, hx⟩).imp id hmono
    | know M t =>
      dsimp only [canonStep] at hx
      exact (ih ⟨τ, x, i, hx⟩).imp id hmono
    | eqn Zs M N =>
      dsimp only [canonStep] at hx
      exact (ih ⟨τ, x, i, hx⟩).imp id hmono
    | norm t =>
      dsimp only [canonStep] at hx
      exact (ih ⟨τ, x, i, hx⟩).imp id hmono

variable [Kinds S] {E : Rules S α}

/-- **The only symbol of a variable's own constant is that constant.** -/
theorem eq_c_of_occurs_lv₀ {Γ : XSystem S α ι} (hc : FreshConsts E Γ) {τ : S.Srt} {x : α τ}
    {i : ι} (h : Occurs f (hc.lv₀ τ x i)) : f = hc.c τ x :=
  eq_of_occurs_constTerm _ _ h


end Canon

end Procedure
