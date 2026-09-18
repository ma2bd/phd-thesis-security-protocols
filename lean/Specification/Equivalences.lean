import Specification.Projection

/-!
# Observational equivalences (§3.1.3, §3.1.4 and §3.1.5)

May-equivalence `≈may`, barbed congruence `≈b`, strong barbed congruence `≈bf` and
diff-equivalence `≈sel`, with Lemma 3.4 on barbed pre-congruences and Theorem 3.5:

  `≈sel ⊆ ≈bf ⊆ ≈b ⊆ ≈may`.

The four relations compare *simple* configurations, that is configurations with one
component (`ι = Unit`); diff-equivalence is witnessed by a double configuration
(`ι = Bool`), and the projections of `Specification.Projection` relate the two.

**On the proof of Theorem 3.5.** Showing that `≈sel` is a strong barbed pre-congruence needs
one step the thesis states without proof: "comme 𝒦 est sans divergence, 𝒦' l'est également".
For every rule but (next) this is immediate, because `ℒ | 𝒦 → ℒ | 𝒦'`. The rule (next),
however, drops the *attacker's* running processes as well, so `ℒ | 𝒦'` is in general not
reachable from `ℒ | 𝒦`, and the attacker has to be repackaged: its running processes are put
in the waiting multiset and its waiting processes behind a `wait`, so that the phase change
hands them back (`noDiv_of_transition`, using `transitions_unwrap_wait`).
-/

namespace Specification

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι ι' : Type}

/-! ## Barbs -/

/-- A channel: a term together with its sort. -/
abbrev Chan (S : Signature) (α : S.Srt → Type) := Σ τ : S.Srt, Term S α τ

/-- `𝒦 ↓u`: some running process of `𝒦` emits on a channel `=ᴱ u`, in every component
(§3.1.3). -/
def Emits (E : Rules S α) (K : PreConfig S α ι) (c : Chan S α) : Prop :=
  ∃ P ∈ K.running, ∃ (υ : S.Srt) (v : Val S α ι c.1) (t : Val S α ι υ) (Q : Proc S α ι),
    P = .output v t Q ∧ Val.Eqv E v (fun _ => c.2)

section Barb

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op]

/-- A public closed channel `u ∈ ℱpub[∅]` (§3.1.3). -/
structure PubChan (c : Chan S α) : Prop where
  /-- Only public symbols occur in it. -/
  pub : PubTerm c.2
  /-- It has no variables. -/
  closed : c.2.varFinset = ∅

/-- `𝒦 ⇓u`: some configuration reachable from `𝒦` emits on `u` (§3.1.3). -/
def Barb (E : Rules S α) (K : PreConfig S α ι) (c : Chan S α) : Prop :=
  ∃ K', Transitions E K K' ∧ Emits E K' c

theorem Emits.barb {E : Rules S α} {K : PreConfig S α ι} {c : Chan S α} (h : Emits E K c) :
    Barb E K c := ⟨K, .refl, h⟩

theorem Barb.of_transitions {E : Rules S α} {K K' : PreConfig S α ι} {c : Chan S α}
    (hstep : Transitions E K K') (h : Barb E K' c) : Barb E K c := by
  obtain ⟨K'', hstep', hem⟩ := h
  exact ⟨K'', hstep.trans hstep', hem⟩

/-! ## May-equivalence -/

/-- May-equivalence `≈may` (§3.1.3): no public context can tell the two configurations apart
by an emission on a public channel. -/
def MayEquiv (E : Rules S α) (K₁ K₂ : PreConfig S α ι) : Prop :=
  ∀ L : PreConfig S α ι, L.Public → ∀ c : Chan S α, PubChan c →
    (Barb E (L.comp K₁) c ↔ Barb E (L.comp K₂) c)

/-! ## Barbed pre-congruences -/

/-- A barbed pre-congruence (§3.1.3). -/
structure IsBarbedPrecong (E : Rules S α)
    (R : PreConfig S α ι → PreConfig S α ι → Prop) : Prop where
  /-- The relation is symmetric. -/
  symm : ∀ {K₁ K₂}, R K₁ K₂ → R K₂ K₁
  /-- An emission is answered by an emission after some transitions. -/
  barb : ∀ {K₁ K₂}, R K₁ K₂ → ∀ c, PubChan c → Emits E K₁ c → Barb E K₂ c
  /-- A transition is answered by some transitions. -/
  step : ∀ {K₁ K₂ K₁'}, R K₁ K₂ → Transition E K₁ K₁' →
    ∃ K₂', Transitions E K₂ K₂' ∧ R K₁' K₂'
  /-- The relation is preserved by public contexts. -/
  comp : ∀ {K₁ K₂}, R K₁ K₂ → ∀ L : PreConfig S α ι, L.Public → R (L.comp K₁) (L.comp K₂)

/-- A strong barbed pre-congruence (§3.1.3): the same conditions with `↓` for `⇓` and one
transition for several. -/
structure IsStrongBarbedPrecong (E : Rules S α)
    (R : PreConfig S α ι → PreConfig S α ι → Prop) : Prop where
  /-- The relation is symmetric. -/
  symm : ∀ {K₁ K₂}, R K₁ K₂ → R K₂ K₁
  /-- An emission is answered by an emission. -/
  emits : ∀ {K₁ K₂}, R K₁ K₂ → ∀ c, PubChan c → Emits E K₁ c → Emits E K₂ c
  /-- A transition is answered by one transition. -/
  step : ∀ {K₁ K₂ K₁'}, R K₁ K₂ → Transition E K₁ K₁' →
    ∃ K₂', Transition E K₂ K₂' ∧ R K₁' K₂'
  /-- The relation is preserved by public contexts. -/
  comp : ∀ {K₁ K₂}, R K₁ K₂ → ∀ L : PreConfig S α ι, L.Public → R (L.comp K₁) (L.comp K₂)

/-- A strong barbed pre-congruence is a barbed pre-congruence. -/
theorem IsStrongBarbedPrecong.isBarbedPrecong {E : Rules S α}
    {R : PreConfig S α ι → PreConfig S α ι → Prop} (h : IsStrongBarbedPrecong E R) :
    IsBarbedPrecong E R where
  symm := h.symm
  barb hR c hc hem := (h.emits hR c hc hem).barb
  step hR hstep := by
    obtain ⟨K₂', hstep', hR'⟩ := h.step hR hstep
    exact ⟨K₂', .single hstep', hR'⟩
  comp := h.comp

/-! ### Lemma 3.4 -/

section Precong

variable {E : Rules S α} {R R₁ R₂ : PreConfig S α ι → PreConfig S α ι → Prop}

/-- **Lemma 3.4 (i).** The empty relation is a barbed pre-congruence. -/
theorem isBarbedPrecong_bot : IsBarbedPrecong E (fun _ _ : PreConfig S α ι => False) where
  symm h := h.elim
  barb h := h.elim
  step h := h.elim
  comp h := h.elim

/-- **Lemma 3.4 (i).** Equality is a barbed pre-congruence. -/
theorem isBarbedPrecong_eq : IsBarbedPrecong E (fun K₁ K₂ : PreConfig S α ι => K₁ = K₂) where
  symm h := h.symm
  barb h _ _ hem := h ▸ hem.barb
  step h hstep := ⟨_, .single (h ▸ hstep), rfl⟩
  comp h _ _ := by rw [h]

/-- **Lemma 3.4 (ii).** A union of barbed pre-congruences is a barbed pre-congruence. -/
theorem isBarbedPrecong_sUnion
    {Rs : Set (PreConfig S α ι → PreConfig S α ι → Prop)}
    (h : ∀ R ∈ Rs, IsBarbedPrecong E R) :
    IsBarbedPrecong E (fun K₁ K₂ => ∃ R ∈ Rs, R K₁ K₂) where
  symm := fun ⟨R, hR, hK⟩ => ⟨R, hR, (h R hR).symm hK⟩
  barb := fun ⟨R, hR, hK⟩ c hc hem => (h R hR).barb hK c hc hem
  step := fun ⟨R, hR, hK⟩ hstep => by
    obtain ⟨K₂', hstep', hK'⟩ := (h R hR).step hK hstep
    exact ⟨K₂', hstep', R, hR, hK'⟩
  comp := fun ⟨R, hR, hK⟩ L hL => ⟨R, hR, (h R hR).comp hK L hL⟩

/-- The step condition of a barbed pre-congruence extends to several transitions. -/
theorem IsBarbedPrecong.step_star (h : IsBarbedPrecong E R) {K₁ K₂ K₁' : PreConfig S α ι}
    (hR : R K₁ K₂) (hstep : Transitions E K₁ K₁') :
    ∃ K₂', Transitions E K₂ K₂' ∧ R K₁' K₂' := by
  induction hstep with
  | refl => exact ⟨K₂, .refl, hR⟩
  | tail _ hlast ih =>
    obtain ⟨K₂', hstep', hR'⟩ := ih
    obtain ⟨K₂'', hstep'', hR''⟩ := h.step hR' hlast
    exact ⟨K₂'', hstep'.trans hstep'', hR''⟩

/-- A barb, and not only an emission, is answered by a barb. -/
theorem IsBarbedPrecong.barb_of_barb (h : IsBarbedPrecong E R) {K₁ K₂ : PreConfig S α ι}
    (hR : R K₁ K₂) {c : Chan S α} (hc : PubChan c) (hb : Barb E K₁ c) : Barb E K₂ c := by
  obtain ⟨K₁', hstep, hem⟩ := hb
  obtain ⟨K₂', hstep', hR'⟩ := h.step_star hR hstep
  exact Barb.of_transitions hstep' (h.barb hR' c hc hem)

/-- **Lemma 3.4 (iii).** -/
theorem IsBarbedPrecong.comp_precong (h₁ : IsBarbedPrecong E R₁)
    (h₂ : IsBarbedPrecong E R₂) :
    IsBarbedPrecong E (fun K₁ K₂ => (∃ K, R₁ K₁ K ∧ R₂ K K₂) ∨ ∃ K, R₂ K₁ K ∧ R₁ K K₂) where
  symm := by
    rintro K₁ K₂ (⟨K, hac, hb⟩ | ⟨K, hac, hb⟩)
    · exact Or.inr ⟨K, h₂.symm hb, h₁.symm hac⟩
    · exact Or.inl ⟨K, h₁.symm hb, h₂.symm hac⟩
  barb := by
    rintro K₁ K₂ (⟨K, hac, hb⟩ | ⟨K, hac, hb⟩) c hc hem
    · exact h₂.barb_of_barb hb hc (h₁.barb hac c hc hem)
    · exact h₁.barb_of_barb hb hc (h₂.barb hac c hc hem)
  step := by
    rintro K₁ K₂ K₁' (⟨K, hac, hb⟩ | ⟨K, hac, hb⟩) hstep
    · obtain ⟨K', hstep', hR'⟩ := h₁.step hac hstep
      obtain ⟨K₂', hstep'', hR''⟩ := h₂.step_star hb hstep'
      exact ⟨K₂', hstep'', Or.inl ⟨K', hR', hR''⟩⟩
    · obtain ⟨K', hstep', hR'⟩ := h₂.step hac hstep
      obtain ⟨K₂', hstep'', hR''⟩ := h₁.step_star hb hstep'
      exact ⟨K₂', hstep'', Or.inr ⟨K', hR', hR''⟩⟩
  comp := by
    rintro K₁ K₂ (⟨K, hac, hb⟩ | ⟨K, hac, hb⟩) L hL
    · exact Or.inl ⟨L.comp K, h₁.comp hac L hL, h₂.comp hb L hL⟩
    · exact Or.inr ⟨L.comp K, h₂.comp hac L hL, h₁.comp hb L hL⟩

/-- **Lemma 3.4 (iv).** The reflexive closure of a barbed pre-congruence. -/
theorem IsBarbedPrecong.reflGen (h : IsBarbedPrecong E R) :
    IsBarbedPrecong E (Relation.ReflGen R) where
  symm := by
    rintro K₁ K₂ (_ | hR)
    · exact .refl
    · exact .single (h.symm hR)
  barb := by
    rintro K₁ K₂ (_ | hR) c hc hem
    · exact hem.barb
    · exact h.barb hR c hc hem
  step := by
    rintro K₁ K₂ K₁' (_ | hR) hstep
    · exact ⟨K₁', .single hstep, .refl⟩
    · obtain ⟨K₂', hstep', hR'⟩ := h.step hR hstep
      exact ⟨K₂', hstep', .single hR'⟩
  comp := by
    rintro K₁ K₂ (_ | hR) L hL
    · exact .refl
    · exact .single (h.comp hR L hL)

/-- **Lemma 3.4 (iv).** The transitive closure of a barbed pre-congruence. -/
theorem IsBarbedPrecong.transGen (h : IsBarbedPrecong E R) :
    IsBarbedPrecong E (Relation.TransGen R) where
  symm := by
    intro K₁ K₂ hR
    induction hR with
    | single hab => exact .single (h.symm hab)
    | tail _ hbc ih => exact ih.head (h.symm hbc)
  barb := by
    intro K₁ K₂ hR c hc hem
    induction hR with
    | single hab => exact h.barb hab c hc hem
    | tail _ hbc ih => exact h.barb_of_barb hbc hc ih
  step := by
    intro K₁ K₂ K₁' hR hstep
    induction hR generalizing K₁' with
    | single hab =>
      obtain ⟨K₂', hstep', hR'⟩ := h.step hab hstep
      exact ⟨K₂', hstep', .single hR'⟩
    | tail hab hbc ih =>
      obtain ⟨K', hstep', hR'⟩ := ih hstep
      obtain ⟨K₂', hstep'', hR''⟩ := h.step_star hbc hstep'
      exact ⟨K₂', hstep'', hR'.tail hR''⟩
  comp := by
    intro K₁ K₂ hR L hL
    induction hR with
    | single hab => exact .single (h.comp hab L hL)
    | tail _ hbc ih => exact ih.tail (h.comp hbc L hL)

/-! ### Lemma 3.4 for strong barbed pre-congruences -/

/-- **Lemma 3.4 (i), strong.** -/
theorem isStrongBarbedPrecong_bot :
    IsStrongBarbedPrecong E (fun _ _ : PreConfig S α ι => False) where
  symm h := h.elim
  emits h := h.elim
  step h := h.elim
  comp h := h.elim

/-- **Lemma 3.4 (i), strong.** -/
theorem isStrongBarbedPrecong_eq :
    IsStrongBarbedPrecong E (fun K₁ K₂ : PreConfig S α ι => K₁ = K₂) where
  symm h := h.symm
  emits h _ _ hem := h ▸ hem
  step h hstep := ⟨_, h ▸ hstep, rfl⟩
  comp h _ _ := by rw [h]

/-- **Lemma 3.4 (ii), strong.** -/
theorem isStrongBarbedPrecong_sUnion
    {Rs : Set (PreConfig S α ι → PreConfig S α ι → Prop)}
    (h : ∀ R ∈ Rs, IsStrongBarbedPrecong E R) :
    IsStrongBarbedPrecong E (fun K₁ K₂ => ∃ R ∈ Rs, R K₁ K₂) where
  symm := fun ⟨R, hR, hK⟩ => ⟨R, hR, (h R hR).symm hK⟩
  emits := fun ⟨R, hR, hK⟩ c hc hem => (h R hR).emits hK c hc hem
  step := fun ⟨R, hR, hK⟩ hstep => by
    obtain ⟨K₂', hstep', hK'⟩ := (h R hR).step hK hstep
    exact ⟨K₂', hstep', R, hR, hK'⟩
  comp := fun ⟨R, hR, hK⟩ L hL => ⟨R, hR, (h R hR).comp hK L hL⟩

/-- **Lemma 3.4 (iii), strong.** -/
theorem IsStrongBarbedPrecong.comp_precong (h₁ : IsStrongBarbedPrecong E R₁)
    (h₂ : IsStrongBarbedPrecong E R₂) :
    IsStrongBarbedPrecong E
      (fun K₁ K₂ => (∃ K, R₁ K₁ K ∧ R₂ K K₂) ∨ ∃ K, R₂ K₁ K ∧ R₁ K K₂) where
  symm := by
    rintro K₁ K₂ (⟨K, hac, hb⟩ | ⟨K, hac, hb⟩)
    · exact Or.inr ⟨K, h₂.symm hb, h₁.symm hac⟩
    · exact Or.inl ⟨K, h₁.symm hb, h₂.symm hac⟩
  emits := by
    rintro K₁ K₂ (⟨K, hac, hb⟩ | ⟨K, hac, hb⟩) c hc hem
    · exact h₂.emits hb c hc (h₁.emits hac c hc hem)
    · exact h₁.emits hb c hc (h₂.emits hac c hc hem)
  step := by
    rintro K₁ K₂ K₁' (⟨K, hac, hb⟩ | ⟨K, hac, hb⟩) hstep
    · obtain ⟨K', hstep', hR'⟩ := h₁.step hac hstep
      obtain ⟨K₂', hstep'', hR''⟩ := h₂.step hb hstep'
      exact ⟨K₂', hstep'', Or.inl ⟨K', hR', hR''⟩⟩
    · obtain ⟨K', hstep', hR'⟩ := h₂.step hac hstep
      obtain ⟨K₂', hstep'', hR''⟩ := h₁.step hb hstep'
      exact ⟨K₂', hstep'', Or.inr ⟨K', hR', hR''⟩⟩
  comp := by
    rintro K₁ K₂ (⟨K, hac, hb⟩ | ⟨K, hac, hb⟩) L hL
    · exact Or.inl ⟨L.comp K, h₁.comp hac L hL, h₂.comp hb L hL⟩
    · exact Or.inr ⟨L.comp K, h₂.comp hac L hL, h₁.comp hb L hL⟩

/-- **Lemma 3.4 (iv), strong.** -/
theorem IsStrongBarbedPrecong.reflGen (h : IsStrongBarbedPrecong E R) :
    IsStrongBarbedPrecong E (Relation.ReflGen R) where
  symm := by
    rintro K₁ K₂ (_ | hR)
    · exact .refl
    · exact .single (h.symm hR)
  emits := by
    rintro K₁ K₂ (_ | hR) c hc hem
    · exact hem
    · exact h.emits hR c hc hem
  step := by
    rintro K₁ K₂ K₁' (_ | hR) hstep
    · exact ⟨K₁', hstep, .refl⟩
    · obtain ⟨K₂', hstep', hR'⟩ := h.step hR hstep
      exact ⟨K₂', hstep', .single hR'⟩
  comp := by
    rintro K₁ K₂ (_ | hR) L hL
    · exact .refl
    · exact .single (h.comp hR L hL)

/-- **Lemma 3.4 (iv), strong.** -/
theorem IsStrongBarbedPrecong.transGen (h : IsStrongBarbedPrecong E R) :
    IsStrongBarbedPrecong E (Relation.TransGen R) where
  symm := by
    intro K₁ K₂ hR
    induction hR with
    | single hab => exact .single (h.symm hab)
    | tail _ hbc ih => exact ih.head (h.symm hbc)
  emits := by
    intro K₁ K₂ hR c hc hem
    induction hR with
    | single hab => exact h.emits hab c hc hem
    | tail _ hbc ih => exact h.emits hbc c hc ih
  step := by
    intro K₁ K₂ K₁' hR hstep
    induction hR generalizing K₁' with
    | single hab =>
      obtain ⟨K₂', hstep', hR'⟩ := h.step hab hstep
      exact ⟨K₂', hstep', .single hR'⟩
    | tail hab hbc ih =>
      obtain ⟨K', hstep', hR'⟩ := ih hstep
      obtain ⟨K₂', hstep'', hR''⟩ := h.step hbc hstep'
      exact ⟨K₂', hstep'', hR'.tail hR''⟩
  comp := by
    intro K₁ K₂ hR L hL
    induction hR with
    | single hab => exact .single (h.comp hab L hL)
    | tail _ hbc ih => exact ih.tail (h.comp hbc L hL)

end Precong

/-! ## The barbed congruences -/

/-- The barbed congruence `≈b`: the largest barbed pre-congruence (§3.1.3). -/
def BarbedCong (E : Rules S α) (K₁ K₂ : PreConfig S α ι) : Prop :=
  ∃ R, IsBarbedPrecong E R ∧ R K₁ K₂

/-- The strong barbed congruence `≈bf` (§3.1.3). -/
def StrongBarbedCong (E : Rules S α) (K₁ K₂ : PreConfig S α ι) : Prop :=
  ∃ R, IsStrongBarbedPrecong E R ∧ R K₁ K₂

section Cong

variable {E : Rules S α} {R : PreConfig S α ι → PreConfig S α ι → Prop}

/-- Every barbed pre-congruence is contained in `≈b`. -/
theorem IsBarbedPrecong.le_barbedCong (h : IsBarbedPrecong E R) {K₁ K₂ : PreConfig S α ι}
    (hR : R K₁ K₂) : BarbedCong E K₁ K₂ := ⟨R, h, hR⟩

/-- Every strong barbed pre-congruence is contained in `≈bf`. -/
theorem IsStrongBarbedPrecong.le_strongBarbedCong (h : IsStrongBarbedPrecong E R)
    {K₁ K₂ : PreConfig S α ι} (hR : R K₁ K₂) : StrongBarbedCong E K₁ K₂ := ⟨R, h, hR⟩

/-- `≈b` is itself a barbed pre-congruence, by Lemma 3.4 (ii): it is the union of them
all. -/
theorem isBarbedPrecong_barbedCong : IsBarbedPrecong E (BarbedCong E (ι := ι)) := by
  have h := isBarbedPrecong_sUnion (E := E) (ι := ι)
    (Rs := {R | IsBarbedPrecong E R}) fun _ hR => hR
  exact h

/-- `≈bf` is itself a strong barbed pre-congruence. -/
theorem isStrongBarbedPrecong_strongBarbedCong :
    IsStrongBarbedPrecong E (StrongBarbedCong E (ι := ι)) := by
  have h := isStrongBarbedPrecong_sUnion (E := E) (ι := ι)
    (Rs := {R | IsStrongBarbedPrecong E R}) fun _ hR => hR
  exact h

/-- `≈b` is reflexive, by Lemma 3.4 (i). -/
theorem barbedCong_refl (K : PreConfig S α ι) : BarbedCong E K K :=
  isBarbedPrecong_eq.le_barbedCong rfl

/-- `≈b` is symmetric. -/
theorem BarbedCong.symm {K₁ K₂ : PreConfig S α ι} (h : BarbedCong E K₁ K₂) :
    BarbedCong E K₂ K₁ := isBarbedPrecong_barbedCong.symm h

/-- `≈b` is transitive, by Lemma 3.4 (iii). -/
theorem BarbedCong.trans {K₁ K₂ K₃ : PreConfig S α ι} (h₁ : BarbedCong E K₁ K₂)
    (h₂ : BarbedCong E K₂ K₃) : BarbedCong E K₁ K₃ :=
  (isBarbedPrecong_barbedCong.comp_precong isBarbedPrecong_barbedCong).le_barbedCong
    (Or.inl ⟨K₂, h₁, h₂⟩)

/-- `≈bf` is reflexive. -/
theorem strongBarbedCong_refl (K : PreConfig S α ι) : StrongBarbedCong E K K :=
  isStrongBarbedPrecong_eq.le_strongBarbedCong rfl

/-- `≈bf` is symmetric. -/
theorem StrongBarbedCong.symm {K₁ K₂ : PreConfig S α ι} (h : StrongBarbedCong E K₁ K₂) :
    StrongBarbedCong E K₂ K₁ := isStrongBarbedPrecong_strongBarbedCong.symm h

/-- `≈bf` is transitive. -/
theorem StrongBarbedCong.trans {K₁ K₂ K₃ : PreConfig S α ι} (h₁ : StrongBarbedCong E K₁ K₂)
    (h₂ : StrongBarbedCong E K₂ K₃) : StrongBarbedCong E K₁ K₃ :=
  (isStrongBarbedPrecong_strongBarbedCong.comp_precong
    isStrongBarbedPrecong_strongBarbedCong).le_strongBarbedCong (Or.inl ⟨K₂, h₁, h₂⟩)

/-! ### `≈bf ⊆ ≈b ⊆ ≈may` -/

/-- **Theorem 3.5, second inclusion.** -/
theorem StrongBarbedCong.barbedCong {K₁ K₂ : PreConfig S α ι}
    (h : StrongBarbedCong E K₁ K₂) : BarbedCong E K₁ K₂ := by
  obtain ⟨R, hR, hK⟩ := h
  exact hR.isBarbedPrecong.le_barbedCong hK

/-- **Theorem 3.5, third inclusion.** -/
theorem BarbedCong.mayEquiv {K₁ K₂ : PreConfig S α ι} (h : BarbedCong E K₁ K₂) :
    MayEquiv E K₁ K₂ := by
  intro L hL c hc
  have hcomp := isBarbedPrecong_barbedCong.comp h L hL
  exact ⟨fun hb => isBarbedPrecong_barbedCong.barb_of_barb hcomp hc hb,
    fun hb => isBarbedPrecong_barbedCong.barb_of_barb hcomp.symm hc hb⟩

end Cong

end Barb

end Specification
