import Specification.Projection

/-!
# Observational equivalences (§3.1.3, §3.1.4 and §3.1.5)

May-equivalence `≈may`, barbed congruence `≈b`, strong barbed congruence `≈bf` and diff-equivalence
`≈sel`, with `lem:precongb` on barbed pre-congruences and `th:equiv_incl`:

  `≈sel ⊆ ≈bf ⊆ ≈b ⊆ ≈may`.

The four relations compare *simple* configurations, that is configurations with one
component (`ι = Unit`); diff-equivalence is witnessed by a double configuration
(`ι = Bool`), and the projections of `Specification.Projection` relate the two.

**On the proof of `th:equiv_incl`.** Showing that `≈sel` is a strong barbed pre-congruence needs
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

/-! ## Simple configurations as double ones -/

/-- A simple configuration seen as a double one, with both components equal. -/
abbrev diag (L : PreConfig S α Unit) : PreConfig S α Bool := L.map fun _ => ()

@[simp] theorem diag_map_unit (L : PreConfig S α Unit) (f : Unit → Bool) :
    (diag L).map f = L := by
  rw [diag, PreConfig.map_map]
  exact PreConfig.map_id L

@[simp] theorem diag_map_bool (L : PreConfig S α Unit) (f : Bool → Bool) :
    (diag L).map f = diag L := by
  rw [diag, PreConfig.map_map]

theorem diag_public [Kinds S] {L : PreConfig S α Unit} (hL : L.Public) :
    (diag L).Public := hL.map _

theorem diag_comp [DecidableEq S.Op] (L L' : PreConfig S α Unit) :
    diag (L.comp L') = (diag L).comp (diag L') := PreConfig.comp_map _ _ _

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
  ∀ L : PreConfig S α ι, L.Public → L.AllClosed → ∀ c : Chan S α, PubChan c →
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
  comp : ∀ {K₁ K₂}, R K₁ K₂ → ∀ L : PreConfig S α ι, L.Public → L.AllClosed →
    R (L.comp K₁) (L.comp K₂)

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
  comp : ∀ {K₁ K₂}, R K₁ K₂ → ∀ L : PreConfig S α ι, L.Public → L.AllClosed →
    R (L.comp K₁) (L.comp K₂)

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

/-! ### `lem:precongb` -/

section Precong

variable {E : Rules S α} {R R₁ R₂ : PreConfig S α ι → PreConfig S α ι → Prop}

/-- **`lem:precongb` (i).** The empty relation is a barbed pre-congruence. -/
theorem isBarbedPrecong_bot : IsBarbedPrecong E (fun _ _ : PreConfig S α ι => False) where
  symm h := h.elim
  barb h := h.elim
  step h := h.elim
  comp h := h.elim

/-- **`lem:precongb` (i).** Equality is a barbed pre-congruence. -/
theorem isBarbedPrecong_eq : IsBarbedPrecong E (fun K₁ K₂ : PreConfig S α ι => K₁ = K₂) where
  symm h := h.symm
  barb h _ _ hem := h ▸ hem.barb
  step h hstep := ⟨_, .single (h ▸ hstep), rfl⟩
  comp h _ _ _ := by rw [h]

/-- **`lem:precongb` (ii).** A union of barbed pre-congruences is a barbed pre-congruence. -/
theorem isBarbedPrecong_sUnion
    {Rs : Set (PreConfig S α ι → PreConfig S α ι → Prop)}
    (h : ∀ R ∈ Rs, IsBarbedPrecong E R) :
    IsBarbedPrecong E (fun K₁ K₂ => ∃ R ∈ Rs, R K₁ K₂) where
  symm := fun ⟨R, hR, hK⟩ => ⟨R, hR, (h R hR).symm hK⟩
  barb := fun ⟨R, hR, hK⟩ c hc hem => (h R hR).barb hK c hc hem
  step := fun ⟨R, hR, hK⟩ hstep => by
    obtain ⟨K₂', hstep', hK'⟩ := (h R hR).step hK hstep
    exact ⟨K₂', hstep', R, hR, hK'⟩
  comp := fun ⟨R, hR, hK⟩ L hL hLcl => ⟨R, hR, (h R hR).comp hK L hL hLcl⟩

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

/-- **`lem:precongb` (iii).** -/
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
    rintro K₁ K₂ (⟨K, hac, hb⟩ | ⟨K, hac, hb⟩) L hL hLcl
    · exact Or.inl ⟨L.comp K, h₁.comp hac L hL hLcl, h₂.comp hb L hL hLcl⟩
    · exact Or.inr ⟨L.comp K, h₂.comp hac L hL hLcl, h₁.comp hb L hL hLcl⟩

/-- **`lem:precongb` (iv).** The reflexive closure of a barbed pre-congruence. -/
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
    rintro K₁ K₂ (_ | hR) L hL hLcl
    · exact .refl
    · exact .single (h.comp hR L hL hLcl)

/-- **`lem:precongb` (iv).** The transitive closure of a barbed pre-congruence. -/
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
    intro K₁ K₂ hR L hL hLcl
    induction hR with
    | single hab => exact .single (h.comp hab L hL hLcl)
    | tail _ hbc ih => exact ih.tail (h.comp hbc L hL hLcl)

/-! ### `lem:precongb` for strong barbed pre-congruences -/

/-- **`lem:precongb` (i), strong.** -/
theorem isStrongBarbedPrecong_bot :
    IsStrongBarbedPrecong E (fun _ _ : PreConfig S α ι => False) where
  symm h := h.elim
  emits h := h.elim
  step h := h.elim
  comp h := h.elim

/-- **`lem:precongb` (i), strong.** -/
theorem isStrongBarbedPrecong_eq :
    IsStrongBarbedPrecong E (fun K₁ K₂ : PreConfig S α ι => K₁ = K₂) where
  symm h := h.symm
  emits h _ _ hem := h ▸ hem
  step h hstep := ⟨_, h ▸ hstep, rfl⟩
  comp h _ _ _ := by rw [h]

/-- **`lem:precongb` (ii), strong.** -/
theorem isStrongBarbedPrecong_sUnion
    {Rs : Set (PreConfig S α ι → PreConfig S α ι → Prop)}
    (h : ∀ R ∈ Rs, IsStrongBarbedPrecong E R) :
    IsStrongBarbedPrecong E (fun K₁ K₂ => ∃ R ∈ Rs, R K₁ K₂) where
  symm := fun ⟨R, hR, hK⟩ => ⟨R, hR, (h R hR).symm hK⟩
  emits := fun ⟨R, hR, hK⟩ c hc hem => (h R hR).emits hK c hc hem
  step := fun ⟨R, hR, hK⟩ hstep => by
    obtain ⟨K₂', hstep', hK'⟩ := (h R hR).step hK hstep
    exact ⟨K₂', hstep', R, hR, hK'⟩
  comp := fun ⟨R, hR, hK⟩ L hL hLcl => ⟨R, hR, (h R hR).comp hK L hL hLcl⟩

/-- **`lem:precongb` (iii), strong.** -/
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
    rintro K₁ K₂ (⟨K, hac, hb⟩ | ⟨K, hac, hb⟩) L hL hLcl
    · exact Or.inl ⟨L.comp K, h₁.comp hac L hL hLcl, h₂.comp hb L hL hLcl⟩
    · exact Or.inr ⟨L.comp K, h₂.comp hac L hL hLcl, h₁.comp hb L hL hLcl⟩

/-- **`lem:precongb` (iv), strong.** -/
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
    rintro K₁ K₂ (_ | hR) L hL hLcl
    · exact .refl
    · exact .single (h.comp hR L hL hLcl)

/-- **`lem:precongb` (iv), strong.** -/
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
    intro K₁ K₂ hR L hL hLcl
    induction hR with
    | single hab => exact .single (h.comp hab L hL hLcl)
    | tail _ hbc ih => exact ih.tail (h.comp hbc L hL hLcl)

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

/-- `≈b` is itself a barbed pre-congruence, by `lem:precongb` (ii): it is the union of them all. -/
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

/-- `≈b` is reflexive, by `lem:precongb` (i). -/
theorem barbedCong_refl (K : PreConfig S α ι) : BarbedCong E K K :=
  isBarbedPrecong_eq.le_barbedCong rfl

/-- `≈b` is symmetric. -/
theorem BarbedCong.symm {K₁ K₂ : PreConfig S α ι} (h : BarbedCong E K₁ K₂) :
    BarbedCong E K₂ K₁ := isBarbedPrecong_barbedCong.symm h

/-- `≈b` is transitive, by `lem:precongb` (iii). -/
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

/-- **`th:equiv_incl`, second inclusion.** -/
theorem StrongBarbedCong.barbedCong {K₁ K₂ : PreConfig S α ι}
    (h : StrongBarbedCong E K₁ K₂) : BarbedCong E K₁ K₂ := by
  obtain ⟨R, hR, hK⟩ := h
  exact hR.isBarbedPrecong.le_barbedCong hK

/-- **`th:equiv_incl`, third inclusion.** -/
theorem BarbedCong.mayEquiv {K₁ K₂ : PreConfig S α ι} (h : BarbedCong E K₁ K₂) :
    MayEquiv E K₁ K₂ := by
  intro L hL hLcl c hc
  have hcomp := isBarbedPrecong_barbedCong.comp h L hL hLcl
  exact ⟨fun hb => isBarbedPrecong_barbedCong.barb_of_barb hcomp hc hb,
    fun hb => isBarbedPrecong_barbedCong.barb_of_barb hcomp.symm hc hb⟩

end Cong

/-! ## Diff-equivalence -/

section Diff

variable {E : Rules S α}

theorem DivergesStar.of_transitions {K K' : PreConfig S α ι} (hstep : Transitions E K K')
    (h : DivergesStar E K') : DivergesStar E K := by
  obtain ⟨M, hstep', hdiv⟩ := h
  exact ⟨M, hstep.trans hstep', hdiv⟩

/-- A double configuration is *without divergence* when no public context makes it diverge
(§3.1.4). -/
def NoDiv (E : Rules S α) (K : PreConfig S α Bool) : Prop :=
  ∀ L : PreConfig S α Unit, L.Public → L.AllClosed → ¬ DivergesStar E ((diag L).comp K)

theorem NoDiv.not_diverges {K : PreConfig S α Bool} (h : NoDiv E K) : ¬ Diverges E K := by
  intro hdiv
  refine h (emptyConfig S α Unit) ⟨fun _ => rfl, by simp, by simp⟩ ⟨by simp, by simp⟩ ?_
  rw [show diag (emptyConfig S α Unit) = emptyConfig S α Bool from by
    simp [diag, PreConfig.map, Function.comp_def], emptyConfig_comp]
  exact ⟨K, .refl, hdiv⟩

/-- Diff-equivalence `≈sel` (§3.1.4): the two configurations are the projections of a double
configuration without divergence. Following the convention of §3.1.4, that double
configuration restricts simple names. -/
def DiffEquiv (E : Rules S α) (K₁ K₂ : PreConfig S α Unit) : Prop :=
  ∃ K : PreConfig S α Bool, K.SimpleNames ∧ NoDiv E K ∧ K.fst = K₁ ∧ K.snd = K₂

/-- **No divergence survives a transition.** The thesis disposes of this in one line inside the
proof of `th:equiv_incl`. For every rule but (next) it is immediate, since `ℒ | 𝒦 → ℒ | 𝒦'`. The
rule (next) also drops the attacker's running processes, so `ℒ | 𝒦'` need not be reachable from `ℒ |
𝒦`; the attacker is repackaged instead, its running processes moved to the waiting multiset and its
waiting processes put behind a `wait`, so that the phase change hands both back. -/
theorem NoDiv.transition {K K' : PreConfig S α Bool} (h : NoDiv E K)
    (hstep : Transition E K K') : NoDiv E K' := by
  intro L hL hLcl hdiv
  rcases hstep.comp_left_or_next (diag L) (diag_public hL).names with hc | ⟨hK', hPa⟩
  · exact h L hL hLcl (hdiv.of_transitions (.single hc))
  · subst hK'
    have hLt : (⟨fun _ => ∅, 0, L.running + L.waiting.map Proc.wait⟩ :
        PreConfig S α Unit).Public := by
      refine ⟨fun _ => rfl, by simp, fun P hP => ?_⟩
      rcases Multiset.mem_add.mp hP with hmem | hmem
      · exact hL.running P hmem
      · obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hmem
        exact hL.waiting Q hQ
    have hLtcl : (⟨fun _ => ∅, 0, L.running + L.waiting.map Proc.wait⟩ :
        PreConfig S α Unit).AllClosed := by
      refine ⟨by simp, fun P hP => ?_⟩
      rcases Multiset.mem_add.mp hP with hmem | hmem
      · exact hLcl.1 P hmem
      · obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hmem
        exact hLcl.2 Q hQ
    refine h ⟨fun _ => ∅, 0, L.running + L.waiting.map Proc.wait⟩ hLt hLtcl
      (DivergesStar.of_transitions ?_ hdiv)
    refine Relation.ReflTransGen.head (b := ⟨fun i => (diag L).names i ∪ K.names i,
      (diag L).running + ((diag L).waiting).map Proc.wait + K.waiting, 0⟩) ?_ ?_
    · rw [show (diag (⟨fun _ => ∅, 0, L.running + L.waiting.map Proc.wait⟩ :
          PreConfig S α Unit)).comp K
          = ⟨fun i => (diag L).names i ∪ K.names i, K.running,
            (diag L).running + ((diag L).waiting).map Proc.wait + K.waiting⟩ from by
        simp [PreConfig.comp, diag, PreConfig.map, hL.names, Function.comp_def]]
      exact .next (by simp [hPa])
    · have hun := transitions_unwrap_wait (E := E) (fun i => (diag L).names i ∪ K.names i)
        ((diag L).running + K.waiting) ((diag L).waiting) 0
      rw [show (diag L).running + K.waiting + ((diag L).waiting).map Proc.wait
          = (diag L).running + ((diag L).waiting).map Proc.wait + K.waiting from by
        ac_rfl] at hun
      exact hun

/-- **Diff-equivalence is a strong barbed pre-congruence.** This is the substance of
`th:equiv_incl`. -/
theorem isStrongBarbedPrecong_diffEquiv [∀ τ : S.Srt, Nonempty (α τ)] :
    IsStrongBarbedPrecong E (DiffEquiv E) where
  symm := by
    rintro K₁ K₂ ⟨K, hsimple, hnd, rfl, rfl⟩
    refine ⟨K.map Bool.not, hsimple.map _, fun L hL hLcl hdiv => hnd L hL hLcl ?_, ?_, ?_⟩
    · rw [show (diag L).comp (K.map Bool.not) = ((diag L).comp K).map Bool.not from by
        simp [PreConfig.comp_map]] at hdiv
      have := hdiv.map (f := Bool.not) fun b => ⟨!b, by simp⟩
      rwa [PreConfig.map_map, show Bool.not ∘ Bool.not = id from by
        funext b; simp, PreConfig.map_id] at this
    · simp [Function.comp_def]
    · simp [Function.comp_def]
  emits := by
    rintro K₁ K₂ ⟨K, hsimple, hnd, rfl, rfl⟩ c hc ⟨P, hP, υ, v, t, Q, rfl, hv⟩
    simp only [PreConfig.map_running] at hP
    obtain ⟨Phat, hPhat, hmap⟩ := Multiset.mem_map.mp hP
    obtain ⟨vh, th, Qh, rfl, hvh, hth, hQh⟩ := Proc.exists_output_of_map hmap
    obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem hPhat
    -- the attacker listening on the channel `c`
    set x : α υ := Classical.arbitrary (α υ) with hxdef
    set L : PreConfig S α Unit :=
      ⟨fun _ => ∅, {Proc.input (fun _ => c.2) x Proc.nil}, 0⟩ with hLdef
    have hLpub : L.Public := by
      refine ⟨fun _ => rfl, fun P hP => ?_, by simp [hLdef]⟩
      rw [hLdef] at hP
      simp only [Multiset.mem_singleton] at hP
      subst hP
      exact ⟨fun _ => hc.pub, trivial⟩
    have hLcl : L.AllClosed := by
      refine ⟨fun P hP => ?_, by simp [hLdef]⟩
      rw [hLdef] at hP
      simp only [Multiset.mem_singleton] at hP
      subst hP
      exact ⟨fun _ => by simp [hc.closed], trivial⟩
    have hcfg : (diag L).comp K
        = ⟨fun i => ∅ ∪ K.names i,
            Proc.input (fun _ => c.2) x Proc.nil ::ₘ (Proc.output vh th Qh ::ₘ rest),
            K.waiting⟩ := by
      have hswap : Proc.output vh th Qh ::ₘ
            Proc.input (fun _ : Bool => c.2) x Proc.nil ::ₘ rest
          = Proc.input (fun _ : Bool => c.2) x Proc.nil ::ₘ Proc.output vh th Qh ::ₘ rest :=
        Multiset.cons_swap _ _ _
      simp [hLdef, PreConfig.comp, diag, PreConfig.map, hrest, hswap]
    have hctrue : Conv E c.2 (vh true) := by
      have := hv ()
      rw [← hvh] at this
      exact Relation.EqvGen.symm _ _ this
    have heq : Val.Eqv E (fun _ : Bool => c.2) vh := by
      rcases Classical.em (Val.Eqv E (fun _ : Bool => c.2) vh) with hcase | hcase
      · exact hcase
      · refine absurd ⟨(diag L).comp K, .refl, ?_⟩ (hnd L hLpub hLcl)
        rw [hcfg]
        exact Diverges.comm ⟨hcase, fun hn => hn true hctrue⟩
    refine ⟨Proc.map (fun _ => false) (Proc.output vh th Qh), ?_, υ, vh.map fun _ => false,
      th.map fun _ => false, Qh.map fun _ => false, rfl, fun _ => ?_⟩
    · simp only [PreConfig.map_running]
      exact Multiset.mem_map_of_mem _ hPhat
    · exact Relation.EqvGen.symm _ _ (heq false)
  step := by
    rintro K₁ K₂ K₁' ⟨K, hsimple, hnd, rfl, rfl⟩ hstep
    obtain ⟨K', hstep', hfst⟩ := hstep.of_map rfl hsimple hnd.not_diverges
    exact ⟨K'.snd, hstep'.map _, K', hstep'.simpleNames hsimple, hnd.transition hstep',
      hfst, rfl⟩
  comp := by
    rintro K₁ K₂ ⟨K, hsimple, hnd, rfl, rfl⟩ L hL hLcl
    refine ⟨(diag L).comp K, fun i j => ?_, fun L' hL' hL'cl hdiv => ?_, ?_, ?_⟩
    · simp [PreConfig.comp, (diag_public hL).names, hsimple i j]
    · refine hnd (L'.comp L) (hL'.comp hL) ⟨?_, ?_⟩ ?_
      · intro P hP
        rcases Multiset.mem_add.mp hP with hmem | hmem
        · exact hL'cl.1 P hmem
        · exact hLcl.1 P hmem
      · intro P hP
        rcases Multiset.mem_add.mp hP with hmem | hmem
        · exact hL'cl.2 P hmem
        · exact hLcl.2 P hmem
      rwa [diag_comp, PreConfig.comp_assoc]
    · simp [PreConfig.comp_map]
    · simp [PreConfig.comp_map]

/-- **`th:equiv_incl`, first inclusion.** -/
theorem DiffEquiv.strongBarbedCong [∀ τ : S.Srt, Nonempty (α τ)]
    {K₁ K₂ : PreConfig S α Unit} (h : DiffEquiv E K₁ K₂) : StrongBarbedCong E K₁ K₂ :=
  isStrongBarbedPrecong_diffEquiv.le_strongBarbedCong h

/-- **`th:equiv_incl`.** `≈sel ⊆ ≈bf ⊆ ≈b ⊆ ≈may`. -/
theorem equiv_incl [∀ τ : S.Srt, Nonempty (α τ)] {K₁ K₂ : PreConfig S α Unit} :
    (DiffEquiv E K₁ K₂ → StrongBarbedCong E K₁ K₂) ∧
      (StrongBarbedCong E K₁ K₂ → BarbedCong E K₁ K₂) ∧
      (BarbedCong E K₁ K₂ → MayEquiv E K₁ K₂) :=
  ⟨DiffEquiv.strongBarbedCong, StrongBarbedCong.barbedCong, BarbedCong.mayEquiv⟩

end Diff

end Barb

end Specification
