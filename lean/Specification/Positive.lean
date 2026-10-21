import Specification.SymbSound

/-!
# Positive configurations and the rule (test-2) (§3.5.1)

A process is *positive* when every test has `0` in its else branch. For such processes the
thesis shows that the rule (test-2) — the only rule that records a *disequality* — is never
needed to exhibit a divergence, so that the constraint systems one has to decide are all
positive. This file sets up the two notions the statement needs: positivity, and the
transition relation `→spos` that omits (test-2).

**The thesis' proof does not work.** It exhibits a simulation `≼` under which a
(test-2) step may be deferred: `𝒥₂` keeps the test `if u = v then P else 0` pending while
`𝒥₁` runs ahead with the disequality. Two things go wrong. Its first step, "`𝒥₁ ↑s` implies
`𝒥₂ ↑s`", is false — a disequality between *double* terms can separate the two projections of
a system when the frame alone cannot, as `Γ = [ded x]` with the constraint
`x ≠ᴱ? diff[c₀,c₁]` already shows. And the simulation is not preserved by (next), which
discards every running process: the pending test is lost, while the disequality stays in
`𝒥₁`'s system for ever, so `𝒥₂` can never produce the matching constraint.

What is true, and what the write-up now proves, is that the choice can be made *once the
divergence is known*: fix the solution `θ` that separates the two projections of the final
system, and then replace each (test-2) step either by nothing — the test simply stays pending
— or by (test-1) on the same test. Which of the two is right is decided by `θ`.
-/

namespace Specification

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## Positive processes -/

/-- A positive process: every test has `0` in its else branch. -/
def Proc.Positive : Proc S α ι → Prop
  | .nil => True
  | .par P Q => P.Positive ∧ Q.Positive
  | .repl P => P.Positive
  | .input _ _ P => P.Positive
  | .output _ _ P => P.Positive
  | .ite _ _ P Q => P.Positive ∧ Q = .nil
  | .new _ P => P.Positive
  | .wait P => P.Positive

/-- A *positive system*: no disequality among its items. This is the input an oracle for
S-equivalence "entre systèmes positifs" is asked about, and the rule (test-2) — the only rule
that appends a disequality — is what stands in the way of it. -/
def PositiveSys (Γ : CSystem S α ι) : Prop :=
  ∀ it ∈ Γ, ∀ (τ : S.Srt) (u v : Val S α ι τ), it ≠ Item.neq u v

theorem positiveSys_nil : PositiveSys ([] : CSystem S α ι) := by
  intro it hit
  exact absurd hit (by simp)

theorem PositiveSys.append {Γ Δ : CSystem S α ι} (hΓ : PositiveSys Γ) (hΔ : PositiveSys Δ) :
    PositiveSys (Γ ++ Δ) := by
  intro it hit
  rcases List.mem_append.mp hit with h | h
  · exact hΓ it h
  · exact hΔ it h

/-- A positive configuration: all its processes are. -/
structure SymbConfig.Positive (J : SymbConfig S α ι) : Prop where
  /-- The running processes are positive. -/
  running : ∀ P ∈ J.config.running, P.Positive
  /-- So are the waiting ones. -/
  waiting : ∀ P ∈ J.config.waiting, P.Positive

section Subst

variable [DecidableEq (Sigma α)]

@[simp] theorem Proc.positive_substVar {υ₀ : S.Srt} (x : α υ₀) (t : Val S α ι υ₀)
    (P : Proc S α ι) : (P.substVar x t).Positive ↔ P.Positive := by
  induction P with
  | nil => simp [Proc.substVar, Proc.Positive]
  | par P Q ihP ihQ => simp [Proc.substVar, Proc.Positive, ihP, ihQ]
  | repl P ih => simpa [Proc.substVar, Proc.Positive] using ih
  | output u v P ih => simpa [Proc.substVar, Proc.Positive] using ih
  | wait P ih => simpa [Proc.substVar, Proc.Positive] using ih
  | input u y P ih =>
    by_cases hy : (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α)
    · simp [Proc.substVar, Proc.Positive, ite_eq_left hy]
    · simpa [Proc.substVar, Proc.Positive, ite_eq_right hy] using ih
  | new y P ih =>
    by_cases hy : (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α)
    · simp [Proc.substVar, Proc.Positive, ite_eq_left hy]
    · simpa [Proc.substVar, Proc.Positive, ite_eq_right hy] using ih
  | ite u v P Q ihP ihQ =>
    by_cases hQ : Q = Proc.nil
    · subst hQ
      simp [Proc.substVar, Proc.Positive, ihP]
    · constructor
      · rintro ⟨-, h⟩
        exact absurd (by cases Q <;> simp_all [Proc.substVar]) hQ
      · rintro ⟨-, h⟩
        exact absurd h hQ

end Subst

/-! ## Rewriting the constraints a run of (test-2) steps leaves

The corrected proof replaces each disequality either by the corresponding equality or by
nothing, according to a predicate `p` that the divergence witness fixes. On systems this is
`csFlip`; on `Sol` it adds, for each flipped item, the equality in place of the disequality,
and drops the condition altogether for the others. -/

section Flip

open Classical in
/-- What one item becomes, once the decision has been taken. -/
noncomputable def flipItem (p : ∀ τ : S.Srt, Val S α ι τ → Val S α ι τ → Prop) :
    Item S α ι → List (Item S α ι)
  | .neq u v => if p _ u v then [Item.eq u v] else []
  | it => [it]

variable {p : CSystem S α ι → ∀ τ : S.Srt, Val S α ι τ → Val S α ι τ → Prop}

/-- What the system becomes: at each disequality the decision is taken with the prefix in
hand, which is what the run has when the rule (test-2) fires. -/
noncomputable def csFlipFrom (p : CSystem S α ι → ∀ τ : S.Srt, Val S α ι τ → Val S α ι τ → Prop)
    (pre : CSystem S α ι) : CSystem S α ι → CSystem S α ι
  | [] => []
  | it :: rest => flipItem (p pre) it ++ csFlipFrom p (pre ++ [it]) rest

/-- The same, from the empty prefix. -/
noncomputable def csFlip (p : CSystem S α ι → ∀ τ : S.Srt, Val S α ι τ → Val S α ι τ → Prop)
    (Γ : CSystem S α ι) : CSystem S α ι := csFlipFrom p [] Γ

@[simp] theorem flipItem_pub {q : ∀ τ : S.Srt, Val S α ι τ → Val S α ι τ → Prop} {τ : S.Srt}
    (w : α τ) (t : Val S α ι τ) : flipItem q (Item.pub w t) = [Item.pub w t] := rfl

@[simp] theorem flipItem_ded {q : ∀ τ : S.Srt, Val S α ι τ → Val S α ι τ → Prop} {τ : S.Srt}
    (x : α τ) : flipItem q (Item.ded x : Item S α ι) = [Item.ded x] := rfl

@[simp] theorem flipItem_eq {q : ∀ τ : S.Srt, Val S α ι τ → Val S α ι τ → Prop} {τ : S.Srt}
    (u v : Val S α ι τ) : flipItem q (Item.eq u v) = [Item.eq u v] := rfl

theorem flipItem_neq_pos {q : ∀ τ : S.Srt, Val S α ι τ → Val S α ι τ → Prop} {τ : S.Srt}
    {u v : Val S α ι τ} (h : q τ u v) : flipItem q (Item.neq u v) = [Item.eq u v] := by
  simp only [flipItem, ite_eq_left (by simpa using h)]

theorem flipItem_neq_neg {q : ∀ τ : S.Srt, Val S α ι τ → Val S α ι τ → Prop} {τ : S.Srt}
    {u v : Val S α ι τ} (h : ¬ q τ u v) : flipItem q (Item.neq u v) = [] := by
  simp only [flipItem, ite_eq_right h]

theorem csFlipFrom_append (pre Γ : CSystem S α ι) (it : Item S α ι) :
    csFlipFrom p pre (Γ ++ [it]) =
      csFlipFrom p pre Γ ++ flipItem (p (pre ++ Γ)) it := by
  induction Γ generalizing pre with
  | nil => simp [csFlipFrom]
  | cons a rest ih =>
    simp only [List.cons_append, csFlipFrom, ih, List.append_assoc, List.nil_append]

@[simp] theorem csFlip_nil : csFlip p ([] : CSystem S α ι) = [] := rfl

@[simp] theorem csFlip_append (Γ : CSystem S α ι) (it : Item S α ι) :
    csFlip p (Γ ++ [it]) = csFlip p Γ ++ flipItem (p Γ) it := by
  simpa [csFlip] using csFlipFrom_append (p := p) [] Γ it

@[simp] theorem csPars_csFlip (Γ : CSystem S α ι) : csPars (csFlip p Γ) = csPars Γ := by
  induction Γ using List.reverseRecOn with
  | nil => rfl
  | append_singleton Γ it ih =>
    cases it with
    | pub w t => simp [csPars_append, ih]
    | ded x => simp [csPars_append, ih]
    | eq u v => simp [csPars_append, ih]
    | neq u v =>
      by_cases hp : p Γ _ u v
      · simp [flipItem_neq_pos hp, csPars_append, ih]
      · simp [flipItem_neq_neg hp, ih]

@[simp] theorem csDed_csFlip (Γ : CSystem S α ι) : csDed (csFlip p Γ) = csDed Γ := by
  induction Γ using List.reverseRecOn with
  | nil => rfl
  | append_singleton Γ it ih =>
    cases it with
    | pub w t => simp [csDed_append, ih]
    | ded x => simp [csDed_append, ih]
    | eq u v => simp [csDed_append, ih]
    | neq u v =>
      by_cases hp : p Γ _ u v
      · simp [flipItem_neq_pos hp, csDed_append, ih]
      · simp [flipItem_neq_neg hp, ih]

@[simp] theorem csBound_csFlip (Γ : CSystem S α ι) : csBound (csFlip p Γ) = csBound Γ := by
  induction Γ using List.reverseRecOn with
  | nil => rfl
  | append_singleton Γ it ih =>
    cases it with
    | pub w t => simp [csBound_append, ih]
    | ded x => simp [csBound_append, ih]
    | eq u v => simp [csBound_append, ih]
    | neq u v =>
      by_cases hp : p Γ _ u v
      · simp [flipItem_neq_pos hp, csBound_append, ih]
      · simp [flipItem_neq_neg hp, ih]

@[simp] theorem fo_csFlip [DecidableEq (Sigma α)] {θ : Subst S α α} (Γ : CSystem S α ι) :
    fo θ (csFlip p Γ) = fo θ Γ := by
  induction Γ using List.reverseRecOn with
  | nil => rfl
  | append_singleton Γ it ih =>
    cases it with
    | pub w t => rw [csFlip_append, flipItem_pub, fo_append_pub, fo_append_pub, ih]
    | ded x => rw [csFlip_append, flipItem_ded, fo_append_ded, fo_append_ded, ih]
    | eq u v => rw [csFlip_append, flipItem_eq, fo_append_eq, fo_append_eq, ih]
    | neq u v =>
      rw [csFlip_append, fo_append_neq]
      by_cases hp : p Γ _ u v
      · rw [flipItem_neq_pos hp, fo_append_eq, ih]
      · rw [flipItem_neq_neg hp]
        simpa using ih

/-! ### The conditions the flipped system imposes -/

/-- What the predicate asks of one item, read at the prefix it sits after. -/
def NeqItem (P : CSystem S α ι → ∀ τ : S.Srt, Val S α ι τ → Val S α ι τ → Prop)
    (pre : CSystem S α ι) : Item S α ι → Prop
  | .neq u v => P pre _ u v
  | _ => True

/-- Every disequality of the system, read at its own prefix, satisfies `P`. -/
def NeqFrom (P : CSystem S α ι → ∀ τ : S.Srt, Val S α ι τ → Val S α ι τ → Prop)
    (pre : CSystem S α ι) : CSystem S α ι → Prop
  | [] => True
  | it :: rest => NeqItem P pre it ∧ NeqFrom P (pre ++ [it]) rest

/-- The same, from the empty prefix. -/
def NeqAll (P : CSystem S α ι → ∀ τ : S.Srt, Val S α ι τ → Val S α ι τ → Prop)
    (Γ : CSystem S α ι) : Prop := NeqFrom P [] Γ

theorem NeqFrom_append {P : CSystem S α ι → ∀ τ : S.Srt, Val S α ι τ → Val S α ι τ → Prop}
    (pre Γ : CSystem S α ι) (it : Item S α ι) :
    NeqFrom P pre (Γ ++ [it]) ↔ NeqFrom P pre Γ ∧ NeqItem P (pre ++ Γ) it := by
  induction Γ generalizing pre with
  | nil => simp [NeqFrom]
  | cons a rest ih =>
    simp only [List.cons_append, NeqFrom, ih, List.append_assoc, List.nil_append, and_assoc]

@[simp] theorem NeqAll_append
    {P : CSystem S α ι → ∀ τ : S.Srt, Val S α ι τ → Val S α ι τ → Prop}
    (Γ : CSystem S α ι) (it : Item S α ι) :
    NeqAll P (Γ ++ [it]) ↔ NeqAll P Γ ∧ NeqItem P Γ it := by
  simpa [NeqAll] using NeqFrom_append (P := P) [] Γ it

@[simp] theorem NeqAll_nil
    {P : CSystem S α ι → ∀ τ : S.Srt, Val S α ι τ → Val S α ι τ → Prop} :
    NeqAll P ([] : CSystem S α ι) := trivial

theorem NeqAll_and {P Q R : CSystem S α ι → ∀ τ : S.Srt, Val S α ι τ → Val S α ι τ → Prop}
    (h : ∀ Δ (τ : S.Srt) (u v : Val S α ι τ), P Δ τ u v → Q Δ τ u v → R Δ τ u v)
    {Γ : CSystem S α ι} :
    NeqAll P Γ → NeqAll Q Γ → NeqAll R Γ := by
  induction Γ using List.reverseRecOn with
  | nil => exact fun _ _ => trivial
  | append_singleton Γ it ih =>
    simp only [NeqAll_append]
    rintro ⟨hP, hPit⟩ ⟨hQ, hQit⟩
    refine ⟨ih hP hQ, ?_⟩
    cases it with
    | neq u v => exact h Γ _ u v hPit hQit
    | _ => trivial

end Flip

section FlipSol

variable [Kinds S] [DecidableEq (Sigma α)] {E : Rules S α} {θ : Subst S α α}
  {p : CSystem S α ι → ∀ τ : S.Srt, Val S α ι τ → Val S α ι τ → Prop}

/-- The rewriting leaves the parameters and the first-order solution alone, so an item asks
the same of a solution before and after. -/
theorem itemOk_csFlip (Γ : CSystem S α ι) (it : Item S α ι) :
    ItemOk E θ (csFlip p Γ) it ↔ ItemOk E θ Γ it :=
  ItemOk_congr (fo_csFlip Γ) (csPars_csFlip Γ) it

/-- Dropping every disequality keeps the solutions: this is the system the run that omits
all the (test-2) steps builds. -/
theorem Sol.csFlipFalse {Γ : CSystem S α ι} (h : Sol E Γ θ) :
    Sol E (csFlip (fun _ _ _ _ => False) Γ) θ := by
  induction Γ using List.reverseRecOn with
  | nil => simp
  | append_singleton Γ it ih =>
    obtain ⟨hΓ, hit⟩ := Sol_snoc.mp h
    cases it with
    | pub w t =>
      rw [csFlip_append, flipItem_pub, Sol_snoc]
      exact ⟨ih hΓ, (itemOk_csFlip Γ _).mpr hit⟩
    | ded x =>
      rw [csFlip_append, flipItem_ded, Sol_snoc]
      exact ⟨ih hΓ, (itemOk_csFlip Γ _).mpr hit⟩
    | eq u v =>
      rw [csFlip_append, flipItem_eq, Sol_snoc]
      exact ⟨ih hΓ, (itemOk_csFlip Γ _).mpr hit⟩
    | neq u v =>
      rw [csFlip_append, flipItem_neq_neg (by simp)]
      simpa using ih hΓ

/-- Once the disequalities are gone, keeping some of them as equalities costs exactly those
equalities, each read at its own prefix. -/
theorem Sol_csFlip_iff {Γ : CSystem S α ι}
    (hF : Sol E (csFlip (fun _ _ _ _ => False) Γ) θ) :
    Sol E (csFlip p Γ) θ ↔
      NeqAll (fun Δ τ u v => p Δ τ u v →
        Val.Eqv E (Val.isubst (fo θ Δ) u) (Val.isubst (fo θ Δ) v)) Γ := by
  induction Γ using List.reverseRecOn with
  | nil => simp
  | append_singleton Γ it ih =>
    have hFΓ : Sol E (csFlip (fun _ _ _ _ => False) Γ) θ := by
      cases it with
      | pub w t => exact (Sol_snoc.mp (by rwa [csFlip_append, flipItem_pub] at hF)).1
      | ded x => exact (Sol_snoc.mp (by rwa [csFlip_append, flipItem_ded] at hF)).1
      | eq u v => exact (Sol_snoc.mp (by rwa [csFlip_append, flipItem_eq] at hF)).1
      | neq u v => rwa [csFlip_append, flipItem_neq_neg (by simp), List.append_nil] at hF
    cases it with
    | pub w t =>
      rw [csFlip_append, flipItem_pub, Sol_snoc, NeqAll_append, ih hFΓ]
      simp [NeqItem, ItemOk]
    | ded x =>
      rw [csFlip_append, flipItem_ded, Sol_snoc, NeqAll_append, ih hFΓ]
      have hx : ItemOk E θ (csFlip p Γ) (Item.ded x) := by
        rw [itemOk_csFlip, ← itemOk_csFlip (p := fun _ _ _ _ => False)]
        exact (Sol_snoc.mp (by rwa [csFlip_append, flipItem_ded] at hF)).2
      simp [NeqItem, hx]
    | eq u v =>
      rw [csFlip_append, flipItem_eq, Sol_snoc, NeqAll_append, ih hFΓ]
      have hx : ItemOk E θ (csFlip p Γ) (Item.eq u v) := by
        rw [itemOk_csFlip, ← itemOk_csFlip (p := fun _ _ _ _ => False)]
        exact (Sol_snoc.mp (by rwa [csFlip_append, flipItem_eq] at hF)).2
      simp [NeqItem, hx]
    | neq u v =>
      rw [NeqAll_append]
      by_cases hp : p Γ _ u v
      · rw [csFlip_append, flipItem_neq_pos hp, Sol_snoc, ih hFΓ, ItemOk, fo_csFlip]
        simp [NeqItem, hp]
      · rw [csFlip_append, flipItem_neq_neg hp, List.append_nil, ih hFΓ]
        simp [NeqItem, hp]

/-! ### The same, projection by projection -/

theorem itemOk_proj_csFlip (i : ι) (Γ : CSystem S α ι) (it : Item S α Unit) :
    ItemOk E θ (csProj i (csFlip p Γ)) it ↔ ItemOk E θ (csProj i Γ) it :=
  ItemOk_congr (by rw [← fo_map, ← fo_map, fo_csFlip])
    (by rw [csPars_csMap, csPars_csMap, csPars_csFlip]) it

/-- What a projection of the system asks, over and above the system with every disequality
dropped: exactly that each disequality holds in that component. -/
theorem Sol_proj_iff_csFlipFalse (i : ι) {Γ : CSystem S α ι} :
    Sol E (csProj i Γ) θ ↔ Sol E (csProj i (csFlip (fun _ _ _ _ => False) Γ)) θ ∧
      NeqAll (fun Δ _ u v =>
        ¬ Conv E (Val.isubst (fo θ Δ) u i) (Val.isubst (fo θ Δ) v i)) Γ := by
  induction Γ using List.reverseRecOn with
  | nil => simp
  | append_singleton Γ it ih =>
    cases it with
    | pub w t =>
      simp only [csProj, csMap_append, csMap_singleton, csFlip_append, flipItem_pub, Sol_snoc,
        NeqAll_append, ih, Item.map, NeqItem,
        itemOk_proj_csFlip (p := fun _ _ _ _ => False)]
      tauto
    | ded x =>
      simp only [csProj, csMap_append, csMap_singleton, csFlip_append, flipItem_ded, Sol_snoc,
        NeqAll_append, ih, Item.map, NeqItem,
        itemOk_proj_csFlip (p := fun _ _ _ _ => False)]
      tauto
    | eq u v =>
      simp only [csProj, csMap_append, csMap_singleton, csFlip_append, flipItem_eq, Sol_snoc,
        NeqAll_append, ih, Item.map, NeqItem,
        itemOk_proj_csFlip (p := fun _ _ _ _ => False)]
      tauto
    | neq u v =>
      rw [csProj, csMap_append, csMap_singleton, Sol_snoc, ih, csFlip_append,
        flipItem_neq_neg (by simp), List.append_nil, NeqAll_append, Item.map,
        itemOk_neq_proj]
      simp [NeqItem, and_assoc]

theorem Sol_proj_csFlipFalse (i : ι) {Γ : CSystem S α ι} (h : Sol E (csProj i Γ) θ) :
    Sol E (csProj i (csFlip (fun _ _ _ _ => False) Γ)) θ :=
  ((Sol_proj_iff_csFlipFalse i).mp h).1

/-- And what a projection of the flipped system asks: the flipped equalities, in that
component. -/
theorem Sol_proj_csFlip_iff (i : ι) {Γ : CSystem S α ι}
    (hF : Sol E (csProj i (csFlip (fun _ _ _ _ => False) Γ)) θ) :
    Sol E (csProj i (csFlip p Γ)) θ ↔
      NeqAll (fun Δ τ u v => p Δ τ u v →
        Conv E (Val.isubst (fo θ Δ) u i) (Val.isubst (fo θ Δ) v i)) Γ := by
  induction Γ using List.reverseRecOn with
  | nil => simp
  | append_singleton Γ it ih =>
    have hFΓ : Sol E (csProj i (csFlip (fun _ _ _ _ => False) Γ)) θ := by
      cases it with
      | pub w t =>
        exact (Sol_snoc.mp (by
          rwa [csFlip_append, flipItem_pub, csProj, csMap_append, csMap_singleton] at hF)).1
      | ded x =>
        exact (Sol_snoc.mp (by
          rwa [csFlip_append, flipItem_ded, csProj, csMap_append, csMap_singleton] at hF)).1
      | eq u v =>
        exact (Sol_snoc.mp (by
          rwa [csFlip_append, flipItem_eq, csProj, csMap_append, csMap_singleton] at hF)).1
      | neq u v =>
        rwa [csFlip_append, flipItem_neq_neg (by simp), List.append_nil] at hF
    have hitF : ∀ it' : Item S α Unit, ItemOk E θ (csProj i (csFlip p Γ)) it' ↔
        ItemOk E θ (csProj i (csFlip (fun _ _ _ _ => False) Γ)) it' := fun it' =>
      (itemOk_proj_csFlip i Γ it').trans (itemOk_proj_csFlip i Γ it').symm
    cases it with
    | pub w t =>
      rw [csFlip_append, flipItem_pub, csProj, csMap_append, csMap_singleton, Sol_snoc,
        ih hFΓ, NeqAll_append]
      simp [NeqItem, ItemOk, Item.map]
    | ded x =>
      rw [csFlip_append, flipItem_ded, csProj, csMap_append, csMap_singleton, Sol_snoc,
        ih hFΓ, NeqAll_append]
      have hx : ItemOk E θ (csProj i (csFlip p Γ)) (Item.ded x) := (hitF _).mpr
        (Sol_snoc.mp (by
          rwa [csFlip_append, flipItem_ded, csProj, csMap_append, csMap_singleton] at hF)).2
      simp [NeqItem, hx, Item.map]
    | eq u v =>
      rw [csFlip_append, flipItem_eq, csProj, csMap_append, csMap_singleton, Sol_snoc,
        ih hFΓ, NeqAll_append]
      have hx : ItemOk E θ (csProj i (csFlip p Γ)) (Item.eq (Val.map (fun _ => i) u)
          (Val.map (fun _ => i) v)) := (hitF _).mpr
        (Sol_snoc.mp (by
          rwa [csFlip_append, flipItem_eq, csProj, csMap_append, csMap_singleton] at hF)).2
      simp [NeqItem, hx, Item.map]
    | neq u v =>
      rw [NeqAll_append]
      by_cases hp : p Γ _ u v
      · have hfo : fo θ (csProj i (csFlip p Γ)) = fo θ (csProj i Γ) := by
          rw [← fo_map, ← fo_map, fo_csFlip]
        rw [csFlip_append, flipItem_neq_pos hp, csProj, csMap_append, csMap_singleton,
          Sol_snoc, ih hFΓ, Item.map, itemOk_eq_proj' (Γ := Γ) i u v hfo]
        simp [NeqItem, hp]
      · rw [csFlip_append, flipItem_neq_neg hp, List.append_nil, ih hFΓ]
        simp [NeqItem, hp]

end FlipSol

/-! ## The choice the corrected proof makes -/

theorem NeqAll_of_forall {P : CSystem S α ι → ∀ τ : S.Srt, Val S α ι τ → Val S α ι τ → Prop}
    (h : ∀ Δ (τ : S.Srt) (u v : Val S α ι τ), P Δ τ u v) (Γ : CSystem S α ι) : NeqAll P Γ := by
  induction Γ using List.reverseRecOn with
  | nil => trivial
  | append_singleton Γ it ih =>
    refine NeqAll_append Γ it |>.mpr ⟨ih, ?_⟩
    cases it with
    | neq u v => exact h Γ _ u v
    | _ => trivial

section Choice

variable [Kinds S] [DecidableEq (Sigma α)] [∀ τ : S.Srt, Infinite (α τ)] {E : Rules S α}
  {θ : Subst S α α}

/-- S-equivalence with the recipe conditions factored out: they hold on both sides or on
neither, so a failure is a failure of the other two conjuncts. -/
theorem not_sEquiv_of_ne {Γ : CSystem S α Bool} {τ₀ : S.Srt} {M N : Term S α τ₀}
    (hM : Recipe Γ M) (hN : Recipe Γ N)
    (h : ¬ ((Sol E (csProj true Γ) θ ∧
          Conv E (dsubst (fo θ Γ) M true) (dsubst (fo θ Γ) N true)) ↔
        (Sol E (csProj false Γ) θ ∧
          Conv E (dsubst (fo θ Γ) M false) (dsubst (fo θ Γ) N false)))) :
    ¬ SEquiv E (csFst Γ) (csSnd Γ) := by
  intro hSe
  have key := SEquiv_iff.mp hSe τ₀ M N θ
  simp only [Recipe_csProj, csFst, csSnd, ← fo_map, dsubst_mapSubst, eqv_proj_iff] at key
  refine h ⟨fun hx => ?_, fun hx => ?_⟩
  · have := key.mp ⟨hx.1, hM, hN, hx.2⟩
    exact ⟨this.1, this.2.2.2⟩
  · have := key.mpr ⟨hx.1, hM, hN, hx.2⟩
    exact ⟨this.1, this.2.2.2⟩

/-- And conversely, what the failure of S-equivalence gives. -/
theorem exists_ne_of_not_sEquiv {Γ : CSystem S α Bool}
    (hdiv : ¬ SEquiv E (csFst Γ) (csSnd Γ)) :
    ∃ (τ₀ : S.Srt) (M N : Term S α τ₀) (θ : Subst S α α), Recipe Γ M ∧ Recipe Γ N ∧
      ¬ ((Sol E (csProj true Γ) θ ∧
            Conv E (dsubst (fo θ Γ) M true) (dsubst (fo θ Γ) N true)) ↔
          (Sol E (csProj false Γ) θ ∧
            Conv E (dsubst (fo θ Γ) M false) (dsubst (fo θ Γ) N false))) := by
  rw [SEquiv_iff] at hdiv
  obtain ⟨τ₀, hτ⟩ := Classical.not_forall.mp hdiv
  obtain ⟨M, hM'⟩ := Classical.not_forall.mp hτ
  obtain ⟨N, hN'⟩ := Classical.not_forall.mp hM'
  obtain ⟨θ', hne⟩ := Classical.not_forall.mp hN'
  simp only [Recipe_csProj, csFst, csSnd, ← fo_map, dsubst_mapSubst, eqv_proj_iff] at hne
  have hRM : Recipe Γ M := by
    by_contra hc
    exact hne ⟨fun hx => absurd hx.2.1 hc, fun hx => absurd hx.2.1 hc⟩
  have hRN : Recipe Γ N := by
    by_contra hc
    exact hne ⟨fun hx => absurd hx.2.2.1 hc, fun hx => absurd hx.2.2.1 hc⟩
  refine ⟨τ₀, M, N, θ', hRM, hRN, fun hiff => hne ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have := hiff.mp ⟨hx.1, hx.2.2.2⟩
    exact ⟨this.1, hRM, hRN, this.2⟩
  · have := hiff.mpr ⟨hx.1, hx.2.2.2⟩
    exact ⟨this.1, hRM, hRN, this.2⟩

/-- **The choice the corrected proof of `th:dec_sem_symb`(2) makes.** If the two projections of a
system are not S-equivalent, then neither are those of a system obtained by turning each of its
disequalities either into the corresponding equality or into nothing — and the predicate that
decides which is read off the solution that separates the two projections. -/
theorem exists_csFlip_not_sEquiv {Γ : CSystem S α Bool}
    (hdiv : ¬ SEquiv E (csFst Γ) (csSnd Γ)) :
    ∃ p, ¬ SEquiv E (csFst (csFlip p Γ)) (csSnd (csFlip p Γ)) := by
  obtain ⟨τ₀, M, N, θ, hM, hN, hne⟩ := exists_ne_of_not_sEquiv hdiv
  set C : Bool → Prop :=
    fun i => Conv E (dsubst (fo θ Γ) M i) (dsubst (fo θ Γ) N i) with hC
  set pF : CSystem S α Bool → ∀ τ : S.Srt, Val S α Bool τ → Val S α Bool τ → Prop :=
    fun _ _ _ _ => False with hpF
  have hMf : ∀ p, Recipe (csFlip p Γ) M := fun p => by
    rw [Recipe, csPars_csFlip]; exact hM
  have hNf : ∀ p, Recipe (csFlip p Γ) N := fun p => by
    rw [Recipe, csPars_csFlip]; exact hN
  -- a uniform way to conclude, from a component that is solved and one that is not
  have concl : ∀ (p : CSystem S α Bool → ∀ τ : S.Srt, Val S α Bool τ → Val S α Bool τ → Prop)
      (i j : Bool), i ≠ j → (Sol E (csProj i (csFlip p Γ)) θ ∧ C i) →
      ¬ (Sol E (csProj j (csFlip p Γ)) θ ∧ C j) →
      ∃ q, ¬ SEquiv E (csFst (csFlip q Γ)) (csSnd (csFlip q Γ)) := by
    intro p i j hij hi hj
    refine ⟨p, not_sEquiv_of_ne (θ := θ) (hMf p) (hNf p) ?_⟩
    simp only [fo_csFlip]
    cases i <;> cases j <;> simp_all
  -- the component in which the separating solution works
  have main : ∀ i j : Bool, i ≠ j → (Sol E (csProj i Γ) θ ∧ C i) →
      ¬ (Sol E (csProj j Γ) θ ∧ C j) →
      ∃ q, ¬ SEquiv E (csFst (csFlip q Γ)) (csSnd (csFlip q Γ)) := by
    rintro i j hij ⟨hSoli, hCi⟩ hnj
    have hFi : Sol E (csProj i (csFlip pF Γ)) θ := Sol_proj_csFlipFalse i hSoli
    by_cases hCj : C j
    · have hnSolj : ¬ Sol E (csProj j Γ) θ := fun h => hnj ⟨h, hCj⟩
      by_cases hFj : Sol E (csProj j (csFlip pF Γ)) θ
      · -- keep as equalities the disequalities that hold in the other component
        set q : CSystem S α Bool → ∀ τ : S.Srt, Val S α Bool τ → Val S α Bool τ → Prop :=
          fun Δ _ u v => Conv E (Val.isubst (fo θ Δ) u j) (Val.isubst (fo θ Δ) v j) with hq
        refine concl q j i hij.symm ⟨?_, hCj⟩ ?_
        · exact (Sol_proj_csFlip_iff j hFj).mpr (NeqAll_of_forall (fun _ _ _ _ h => h) Γ)
        · rintro ⟨hcon, -⟩
          have h1 := (Sol_proj_csFlip_iff i hFi).mp hcon
          have h2 := ((Sol_proj_iff_csFlipFalse i).mp hSoli).2
          have h3 : NeqAll (fun Δ (_ : S.Srt) u v =>
              ¬ Conv E (Val.isubst (fo θ Δ) u j) (Val.isubst (fo θ Δ) v j)) Γ :=
            NeqAll_and (fun _ _ _ _ hA hB hc => hB (hA hc)) h1 h2
          exact hnSolj ((Sol_proj_iff_csFlipFalse j).mpr ⟨hFj, h3⟩)
      · exact concl pF i j hij ⟨hFi, hCi⟩ fun h => hFj h.1
    · exact concl pF i j hij ⟨hFi, hCi⟩ fun h => hCj h.2
  by_cases hAt : Sol E (csProj true Γ) θ ∧ C true
  · exact main true false (by simp) hAt fun hB => hne ⟨fun _ => hB, fun _ => hAt⟩
  · have hB : Sol E (csProj false Γ) θ ∧ C false := by
      by_contra hc
      exact hne ⟨fun hx => absurd hx hAt, fun hx => absurd hx hc⟩
    exact main false true (by simp) hB hAt

end Choice
/-! ## Replaying a run without (test-2)

The modified run keeps the processes of the original one, with two differences: where the
original took an else branch and holds a `0`, the modified run either still holds the test, or
holds the branch that (test-1) started. Neither ever takes part in a transition of the
original run, so the running multisets agree up to junk on both sides, `0`s on the left. -/

section Replay

/-- The running processes agree up to junk, all of it `0` on the left. -/
def RunSim (Pj Pk : Multiset (Proc S α ι)) : Prop :=
  ∃ Core Jj Kj, Pj = Core + Jj ∧ Pk = Core + Kj ∧ ∀ P ∈ Jj, P = Proc.nil

theorem RunSim.refl (P : Multiset (Proc S α ι)) : RunSim P P :=
  ⟨P, 0, 0, by simp, by simp, by simp⟩

theorem RunSim.cons {Pj Pk : Multiset (Proc S α ι)} (X : Proc S α ι) (h : RunSim Pj Pk) :
    RunSim (X ::ₘ Pj) (X ::ₘ Pk) := by
  obtain ⟨Core, Jj, Kj, hj, hk, hnil⟩ := h
  exact ⟨X ::ₘ Core, Jj, Kj, by rw [hj]; simp [Multiset.cons_add], by
    rw [hk]; simp [Multiset.cons_add], hnil⟩

theorem RunSim.junk_left {Pj Pk : Multiset (Proc S α ι)} (h : RunSim Pj Pk) :
    RunSim (Proc.nil ::ₘ Pj) Pk := by
  obtain ⟨Core, Jj, Kj, hj, hk, hnil⟩ := h
  refine ⟨Core, Proc.nil ::ₘ Jj, Kj, by rw [hj]; simp [Multiset.add_cons], hk, ?_⟩
  intro P hP
  rcases Multiset.mem_cons.mp hP with rfl | hP
  · rfl
  · exact hnil P hP

theorem RunSim.junk_right {Pj Pk : Multiset (Proc S α ι)} (X : Proc S α ι)
    (h : RunSim Pj Pk) : RunSim Pj (X ::ₘ Pk) := by
  obtain ⟨Core, Jj, Kj, hj, hk, hnil⟩ := h
  exact ⟨Core, Jj, X ::ₘ Kj, hj, by rw [hk]; simp [Multiset.add_cons], hnil⟩

/-- A process the original run acts on, other than `0`, is one the modified run has too. -/
theorem RunSim.cons_inv {X : Proc S α ι} {rest Pk : Multiset (Proc S α ι)}
    (h : RunSim (X ::ₘ rest) Pk) (hX : X ≠ Proc.nil) :
    ∃ Pk', Pk = X ::ₘ Pk' ∧ RunSim rest Pk' := by
  obtain ⟨Core, Jj, Kj, hj, hk, hnil⟩ := h
  have hXmem : X ∈ Core := by
    have : X ∈ Core + Jj := by rw [← hj]; exact Multiset.mem_cons_self _ _
    rcases Multiset.mem_add.mp this with h | h
    · exact h
    · exact absurd (hnil X h) hX
  obtain ⟨Core', rfl⟩ := Multiset.exists_cons_of_mem hXmem
  rw [Multiset.cons_add, Multiset.cons_inj_right] at hj
  exact ⟨Core' + Kj, by rw [hk, Multiset.cons_add], ⟨Core', Jj, Kj, hj, rfl, hnil⟩⟩

/-- A `0` the original run consumes was either junk, or one the modified run has too. -/
theorem RunSim.nil_inv {rest Pk : Multiset (Proc S α ι)}
    (h : RunSim (Proc.nil ::ₘ rest) Pk) :
    RunSim rest Pk ∨ ∃ Pk', Pk = Proc.nil ::ₘ Pk' ∧ RunSim rest Pk' := by
  obtain ⟨Core, Jj, Kj, hj, hk, hnil⟩ := h
  by_cases hmem : Proc.nil ∈ Core
  · obtain ⟨Core', rfl⟩ := Multiset.exists_cons_of_mem hmem
    rw [Multiset.cons_add, Multiset.cons_inj_right] at hj
    exact Or.inr ⟨Core' + Kj, by rw [hk, Multiset.cons_add],
      ⟨Core', Jj, Kj, hj, rfl, hnil⟩⟩
  · have hJj : Proc.nil ∈ Jj := by
      have : Proc.nil ∈ Core + Jj := by rw [← hj]; exact Multiset.mem_cons_self _ _
      rcases Multiset.mem_add.mp this with h | h
      · exact absurd h hmem
      · exact h
    obtain ⟨Jj', rfl⟩ := Multiset.exists_cons_of_mem hJj
    rw [Multiset.add_cons, Multiset.cons_inj_right] at hj
    exact Or.inl ⟨Core, Jj', Kj, hj, hk, fun P hP => hnil P (Multiset.mem_cons_of_mem hP)⟩

/-- The systems: the modified run appends the rewriting of what the original run appends. -/
def SimSys (p : CSystem S α ι → ∀ τ : S.Srt, Val S α ι τ → Val S α ι τ → Prop)
    (Γ₀ Γ Δ : CSystem S α ι) : Prop :=
  ∃ D, Γ = Γ₀ ++ D ∧ Δ = Γ₀ ++ csFlipFrom p Γ₀ D

theorem SimSys.refl (p : CSystem S α ι → ∀ τ : S.Srt, Val S α ι τ → Val S α ι τ → Prop)
    (Γ₀ : CSystem S α ι) : SimSys p Γ₀ Γ₀ Γ₀ :=
  ⟨[], by simp, by simp [csFlipFrom]⟩

theorem SimSys.append {p : CSystem S α ι → ∀ τ : S.Srt, Val S α ι τ → Val S α ι τ → Prop}
    {Γ₀ Γ Δ : CSystem S α ι} (h : SimSys p Γ₀ Γ Δ) (it : Item S α ι) :
    SimSys p Γ₀ (Γ ++ [it]) (Δ ++ flipItem (p Γ) it) := by
  obtain ⟨D, rfl, rfl⟩ := h
  exact ⟨D ++ [it], by simp, by rw [csFlipFrom_append]; simp⟩

theorem SimSys.same {p : CSystem S α ι → ∀ τ : S.Srt, Val S α ι τ → Val S α ι τ → Prop}
    {Γ₀ Γ Δ : CSystem S α ι} (h : SimSys p Γ₀ Γ Δ) {τ : S.Srt} (u v : Val S α ι τ) :
    SimSys p Γ₀ (Γ ++ [Item.eq u v]) (Δ ++ [Item.eq u v]) := by
  simpa using h.append (Item.eq u v)

end Replay

end Specification
