import Procedure.Equations
import Specification.Access

/-!
# Initial systems: chapter 3's semantics is chapter 4's

An *initial* extended constraint system is `Φ₀; ∅; 𝒞₀; ∅; {}` with chapter 3's regularity
conditions — that is, an intruder constraint system of chapter 3, read through `ofCSystem`. This
file proves that the reading is faithful *semantically*: the solutions chapter 3 gives such a
system (`Runs`, `Sol`) are exactly the solutions Definition 4.3 gives it.

That is the theorem the whole encoding rests on, and three later pieces need it: Lemma 4.11 and
Proposition 4.12 are stated for initial systems, Proposition 4.5(2) compares a resolved system with
an initial one, and §4.6 composes the procedure with chapter 3's reduction.

The crux is that the two chapters read a deduction constraint differently. Chapter 3 *defines* the
value of `x` in `X ⊩ x` as the value of the recipe `θ X` in the frame (`fo`), while Definition 4.3
*requires* `Xλ ⊩_{Φλ} xλ`. They agree because, over a frame, deducibility is evaluation
(`xDed_xEval`, `xDed_eq_xEval`).
-/

namespace Specification

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## Two facts about chapter 3's systems that chapter 3 did not need -/

section WF

variable [DecidableEq (Sigma α)] {θ : Subst S α α}

/-- In a well-formed system the variables a prefix binds are not bound again. -/
theorem SysWF.bound_disjoint {Γ : CSystem S α ι} : ∀ {Δ : CSystem S α ι}, SysWF (Γ ++ Δ) →
    ∀ p ∈ csBound Γ, p ∉ csBound Δ := by
  intro Δ
  induction Δ using List.reverseRecOn with
  | nil => intro _ p _; simp
  | append_singleton Δ it ih =>
    intro hwf p hp
    rw [← List.append_assoc] at hwf
    obtain ⟨hwf', hb, -⟩ := hwf.snoc_inv
    have h₁ : p ∉ csBound Δ := ih hwf' p hp
    have h₂ : p ∉ csBound [it] := by
      intro hc
      obtain ⟨it', hit', hbd⟩ := List.mem_map.mp hc
      rw [List.mem_singleton.mp hit'] at hbd
      exact hb _ hbd (csBound_mono hp)
    rw [csBound_append]
    exact fun hc => hc.elim h₁ h₂

/-- A prefix of a well-formed system is well formed. -/
theorem SysWF.prefix {Γ : CSystem S α ι} : ∀ {Δ : CSystem S α ι}, SysWF (Γ ++ Δ) → SysWF Γ := by
  intro Δ
  induction Δ using List.reverseRecOn with
  | nil => intro h; simpa using h
  | append_singleton Δ it ih =>
    intro h
    rw [← List.append_assoc] at h
    exact ih h.snoc_inv.1

/-- And an item of a well-formed system mentions only variables the items before it deduce. -/
theorem SysWF.varSet_prefix {Γ Δ : CSystem S α ι} {it : Item S α ι}
    (hwf : SysWF (Γ ++ it :: Δ)) : Item.varSet it ⊆ csDed Γ := by
  have h : SysWF (Γ ++ [it]) := SysWF.prefix (Δ := Δ) (by
    rw [List.append_assoc, List.singleton_append]
    exact hwf)
  exact h.snoc_inv.2.2

/-- So the value of what a prefix mentions does not change when the system grows. -/
theorem SysWF.isubst_append {Γ Δ : CSystem S α ι} (hwf : SysWF (Γ ++ Δ)) {τ : S.Srt}
    {t : Val S α ι τ} (ht : Val.vars t ⊆ csDed Γ) :
    Val.isubst (fo θ (Γ ++ Δ)) t = Val.isubst (fo θ Γ) t :=
  isubst_append_of_not_mem fun p hp => hwf.bound_disjoint p (csDed_subset_csBound Γ (ht hp))

/-- Nor does the value of a variable it binds. -/
theorem SysWF.fo_append {Γ Δ : CSystem S α ι} (hwf : SysWF (Γ ++ Δ)) {τ : S.Srt} {x : α τ}
    (hx : (⟨τ, x⟩ : Sigma α) ∈ csBound Γ) : fo θ (Γ ++ Δ) τ x = fo θ Γ τ x :=
  fo_append_of_not_mem (hwf.bound_disjoint _ hx)

/-- Nor the value of a recipe legal at that point. -/
theorem SysWF.dsubst_append [Kinds S] {Γ Δ : CSystem S α ι} (hwf : SysWF (Γ ++ Δ)) {τ : S.Srt}
    {M : Term S α τ} (hM : Recipe Γ M) : dsubst (fo θ (Γ ++ Δ)) M = dsubst (fo θ Γ) M :=
  funext fun i => subst_congr_of_vars fun _ _ hy =>
    congrFun (hwf.fo_append (csPars_subset_csBound Γ (hM.2 hy))) i

end WF

end Specification

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## The frame of an initial system -/

section Frame

variable {Γ : CSystem S α ι}

/-- Only a `pub` item of chapter 3 becomes a `pub` item here. -/
theorem mem_ofCSystem_pub {τ : S.Srt} {w : α τ} {t : Val S α ι τ}
    (h : XItem.pub w t ∈ ofCSystem Γ) : Item.pub w t ∈ Γ := by
  obtain ⟨it, hit, heq⟩ := List.mem_map.mp h
  cases it with
  | pub w' t' =>
    rw [ofItem] at heq
    simp only [XItem.pub.injEq] at heq
    obtain ⟨rfl, h2, h3⟩ := heq
    rw [eq_of_heq h2, eq_of_heq h3] at hit
    exact hit
  | _ => exact absurd heq (by simp [ofItem])

/-- An initial system offers no derived environment rule. -/
theorem xNoKnow_ofCSystem (Γ : CSystem S α ι) : XNoKnow (ofCSystem Γ) := by
  intro τ M t h
  obtain ⟨it, hit, heq⟩ := List.mem_map.mp h
  cases it <;> exact absurd heq (by simp [ofItem])

variable [DecidableEq (Sigma α)] {θ : Subst S α α}

/-- **The frame of the embedded system is chapter 3's first-order solution on the parameters.** -/
theorem xFrame_ofCSystem (hwf : SysWF Γ) {τ : S.Srt} {w : α τ} (h : (⟨τ, w⟩ : Sigma α) ∈ csPars Γ) :
    xFrame (ofCSystem Γ) (fo θ Γ) τ w = fo θ Γ τ w := by
  obtain ⟨t, hmem⟩ := mem_xPars_iff.mp (by rw [xPars_ofCSystem]; exact h)
  obtain ⟨t', hmem', heq⟩ := xFrame_pub_mem (lv := fo θ Γ) hmem
  rw [heq, ← hwf.fo_pub (mem_ofCSystem_pub hmem')]

/-- Hence a recipe evaluates in it as it does in chapter 3. -/
theorem xEval_ofCSystem [Kinds S] (hwf : SysWF Γ) {τ : S.Srt} {M : Term S α τ}
    (hM : Recipe Γ M) : xEval (ofCSystem Γ) (fo θ Γ) M = dsubst (fo θ Γ) M :=
  funext fun i => subst_congr_of_vars fun _ _ hy =>
    congrFun (xFrame_ofCSystem hwf (hM.2 hy)) i

end Frame

/-! ## Every solution of chapter 3 is a solution of the extended system -/

section Sound

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {θ : Subst S α α}

/-- Chapter 3's condition on an item gives Definition 4.3's, in the embedded system. -/
theorem xItemOk_ofItem {Γ₀ Γ Δ : CSystem S α ι} {it : Item S α ι} (hdec : Γ₀ = Γ ++ it :: Δ)
    (hwf : SysWF Γ₀) (hok : ItemOk E θ Γ it) :
    XItemOk E R false θ (fo θ Γ₀) (ofCSystem Γ₀) (ofCSystem Γ) (ofItem it) := by
  have hassoc : Γ₀ = (Γ ++ [it]) ++ Δ := by rw [hdec, List.append_assoc, List.singleton_append]
  cases it with
  | pub w t => exact trivial
  | @ded τ x =>
    have hrec : Recipe Γ (θ τ x) := hok
    -- the recipe is legal where the constraint stands, and in the whole system
    have hrec₀ : Recipe Γ₀ (θ τ x) := ⟨hrec.1, by
      rw [hdec]
      exact hrec.2.trans (by simp only [csPars_append]; exact Set.subset_union_left)⟩
    -- and the value chapter 3 gives `x` is what the recipe computes
    have hx : fo θ Γ₀ τ x = dsubst (fo θ Γ₀) (θ τ x) := by
      have h1 : fo θ Γ₀ τ x = dsubst (fo θ Γ) (θ τ x) := by
        rw [hassoc, SysWF.fo_append (hassoc ▸ hwf) (by simp), fo_append_ded, updSubst_self]
      have h2 : dsubst (fo θ Γ₀) (θ τ x) = dsubst (fo θ Γ) (θ τ x) := by
        rw [hdec]
        exact SysWF.dsubst_append (hdec ▸ hwf) hrec
      rw [h1, h2]
    refine ⟨⟨hrec.1, by rw [xPars_ofCSystem]; exact hrec.2⟩, ?_⟩
    have hval : Val.isubst (fo θ Γ₀) (fun _ => (Term.var x : Term S α τ)) = fo θ Γ₀ τ x := rfl
    rw [hval, hx, ← xEval_ofCSystem hwf hrec₀]
    exact xDed_xEval ⟨hrec₀.1, by rw [xPars_ofCSystem]; exact hrec₀.2⟩
  | eq u v =>
    have heq : Val.Eqv E (Val.isubst (fo θ Γ) u) (Val.isubst (fo θ Γ) v) := hok
    have hu : Val.vars u ⊆ csDed Γ := fun p hp =>
      (hdec ▸ hwf).varSet_prefix (Set.mem_union_left _ hp)
    have hv : Val.vars v ⊆ csDed Γ := fun p hp =>
      (hdec ▸ hwf).varSet_prefix (Set.mem_union_right _ hp)
    change Val.Eqv E (Val.isubst (fo θ Γ₀) u) (Val.isubst (fo θ Γ₀) v)
    rw [hdec, SysWF.isubst_append (hdec ▸ hwf) hu, SysWF.isubst_append (hdec ▸ hwf) hv]
    exact heq
  | neq u v =>
    have hne : Val.Neqv E (Val.isubst (fo θ Γ) u) (Val.isubst (fo θ Γ) v) := hok
    have hu : Val.vars u ⊆ csDed Γ := fun p hp =>
      (hdec ▸ hwf).varSet_prefix (Set.mem_union_left _ hp)
    have hv : Val.vars v ⊆ csDed Γ := fun p hp =>
      (hdec ▸ hwf).varSet_prefix (Set.mem_union_right _ hp)
    change Val.Neqv E (Val.isubst (fo θ Γ₀) u) (Val.isubst (fo θ Γ₀) v)
    rw [hdec, SysWF.isubst_append (hdec ▸ hwf) hu, SysWF.isubst_append (hdec ▸ hwf) hv]
    exact hne

/-- Reading the embedded system along chapter 3's own run. -/
theorem xRunsFrom_ofCSystem {Γ₀ : CSystem S α ι} (hwf : SysWF Γ₀) (hsol : Sol E Γ₀ θ) :
    ∀ {Γ Δ : CSystem S α ι}, Γ₀ = Γ ++ Δ →
      XRunsFrom E R false θ (fo θ Γ₀) (ofCSystem Γ₀) (ofCSystem Γ) (ofCSystem Δ)
  | _, [], _ => trivial
  | Γ, it :: Δ, hdec => by
    have hassoc : Γ₀ = (Γ ++ [it]) ++ Δ := by rw [hdec, List.append_assoc, List.singleton_append]
    have hok : ItemOk E θ Γ it := (Sol_snoc.mp (Sol_of_append (hassoc ▸ hsol))).2
    refine ⟨xItemOk_ofItem hdec hwf hok, ?_⟩
    have h2 := xRunsFrom_ofCSystem hwf hsol (Γ := Γ ++ [it]) (Δ := Δ) hassoc
    have hmap : ofCSystem (Γ ++ [it]) = ofCSystem Γ ++ [ofItem it] := by simp [ofCSystem]
    rwa [hmap] at h2

/-- **Every solution chapter 3 gives an intruder constraint system is a solution Definition 4.3
gives the extended system it becomes.** -/
theorem xSatBy_ofCSystem {Γ : CSystem S α ι} (hwf : SysWF Γ) (hsol : Sol E Γ θ) :
    XSatBy E R false θ (fo θ Γ) (ofCSystem Γ) := by
  have h := xRunsFrom_ofCSystem (R := R) hwf hsol (Γ := []) (Δ := Γ) (by simp)
  simpa [XSatBy, ofCSystem] using h

/-- **And so it is a solution in the sense of Definition 4.3**, for any set `𝒴` of second-order
variables: an initial system carries no equation, so the link between `θ` and the assignment is
reflexivity, and `θ` itself serves as the assignment's recipes. -/
theorem xSol_ofCSystem {Γ : CSystem S α ι} {Y : Set (Sigma α)} (hwf : SysWF Γ)
    (hsol : Sol E Γ θ) : XSol E R false Y θ (ofCSystem Γ) :=
  ⟨θ, fo θ Γ, xSatBy_ofCSystem hwf hsol, fun _ _ => .refl _⟩

/-- Hence a satisfiable system of chapter 3 is a satisfiable extended system. -/
theorem xSatisfiable_ofCSystem {Γ : CSystem S α ι} {Y : Set (Sigma α)} (hwf : SysWF Γ)
    (h : Satisfiable E Γ) : XSatisfiable E R Y (ofCSystem Γ) := by
  obtain ⟨θ, hsol⟩ := h
  exact ⟨θ, xSol_ofCSystem hwf hsol⟩

end Sound

end Procedure
