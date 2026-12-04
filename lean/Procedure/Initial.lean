import Procedure.Equations
import Specification.Access

/-!
# Initial systems: chapter 3's semantics is chapter 4's

An *initial* extended constraint system is `Φ₀; ∅; 𝒞₀; ∅; {}` with chapter 3's regularity conditions
— that is, an intruder constraint system of chapter 3, read through `ofCSystem`. This file proves
that the reading is faithful *semantically*: the solutions chapter 3 gives such a system (`Runs`,
`Sol`) are exactly the solutions `def:solutions_sce` gives it.

That is the theorem the whole encoding rests on, and three later pieces need it: `lem:sol_faibles`
and `prop:correction` are stated for initial systems, `prop:syst_resolus`(2) compares a resolved
system with an initial one, and §4.6 composes the procedure with chapter 3's reduction.

The crux is that the two chapters read a deduction constraint differently. Chapter 3 *defines* the
value of `x` in `X ▷? x` as the value of the recipe `θ X` in the frame (`fo`), while
`def:solutions_sce`
*requires* `Xλ ▷_{Φλ} xλ`. They agree because, over a frame, deducibility is evaluation
(`xDed_xEval`, `xDed_eq_xEval`).

This is where `fact:solutions_sci` lives: the two definitions of a solution agree.
-/

namespace Specification

open Preliminaires

variable {S : Signature} {α : S.Srt → Type}

/-! ## Facts about chapter 3's systems that chapter 3 did not need -/

/-- The parameters of a system are the ones its `pub` items publish. -/
theorem mem_csPars_iff {Γ : CSystem S α Unit} {τ : S.Srt} {w : α τ} :
    (⟨τ, w⟩ : Sigma α) ∈ csPars Γ ↔ ∃ t : Val S α Unit τ, Item.pub w t ∈ Γ := by
  constructor
  · intro h
    obtain ⟨it, hit, hpar⟩ := List.mem_map.mp h
    cases it with
    | pub w' t' =>
      rw [Item.par] at hpar
      simp only [Option.some.injEq, Sigma.mk.injEq] at hpar
      obtain ⟨rfl, h2⟩ := hpar
      exact ⟨t', (eq_of_heq h2) ▸ hit⟩
    | _ => exact absurd hpar (by simp [Item.par])
  · rintro ⟨t, ht⟩
    exact List.mem_map.mpr ⟨_, ht, rfl⟩

section WF

variable [DecidableEq (Sigma α)] {θ : Subst S α α}

/-- In a well-formed system the variables a prefix binds are not bound again. -/
private theorem SysWF.bound_disjoint {Γ : CSystem S α Unit} :
    ∀ {Δ : CSystem S α Unit}, SysWF (Γ ++ Δ) → ∀ p ∈ csBound Γ, p ∉ csBound Δ := by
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
private theorem SysWF.prefix {Γ : CSystem S α Unit} :
    ∀ {Δ : CSystem S α Unit}, SysWF (Γ ++ Δ) → SysWF Γ := by
  intro Δ
  induction Δ using List.reverseRecOn with
  | nil => intro h; simpa using h
  | append_singleton Δ it ih =>
    intro h
    rw [← List.append_assoc] at h
    exact ih h.snoc_inv.1

/-- And an item of a well-formed system mentions only variables the items before it deduce. -/
theorem SysWF.varSet_prefix {Γ Δ : CSystem S α Unit} {it : Item S α Unit}
    (hwf : SysWF (Γ ++ it :: Δ)) : Item.varSet it ⊆ csDed Γ := by
  have h : SysWF (Γ ++ [it]) := SysWF.prefix (Δ := Δ) (by
    rw [List.append_assoc, List.singleton_append]
    exact hwf)
  exact h.snoc_inv.2.2

/-- And it publishes each of them once. -/
theorem SysWF.pub_unique {Γ : CSystem S α Unit} (hwf : SysWF Γ) {τ : S.Srt} {w : α τ}
    {t t' : Val S α Unit τ} (h : Item.pub w t ∈ Γ) (h' : Item.pub w t' ∈ Γ) : t = t' := by
  induction Γ using List.reverseRecOn with
  | nil => exact absurd h (by simp)
  | append_singleton Γ it ih =>
    obtain ⟨hwf', hb, -⟩ := hwf.snoc_inv
    have hmem : ∀ {s : Val S α Unit τ}, Item.pub w s ∈ Γ → (⟨τ, w⟩ : Sigma α) ∈ csBound Γ :=
      fun hs => List.mem_map.mpr ⟨_, hs, rfl⟩
    rcases List.mem_append.mp h with h1 | h1 <;> rcases List.mem_append.mp h' with h2 | h2
    · exact ih hwf' h1 h2
    · rw [List.mem_singleton] at h2
      exact absurd (hmem h1) (hb _ (by rw [← h2]; rfl))
    · rw [List.mem_singleton] at h1
      exact absurd (hmem h2) (hb _ (by rw [← h1]; rfl))
    · rw [List.mem_singleton] at h1 h2
      rw [← h1] at h2
      simp only [Item.pub.injEq, true_and] at h2
      exact (eq_of_heq h2.2).symm

/-- So the value of what a prefix mentions does not change when the system grows. -/
theorem SysWF.isubst_append {Γ Δ : CSystem S α Unit} (hwf : SysWF (Γ ++ Δ)) {τ : S.Srt}
    {t : Val S α Unit τ} (ht : Val.vars t ⊆ csDed Γ) :
    Val.isubst (fo θ (Γ ++ Δ)) t = Val.isubst (fo θ Γ) t :=
  isubst_append_of_not_mem fun p hp => hwf.bound_disjoint p (csDed_subset_csBound Γ (ht hp))

/-- Nor does the value of a variable it binds. -/
theorem SysWF.fo_append {Γ Δ : CSystem S α Unit} (hwf : SysWF (Γ ++ Δ)) {τ : S.Srt} {x : α τ}
    (hx : (⟨τ, x⟩ : Sigma α) ∈ csBound Γ) : fo θ (Γ ++ Δ) τ x = fo θ Γ τ x :=
  fo_append_of_not_mem (hwf.bound_disjoint _ hx)

/-- Nor the value of a recipe legal at that point. -/
theorem SysWF.dsubst_append [Kinds S] {Γ Δ : CSystem S α Unit} (hwf : SysWF (Γ ++ Δ)) {τ : S.Srt}
    {M : Term S α τ} (hM : Recipe Γ M) : dsubst (fo θ (Γ ++ Δ)) M = dsubst (fo θ Γ) M :=
  funext fun i => subst_congr_of_vars fun _ _ hy =>
    congrFun (hwf.fo_append (csPars_subset_csBound Γ (hM.2 hy))) i

/-- **A constraint's variable is not a parameter**, a well-formed system binding each variable
once. Chapter 3 never needs this; chapter 4 does, because it asks the assignment to leave the
parameters alone and takes its recipes from a solution. -/
theorem SysWF.csDed_not_csPars :
    ∀ {Γ : CSystem S α Unit}, SysWF Γ → ∀ p ∈ csDed Γ, p ∉ csPars Γ := by
  intro Γ h
  induction h with
  | nil => intro p hp; simp [csDed] at hp
  | @snoc Δ it h hb hv ih =>
    intro p hp hpar
    have hded : ∀ {k : Item S α Unit → Option (Sigma α)},
        (∀ (it' : Item S α Unit) (q : Sigma α), k it' = some q → Item.bound it' = some q) →
        some p ∈ Δ.map k → p ∈ csBound Δ := by
      intro k hk hmem
      obtain ⟨it', hit', heq⟩ := List.mem_map.mp hmem
      exact List.mem_map.mpr ⟨it', hit', hk it' p heq ▸ rfl⟩
    have hdb : ∀ (it' : Item S α Unit) (q : Sigma α), Item.dedVar it' = some q →
        Item.bound it' = some q := fun it' q hq => by
      cases it' <;> simp_all [Item.dedVar, Item.bound]
    have hpb : ∀ (it' : Item S α Unit) (q : Sigma α), Item.par it' = some q →
        Item.bound it' = some q := fun it' q hq => by
      cases it' <;> simp_all [Item.par, Item.bound]
    rw [csDed, Set.mem_ofPred_eq, List.map_append, List.map_cons, List.map_nil] at hp
    rw [csPars, Set.mem_ofPred_eq, List.map_append, List.map_cons, List.map_nil] at hpar
    rcases List.mem_append.mp hp with hp' | hp'
    · rcases List.mem_append.mp hpar with hq' | hq'
      · exact ih p hp' hq'
      · rw [List.mem_singleton] at hq'
        exact hb p (hpb it p hq'.symm) (hded hdb hp')
    · rw [List.mem_singleton] at hp'
      rcases List.mem_append.mp hpar with hq' | hq'
      · exact hb p (hdb it p hp'.symm) (hded hpb hq')
      · rw [List.mem_singleton] at hq'
        cases it <;> simp_all [Item.dedVar, Item.par]

end WF

end Specification

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type}

/-! ## The frame of an initial system -/

section Frame

variable {Γ : CSystem S α Unit}

/-- Only a chapter-3 `pub` item becomes a rule here, and it becomes the `know` item of its pair. -/
theorem mem_ofCSystem_know {τ : S.Srt} {w : α τ} {t : Term S α τ}
    (h : XItem.know (Term.var w) t ∈ ofCSystem Γ) : Item.pub w (fun _ => t) ∈ Γ := by
  obtain ⟨it, hit, heq⟩ := List.mem_flatMap.mp h
  cases it with
  | pub w' t' =>
    have heq' : XItem.know (Term.var w) t = XItem.know (Term.var w') (t' ()) := by
      simpa [ofItem] using heq
    injection heq' with h1 h2 h3
    subst h1
    obtain rfl : w = w' := by simpa using eq_of_heq h2
    have ht : (fun _ : Unit => t) = t' := funext fun () => eq_of_heq h3
    exact ht ▸ hit
  | _ => exact absurd heq (by simp [ofItem])

/-- A `pub` item of the embedded system comes from a chapter-3 `pub` item. -/
theorem mem_ofCSystem_pub {τ : S.Srt} {w : α τ}
    (h : (XItem.pub w : XItem S α) ∈ ofCSystem Γ) : ∃ t : Val S α Unit τ, Item.pub w t ∈ Γ := by
  obtain ⟨it, hit, heq⟩ := List.mem_flatMap.mp h
  cases it with
  | pub w' t' =>
    have heq' : (XItem.pub w : XItem S α) = XItem.pub w' := by simpa [ofItem] using heq
    injection heq' with h1 h2
    subst h1
    exact ⟨t', (eq_of_heq h2) ▸ hit⟩
  | _ => exact absurd heq (by simp [ofItem])

/-- **An initial system's rules are a frame**: every one of them has a parameter for its recipe. -/
theorem xIsFrame_ofCSystem (Γ : CSystem S α Unit) : XIsFrame (ofCSystem Γ) := by
  intro τ M t h
  obtain ⟨it, hit, heq⟩ := List.mem_flatMap.mp h
  cases it with
  | pub w' t' =>
    have heq' : XItem.know M t = XItem.know (Term.var w') (t' ()) := by
      simpa [ofItem] using heq
    injection heq' with h1 h2 h3
    subst h1
    exact ⟨w', eq_of_heq h2⟩
  | _ => exact absurd heq (by simp [ofItem])

/-- And the parameters it gives values to are the ones it declares. -/
theorem xFrameDom_ofCSystem (Γ : CSystem S α Unit) :
    xFrameDom (ofCSystem Γ) = xPars (ofCSystem Γ) := by
  induction Γ with
  | nil => ext p; simp [xFrameDom, xPars]
  | cons it Δ ih =>
    rw [ofCSystem_cons, xPars_append, ← ih]
    have hfv : ∀ jt : XSystem S α, xFrameDom (ofItem it ++ jt) =
        xFrameDom (ofItem it) ∪ xFrameDom jt := by
      intro jt; ext p; simp [xFrameDom, List.mem_append]
    rw [hfv]
    congr 1
    cases it <;> (ext p; simp [ofItem, xFrameDom, xPars, XItem.frameVar, XItem.par])

variable [DecidableEq (Sigma α)] {θ : Subst S α α}

/-- **The frame of the embedded system is chapter 3's first-order solution on the parameters.** -/
theorem xFrame_ofCSystem (hwf : SysWF Γ) {τ : S.Srt} {w : α τ} (h : (⟨τ, w⟩ : Sigma α) ∈ csPars Γ) :
    xFrame (ofCSystem Γ) (fun υ x => fo θ Γ υ x ()) τ w = fo θ Γ τ w () := by
  have hfv : (⟨τ, w⟩ : Sigma α) ∈ xFrameDom (ofCSystem Γ) := by
    rw [xFrameDom_ofCSystem, xPars_ofCSystem]
    exact h
  obtain ⟨t, hmem, heq⟩ := xFrame_of_mem_xFrameDom (lv := fun υ x => fo θ Γ υ x ()) hfv
  rw [heq]
  exact (congrFun (hwf.fo_pub (mem_ofCSystem_know hmem)) ()).symm

/-- Hence a recipe evaluates in it as it does in chapter 3. -/
theorem xEval_ofCSystem [Kinds S] (hwf : SysWF Γ) {τ : S.Srt} {M : Term S α τ}
    (hM : Recipe Γ M) :
    xEval (ofCSystem Γ) (fun υ x => fo θ Γ υ x ()) M = dsubst (fo θ Γ) M () :=
  subst_congr_of_vars fun _ _ hy => xFrame_ofCSystem hwf (hM.2 hy)

end Frame

/-! ## Every solution of chapter 3 is a solution of the extended system -/

/-! ## The recipes of a solution, with the parameters fixed

Chapter 3 says nothing about a solution's recipes at a parameter — its conditions read `θ` at the
constraints' variables only — while `def:solutions_sce` wants them fixed there, the parameters being
constants. The two readings differ nowhere that matters, and this is the substitution that makes
that precise. -/

section OfSol

variable {Γ : CSystem S α Unit} {θ : Subst S α α}

/-- A solution's recipes, the parameters keeping themselves. -/
noncomputable def rcOfSol (Γ : CSystem S α Unit) (θ : Subst S α α) : Subst S α α := fun τ x =>
  haveI : Decidable ((⟨τ, x⟩ : Sigma α) ∈ csPars Γ) := Classical.propDecidable _
  if (⟨τ, x⟩ : Sigma α) ∈ csPars Γ then .var x else θ τ x

theorem rcOk_rcOfSol : RcOk (rcOfSol Γ θ) (ofCSystem Γ) := by
  classical
  intro p hp
  rw [xPars_ofCSystem] at hp
  simp [rcOfSol, hp]

variable [DecidableEq (Sigma α)]

theorem rcOfSol_of_mem_csDed (hwf : SysWF Γ) {τ : S.Srt} {x : α τ}
    (hx : (⟨τ, x⟩ : Sigma α) ∈ csDed Γ) : rcOfSol Γ θ τ x = θ τ x := by
  classical
  simp [rcOfSol, hwf.csDed_not_csPars _ hx]

end OfSol

section Sound

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {θ : Subst S α α}

/-- Chapter 3's condition on an item gives `def:solutions_sce`'s, in the embedded system. -/
theorem xRunsFrom_ofItem {Γ₀ Γ Δ : CSystem S α Unit} {it : Item S α Unit} (hdec : Γ₀ = Γ ++ it :: Δ)
    (hwf : SysWF Γ₀) (hrc : RcOk θ (ofCSystem Γ₀)) (hok : ItemOk E θ Γ it) :
    XRunsFrom E R false θ (fun υ y => fo θ Γ₀ υ y ()) (ofCSystem Γ₀) (ofCSystem Γ) (ofItem it) := by
  have hassoc : Γ₀ = (Γ ++ [it]) ++ Δ := by rw [hdec, List.append_assoc, List.singleton_append]
  cases it with
  | pub w t => exact ⟨trivial, trivial, trivial⟩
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
    refine ⟨⟨⟨hrec.1, by rw [xPars_ofCSystem]; exact hrec.2⟩, ?_⟩, trivial⟩
    rw [Term.subst_var, congrFun hx (), ← xEval_ofCSystem hwf hrec₀]
    refine xDed_xEval ?_ (fun p hp => ?_) ⟨hrec₀.1, by rw [xPars_ofCSystem]; exact hrec₀.2⟩
    · exact hrc
    · rw [xFrameDom_ofCSystem]; exact hp
  | eq u v =>
    have heq : Conv E (Val.isubst (fo θ Γ) u ()) (Val.isubst (fo θ Γ) v ()) := hok ()
    have hu : Val.vars u ⊆ csDed Γ := fun p hp =>
      (hdec ▸ hwf).varSet_prefix (Set.mem_union_left _ hp)
    have hv : Val.vars v ⊆ csDed Γ := fun p hp =>
      (hdec ▸ hwf).varSet_prefix (Set.mem_union_right _ hp)
    refine ⟨?_, trivial⟩
    change Conv E (Val.isubst (fo θ Γ₀) u ()) (Val.isubst (fo θ Γ₀) v ())
    rw [hdec, SysWF.isubst_append (hdec ▸ hwf) hu, SysWF.isubst_append (hdec ▸ hwf) hv]
    exact heq
  | neq u v =>
    have hne : ¬ Conv E (Val.isubst (fo θ Γ) u ()) (Val.isubst (fo θ Γ) v ()) := hok ()
    have hu : Val.vars u ⊆ csDed Γ := fun p hp =>
      (hdec ▸ hwf).varSet_prefix (Set.mem_union_left _ hp)
    have hv : Val.vars v ⊆ csDed Γ := fun p hp =>
      (hdec ▸ hwf).varSet_prefix (Set.mem_union_right _ hp)
    refine ⟨?_, trivial⟩
    change ¬ Conv E (Val.isubst (fo θ Γ₀) u ()) (Val.isubst (fo θ Γ₀) v ())
    rw [hdec, SysWF.isubst_append (hdec ▸ hwf) hu, SysWF.isubst_append (hdec ▸ hwf) hv]
    exact hne

/-- Reading the embedded system along chapter 3's own run. -/
theorem xRunsFrom_ofCSystem {Γ₀ : CSystem S α Unit} (hwf : SysWF Γ₀)
    (hrc : RcOk θ (ofCSystem Γ₀)) (hsol : Sol E Γ₀ θ) :
    ∀ {Γ Δ : CSystem S α Unit}, Γ₀ = Γ ++ Δ →
      XRunsFrom E R false θ (fun υ y => fo θ Γ₀ υ y ()) (ofCSystem Γ₀) (ofCSystem Γ) (ofCSystem Δ)
  | _, [], _ => trivial
  | Γ, it :: Δ, hdec => by
    have hassoc : Γ₀ = (Γ ++ [it]) ++ Δ := by rw [hdec, List.append_assoc, List.singleton_append]
    have hok : ItemOk E θ Γ it := (Sol_snoc.mp (Sol_of_append (hassoc ▸ hsol))).2
    rw [ofCSystem_cons, XRunsFrom_append]
    refine ⟨xRunsFrom_ofItem hdec hwf hrc hok, ?_⟩
    have h2 := xRunsFrom_ofCSystem hwf hrc hsol (Γ := Γ ++ [it]) (Δ := Δ) hassoc
    rwa [ofCSystem_append, ofCSystem_singleton] at h2

/-- **Every solution chapter 3 gives an intruder constraint system is a solution `def:solutions_sce`
gives the extended system it becomes.** -/
theorem xSatBy_ofCSystem {Γ : CSystem S α Unit} (hwf : SysWF Γ) (hrc : RcOk θ (ofCSystem Γ))
    (hsol : Sol E Γ θ) : XSatBy E R false θ (fun υ y => fo θ Γ υ y ()) (ofCSystem Γ) := by
  have h := xRunsFrom_ofCSystem (R := R) hwf hrc hsol (Γ := []) (Δ := Γ) (by simp)
  simpa [XSatBy, ofCSystem] using h

/-- **And so it is a solution in the sense of `def:solutions_sce`**: an initial system carries no
equation, so the link between `θ` and the assignment is reflexivity, and the solution's own recipes
serve as the assignment's — at the constraints' variables, the parameters keeping themselves. -/
theorem xSol_ofCSystem {Γ : CSystem S α Unit} {Y : Set (Sigma α)} (hwf : SysWF Γ)
    (hY : Y ⊆ csDed Γ) (hsol : Sol E Γ θ) : XSol E R false Y θ (ofCSystem Γ) := by
  have hagree : ∀ (τ : S.Srt) (x : α τ), (⟨τ, x⟩ : Sigma α) ∈ csDed Γ →
      θ τ x = rcOfSol Γ θ τ x := fun τ x hx => (rcOfSol_of_mem_csDed hwf hx).symm
  refine ⟨rcOfSol Γ θ, fun υ y => fo (rcOfSol Γ θ) Γ υ y (), rcOk_rcOfSol,
    xSatBy_ofCSystem hwf rcOk_rcOfSol ((Sol_congr hagree).mp hsol), fun p hp => ?_⟩
  rw [hagree p.1 p.2 (hY hp)]
  exact .refl _

/-- Hence a satisfiable system of chapter 3 is a satisfiable extended system. -/
theorem xSatisfiable_ofCSystem {Γ : CSystem S α Unit} {Y : Set (Sigma α)} (hwf : SysWF Γ)
    (h : Satisfiable E Γ) : XSatisfiable E R Y (ofCSystem Γ) := by
  obtain ⟨θ, hsol⟩ := h
  have hagree : ∀ (τ : S.Srt) (x : α τ), (⟨τ, x⟩ : Sigma α) ∈ csDed Γ →
      θ τ x = rcOfSol Γ θ τ x := fun τ x hx => (rcOfSol_of_mem_csDed hwf hx).symm
  exact ⟨rcOfSol Γ θ, rcOfSol Γ θ, fun υ y => fo (rcOfSol Γ θ) Γ υ y (), rcOk_rcOfSol,
    xSatBy_ofCSystem hwf rcOk_rcOfSol ((Sol_congr hagree).mp hsol), fun _ _ => .refl _⟩

end Sound

/-! ## And conversely: a weak solution of the extended system is one of chapter 3

This is `lem:sol_faibles`(2) for initial systems: over them the weak solutions of `def:std_deriv`
collapse to the solutions of `def:solutions_sce`. The assignment of a weak solution need not be
chapter 3's own `fo` — it is only `=ᴱ`-equal to it — which is exactly what the lemma says ("il
existe `λ' =_E λ` tel que `θ, λ' ⊨ Σ`"), the strict solution being recovered by evaluating the
recipes. -/

section Weak

/-- With no equation there is no congruence to speak of: `⋈_Ψ` is equality. -/
theorem xEqv_eq_of_noEqn {Γ : XSystem S α}
    (h : ∀ (Zs : List (Sigma α)) (τ : S.Srt) (M N : Term S α τ), XItem.eqn Zs M N ∉ Γ)
    {τ : S.Srt} {M N : Term S α τ} (hMN : XEqv Γ M N) : M = N := by
  induction hMN with
  | step hit σ hσ => exact absurd hit (h _ _ _ _)
  | refl M => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | app hf Ms Ns _ ih => exact congrArg _ (funext ih)

/-- An initial system carries no equation. -/
theorem noEqn_ofCSystem (Γ : CSystem S α Unit) (Zs : List (Sigma α)) (τ : S.Srt)
    (M N : Term S α τ) : XItem.eqn Zs M N ∉ ofCSystem Γ := by
  intro h
  obtain ⟨it, hit, heq⟩ := List.mem_flatMap.mp h
  cases it <;> exact absurd heq (by simp [ofItem])

variable [DecidableEq (Sigma α)]

/-- A well-formed system publishes each parameter once, so its frame is a function. -/
theorem xFrameFun_ofCSystem {Γ : CSystem S α Unit} (hwf : SysWF Γ) : XFrameFun (ofCSystem Γ) :=
  fun ht ht' => congrFun (hwf.pub_unique (mem_ofCSystem_know ht) (mem_ofCSystem_know ht')) ()

variable [Kinds S] {E R : Rules S α} {rc : Subst S α α}
  {lv : Subst S α α}

/-- The frame of the embedded system evaluates a recipe to what chapter 3 evaluates it to, up to
`=ᴱ`, as soon as the two assignments agree up to `=ᴱ` on the variables the prefix deduces. -/
theorem eqv_xEval_dsubst {Γ₀ Γ Δ : CSystem S α Unit} (hwf : SysWF Γ₀) (hdec : Γ₀ = Γ ++ Δ)
    (heqv : ∀ p ∈ csDed Γ, Conv E (lv p.1 p.2) (fo rc Γ p.1 p.2 ()))
    {τ : S.Srt} {M : Term S α τ} (hM : Recipe Γ M) :
    Conv E (xEval (ofCSystem Γ₀) lv M) (dsubst (fo rc Γ) M ()) := by
  have hwfΓ : SysWF Γ := SysWF.prefix (Δ := Δ) (hdec ▸ hwf)
  rw [xEval]
  refine conv_subst_congr fun p hp => ?_
  obtain ⟨τ', w⟩ := p
  obtain ⟨t, ht⟩ := mem_csPars_iff.mp (hM.2 hp)
  have ht₀ : Item.pub w t ∈ Γ₀ := by
    rw [hdec]
    exact List.mem_append.mpr (Or.inl ht)
  have hxt : xFrame (ofCSystem Γ₀) lv τ' w = (t ()).subst lv :=
    xFrame_know (xFrameFun_ofCSystem hwf)
      (List.mem_flatMap.mpr ⟨_, ht₀, by simp [ofItem]⟩)
  rw [hxt, congrFun (hwfΓ.fo_pub ht) ()]
  exact conv_subst_congr fun q hq =>
    heqv q (hwfΓ.varSet_subset _ ht (by simp [Item.varSet, hq]))

/-- **A weak solution of the embedded system gives chapter 3's own solution**, its assignment
agreeing with chapter 3's first-order solution up to `=ᴱ` on the variables the system deduces. -/
theorem sol_and_eqv_of_xSatBy {Γ₀ : CSystem S α Unit} (hwf : SysWF Γ₀)
    (hrc : RcOk rc (ofCSystem Γ₀))
    (h : XSatBy E R true rc lv (ofCSystem Γ₀)) (Γ : CSystem S α Unit) :
    ∀ Δ : CSystem S α Unit, Γ₀ = Γ ++ Δ →
      Sol E Γ rc ∧ ∀ p ∈ csDed Γ, Conv E (lv p.1 p.2) (fo rc Γ p.1 p.2 ()) := by
  induction Γ using List.reverseRecOn with
  | nil => exact fun Δ _ => ⟨⟨_, .nil⟩, by simp⟩
  | append_singleton Γ it ih =>
    intro Δ hdec
    have hdec' : Γ₀ = Γ ++ it :: Δ := by rw [hdec, List.append_assoc, List.singleton_append]
    obtain ⟨hsol, heqv⟩ := ih (it :: Δ) hdec'
    have hwfΓit : SysWF (Γ ++ [it]) := SysWF.prefix (Δ := Δ) (by rw [← hdec]; exact hwf)
    obtain ⟨hwfΓ, hb, hv⟩ := hwfΓit.snoc_inv
    have hitok : XRunsFrom E R true rc lv (ofCSystem Γ₀) (ofCSystem Γ) (ofItem it) := by
      have hmap : ofCSystem Γ₀ = ofCSystem Γ ++ ofItem it ++ ofCSystem Δ := by
        rw [hdec']
        simp [ofCSystem]
      exact h.runs_of_eq hmap
    have hfo : ∀ p ∈ csDed Γ, fo rc (Γ ++ [it]) p.1 p.2 = fo rc Γ p.1 p.2 := fun p hp =>
      fo_append_of_not_mem (by
        intro hc
        obtain ⟨it', hit', hbd⟩ := List.mem_map.mp hc
        rw [List.mem_singleton.mp hit'] at hbd
        exact hb _ hbd (csDed_subset_csBound Γ hp))
    have hold : ∀ p ∈ csDed Γ, Conv E (lv p.1 p.2) (fo rc (Γ ++ [it]) p.1 p.2 ()) := fun p hp => by
      rw [hfo p hp]
      exact heqv p hp
    cases it with
    | pub w t =>
      refine ⟨Sol_snoc.mpr ⟨hsol, trivial⟩, fun p hp => hold p ?_⟩
      simpa using hp
    | @ded τ x =>
      have hrec : Recipe Γ (rc τ x) :=
        ⟨hitok.1.1.1, by rw [← xPars_ofCSystem]; exact hitok.1.1.2⟩
      refine ⟨Sol_snoc.mpr ⟨hsol, hrec⟩, fun p hp => ?_⟩
      simp only [csDed_append, csDed_ded, Set.mem_union] at hp
      rcases hp with hp | hp
      · exact hold p hp
      · rw [Set.mem_singleton_iff] at hp
        subst hp
        obtain ⟨u, hded, heq⟩ := hitok.1.2
        have hu : u = xEval (ofCSystem Γ₀) lv (rc τ x) :=
          xDed_eq_xEval hrc (xIsFrame_ofCSystem Γ₀) (xFrameFun_ofCSystem hwf)
            (fun υ w t hmem => by
              rw [xPars_ofCSystem]
              exact mem_csPars_iff.mpr ⟨_, mem_ofCSystem_know hmem⟩) hded
        rw [Term.subst_var] at heq
        rw [fo_append_ded, updSubst_self]
        refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ heq) ?_
        rw [hu]
        exact eqv_xEval_dsubst hwf hdec' heqv hrec
    | eq u v =>
      have hu : Conv E ((u ()).subst lv) (Val.isubst (fo rc Γ) u ()) :=
        conv_subst_congr fun q hq => heqv q (hv (Set.mem_union_left _ (by simp [hq])))
      have hv' : Conv E ((v ()).subst lv) (Val.isubst (fo rc Γ) v ()) :=
        conv_subst_congr fun q hq => heqv q (hv (Set.mem_union_right _ (by simp [hq])))
      have hok : Val.Eqv E (Val.isubst (fo rc Γ) u) (Val.isubst (fo rc Γ) v) := fun () =>
        Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hu)
          (Relation.EqvGen.trans _ _ _ hitok.1 hv')
      refine ⟨Sol_snoc.mpr ⟨hsol, hok⟩, fun p hp => hold p ?_⟩
      simpa using hp
    | neq u v =>
      have hu : Conv E ((u ()).subst lv) (Val.isubst (fo rc Γ) u ()) :=
        conv_subst_congr fun q hq => heqv q (hv (Set.mem_union_left _ (by simp [hq])))
      have hv' : Conv E ((v ()).subst lv) (Val.isubst (fo rc Γ) v ()) :=
        conv_subst_congr fun q hq => heqv q (hv (Set.mem_union_right _ (by simp [hq])))
      have hok : Val.Neqv E (Val.isubst (fo rc Γ) u) (Val.isubst (fo rc Γ) v) := fun () hc =>
        hitok.1 (Relation.EqvGen.trans _ _ _ hu
          (Relation.EqvGen.trans _ _ _ hc (Relation.EqvGen.symm _ _ hv')))
      refine ⟨Sol_snoc.mpr ⟨hsol, hok⟩, fun p hp => hold p ?_⟩
      simpa using hp

/-- So a weak solution's recipes solve the system in chapter 3's sense. -/
theorem sol_of_xSatBy {Γ : CSystem S α Unit} (hwf : SysWF Γ) (hrc : RcOk rc (ofCSystem Γ))
    (h : XSatBy E R true rc lv (ofCSystem Γ)) : Sol E Γ rc :=
  (sol_and_eqv_of_xSatBy hwf hrc h Γ [] (by simp)).1

/-- **For an initial system, chapter 3's solutions are exactly chapter 4's.** The set `𝒴` is the
one the initial problem fixes: the second-order variables of the constraints. -/
theorem sol_iff_xSol {Γ : CSystem S α Unit} (hwf : SysWF Γ) {θ : Subst S α α} :
    Sol E Γ θ ↔ XSol E R true (csDed Γ) θ (ofCSystem Γ) := by
  constructor
  · intro hsol
    exact (xSol_ofCSystem hwf subset_rfl hsol).weaken
  · rintro ⟨rc, lv, hrcok, hsat, hlink⟩
    have hnoEqn : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (M N : Term S α υ),
        XItem.eqn Zs M N ∉ xSubstSo rc (ofCSystem Γ) := by
      intro Zs υ M N hc
      obtain ⟨it, hit, heq⟩ := List.mem_map.mp hc
      cases it with
      | eqn Zs' M' N' => exact noEqn_ofCSystem Γ Zs' _ M' N' hit
      | _ => exact absurd heq (by simp [XItem.substSo])
    have hrc : ∀ (τ : S.Srt) (x : α τ), (⟨τ, x⟩ : Sigma α) ∈ csDed Γ → θ τ x = rc τ x :=
      fun τ x hx => xEqv_eq_of_noEqn hnoEqn (hlink ⟨τ, x⟩ hx)
    exact (Sol_congr hrc).mpr (sol_of_xSatBy hwf hrcok hsat)

/-- **`lem:sol_faibles`(2)**: over an initial system a weak solution is a solution — of the
assignment chapter 3 computes, which the weak one is `=ᴱ`-equal to on everything the system deduces.
(Part (1) of the lemma is `XSatBy.weaken`, and part (3) is elsewhere.) -/
theorem xSatBy_false_of_true {Γ : CSystem S α Unit} (hwf : SysWF Γ) (hrc : RcOk rc (ofCSystem Γ))
    (h : XSatBy E R true rc lv (ofCSystem Γ)) :
    XSatBy E R false rc (fun υ y => fo rc Γ υ y ()) (ofCSystem Γ) ∧
      ∀ p ∈ csDed Γ, Conv E (lv p.1 p.2) (fo rc Γ p.1 p.2 ()) := by
  obtain ⟨hsol, heqv⟩ := sol_and_eqv_of_xSatBy hwf hrc h Γ [] (by simp)
  exact ⟨xSatBy_ofCSystem hwf hrc hsol, heqv⟩

/-- So over an initial system the weak solutions of `def:std_deriv` are the solutions of
`def:solutions_sce`. -/
theorem xSol_true_iff_false {Γ : CSystem S α Unit} (hwf : SysWF Γ) {θ : Subst S α α} :
    XSol E R true (csDed Γ) θ (ofCSystem Γ) ↔ XSol E R false (csDed Γ) θ (ofCSystem Γ) :=
  ⟨fun h => xSol_ofCSystem hwf subset_rfl ((sol_iff_xSol hwf).mpr h), XSol.weaken⟩

end Weak

/-! ## Changing the recipes along the equations (`lem:sol_faibles`(3))

The last part of `lem:sol_faibles` replaces the recipes of a weak solution by any `θ'` the equations
relate them to, keeping the first-order part. Over an initial system the only conditions that
mention the recipes are the deduction constraints, and there `lem:context_equations` does the work:
`⋈_Ψ`-related recipes evaluate to `=ᴱ`-equal values as soon as the equations are valid in the frame.

The one condition the thesis leaves to its "substitution bien formée" has to be stated here: `⋈_Ψ`
does not by itself respect the arity of a recipe, so the legality of `θ'` at each constraint is a
hypothesis (`hleg`). -/

section Equations

/-- The environment rules of an initial system do not depend on the recipes: it has none but the
frame's. -/
theorem xFacts_ofCSystem_congr (Γ : CSystem S α Unit)
    (rc rc' : Subst S α α) (hrc : RcOk rc (ofCSystem Γ)) (hrc' : RcOk rc' (ofCSystem Γ))
    (lv : Subst S α α) :
    xFacts rc lv (ofCSystem Γ) = xFacts rc' lv (ofCSystem Γ) := by
  have hmap : (ofCSystem Γ).map (XItem.fact rc lv) = (ofCSystem Γ).map (XItem.fact rc' lv) := by
    refine List.map_congr_left fun it hit => ?_
    cases it with
    | know M t =>
      obtain ⟨w, rfl⟩ := xIsFrame_ofCSystem Γ _ M t hit
      have hpar : (⟨_, w⟩ : Sigma α) ∈ xPars (ofCSystem Γ) := by
        rw [xPars_ofCSystem]
        exact mem_csPars_iff.mpr ⟨_, mem_ofCSystem_know hit⟩
      rw [XItem.fact, XItem.fact, Term.subst_var, Term.subst_var, hrc _ hpar, hrc' _ hpar]
    | _ => rfl
  ext F
  rw [xFacts, xFacts, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hmap]

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {rc : Subst S α α}
  {lv : Subst S α α}

/-- **`lem:sol_faibles`(3)** over an initial system: a `θ'` the equations relate to the recipes of a
weak solution is itself the recipe part of one, the first-order part unchanged. -/
theorem xSatBy_of_xEqv {Γ₀ : CSystem S α Unit} (hwf : SysWF Γ₀) {θ' : Subst S α α}
    {Ψ : XSystem S α}
    (hvalid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (M N : Term S α υ), XItem.eqn Zs M N ∈ Ψ →
      Conv E (xEval (ofCSystem Γ₀) lv M) (xEval (ofCSystem Γ₀) lv N))
    (hfresh : ∀ Zs ∈ xBinders Ψ, FrameFresh (ofCSystem Γ₀) lv Zs)
    (hlink : ∀ (υ : S.Srt) (x : α υ), (⟨υ, x⟩ : Sigma α) ∈ csDed Γ₀ → XEqv Ψ (θ' υ x) (rc υ x))
    (hleg : ∀ (Γ Δ : CSystem S α Unit) (υ : S.Srt) (x : α υ), Γ₀ = Γ ++ Item.ded x :: Δ →
      Recipe Γ (θ' υ x))
    (hrc : RcOk rc (ofCSystem Γ₀)) (hrc' : RcOk θ' (ofCSystem Γ₀))
    (h : XSatBy E R true rc lv (ofCSystem Γ₀)) :
    XSatBy E R true θ' lv (ofCSystem Γ₀) := by
  have hfacts : xFacts θ' lv (ofCSystem Γ₀) = xFacts rc lv (ofCSystem Γ₀) :=
    xFacts_ofCSystem_congr Γ₀ θ' rc hrc' hrc lv
  have hfrpar : xFrameDom (ofCSystem Γ₀) ⊆ xPars (ofCSystem Γ₀) := by
    rw [xFrameDom_ofCSystem]
  have hparfr : ∀ p ∈ xPars (ofCSystem Γ₀), p ∈ xFrameDom (ofCSystem Γ₀) := by
    rw [xFrameDom_ofCSystem]
    exact fun _ hp => hp
  have hpar₀ : ∀ (υ : S.Srt) (w : α υ) (t : Term S α υ),
      XItem.know (Term.var w) t ∈ ofCSystem Γ₀ → (⟨υ, w⟩ : Sigma α) ∈ xPars (ofCSystem Γ₀) :=
    fun υ w t hmem => by
      rw [xPars_ofCSystem]
      exact mem_csPars_iff.mpr ⟨_, mem_ofCSystem_know hmem⟩
  have key : ∀ (Δ Γ : CSystem S α Unit), Γ₀ = Γ ++ Δ →
      XRunsFrom E R true θ' lv (ofCSystem Γ₀) (ofCSystem Γ) (ofCSystem Δ) := by
    intro Δ
    induction Δ with
    | nil => exact fun _ _ => trivial
    | cons it Δ ih =>
      intro Γ hdec
      have hmap : ofCSystem Γ₀ = ofCSystem Γ ++ ofItem it ++ ofCSystem Δ := by
        rw [hdec]
        simp [ofCSystem]
      have hold : XRunsFrom E R true rc lv (ofCSystem Γ₀) (ofCSystem Γ) (ofItem it) :=
        h.runs_of_eq hmap
      rw [ofCSystem_cons, XRunsFrom_append]
      refine ⟨?_, ?_⟩
      · cases it with
        | pub w t => exact ⟨trivial, trivial, trivial⟩
        | @ded υ x =>
          have hmemΓ₀ : Item.ded x ∈ Γ₀ := by
            rw [hdec]
            exact List.mem_append.mpr (Or.inr (List.mem_cons_self ..))
          have hxded : (⟨υ, x⟩ : Sigma α) ∈ csDed Γ₀ :=
            List.mem_map.mpr ⟨Item.ded x, hmemΓ₀, rfl⟩
          have hrec : Recipe Γ (θ' υ x) := hleg Γ Δ υ x hdec
          have hrec₀ : XRecipe (ofCSystem Γ₀) (θ' υ x) := ⟨hrec.1, by
            rw [xPars_ofCSystem, hdec]
            exact hrec.2.trans (by simp only [csPars_append]; exact Set.subset_union_left)⟩
          obtain ⟨u, hded, heq⟩ := hold.1.2
          have hu : u = xEval (ofCSystem Γ₀) lv (rc υ x) :=
            xDed_eq_xEval hrc (xIsFrame_ofCSystem Γ₀) (xFrameFun_ofCSystem hwf) hpar₀ hded
          refine ⟨⟨⟨hrec.1, by rw [xPars_ofCSystem]; exact hrec.2⟩,
            xEval (ofCSystem Γ₀) lv (θ' υ x), ?_, ?_⟩, trivial⟩
          · rw [hfacts]
            exact xDed_xEval hrc hparfr hrec₀
          · refine Relation.EqvGen.trans _ _ _ (xEval_eqv hfrpar hfresh hvalid (hlink υ x hxded)) ?_
            rw [← hu]
            exact heq
        | eq u v => exact ⟨hold.1, trivial⟩
        | neq u v => exact ⟨hold.1, trivial⟩
      · have h2 := ih (Γ ++ [it]) (by rw [hdec]; simp)
        rwa [ofCSystem_append, ofCSystem_singleton] at h2
  have h0 := key Γ₀ [] (by simp)
  simpa [XSatBy, ofCSystem] using h0

end Equations

end Procedure
