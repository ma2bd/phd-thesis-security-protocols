import Compute.Match
import Preliminaires.Unification
import Mathlib.Order.Basic

/-!
# The unifier

Layer 2 of `PLAN-TOOL.md`, and the one layer whose proof is substantial. Four of the chapter's
rules unify — `Project`, `Narrowing`, `Constrain` and the two `Context` rules — and what they record
is not *a* unifier but a **most general** one, with §4.1's two conventions on its support and its
images. The development has the existence theorem (`exists_mgu`), run as an induction rather than as
a function because it is noncomputable throughout; this file runs it as a function.

The algorithm is Martelli–Montanari on a list of equations with an accumulator, which is kept
**reduced**: eliminating a variable removes it from the equations that are left *and* from the
images already recorded, so the accumulator is at every moment a substitution that needs no further
unfolding. That is what makes `Assoc.toSubst` of the answer idempotent, which §4.3's standard
systems ask for.

Two dispatches carry the dependent types, and they are split off from the recursion so that `unify`
itself is a plain recursion with usable equations: `varSide` finds a variable on one side of an
equation, and `decomp` decomposes an equation between two applications, where the identification of
the two head symbols is the one cast.

The recursion is well founded on §2.2's own measure: the number of distinct variables of the
problem, and at equal variables its total size (`unifyMeas`). Eliminating a variable removes it and
introduces none, so the first component drops; decomposing and dropping leave the variables alone
and lose a node, so the second does. The unifier therefore always answers, and its answer is a
function of the problem alone.
-/

namespace Compute

open Preliminaires

variable {S : Signature} {α : S.Srt → Type}

/-! ## The outcome

Two outcomes: a substitution, or the proof that there is none. A failure is a claim about *all*
substitutions, which is what the chapter's two failure lemmas supply.
-/

/-- **What the unifier answers.** -/
inductive Answer (S : Signature) (α : S.Srt → Type) where
  | /-- A substitution, as data. -/
    success (σ : Assoc S α)
  | /-- The problem has no unifier. -/
    fail

/-- Whether the answer is a failure — a `Prop`-level comparison would ask for equality of
substitutions, which is not what the test needs. -/
def Answer.isFail : Answer S α → Bool
  | .fail => true
  | _ => false

@[simp] theorem Answer.isFail_iff {a : Answer S α} : a.isFail = true ↔ a = .fail := by
  cases a <;> simp [Answer.isFail]

/-- The substitution an answer carries, if it has one. -/
def Answer.toOption : Answer S α → Option (Assoc S α)
  | .success σ => some σ
  | _ => none

/-! ## What solves a problem

A problem is a list of equations together with the records made so far. The records are
**triangular** — each is read under the solution itself, not under the records that follow — which
is the form `Mgu.general` asks for.
-/

/-- `θ` **solves the records**: it sends each recorded variable where its record says. -/
def Solves (θ : Subst S α α) (acc : Assoc S α) : Prop :=
  ∀ p ∈ acc, θ p.1 p.2.1 = p.2.2.subst θ

@[simp] theorem solves_nil (θ : Subst S α α) : Solves θ ([] : Assoc S α) := by simp [Solves]

theorem solves_cons_iff {θ : Subst S α α} {τ : S.Srt} {x : α τ} {t : Term S α τ}
    {acc : Assoc S α} :
    Solves θ ((⟨τ, x, t⟩ : (υ : S.Srt) × α υ × Term S α υ) :: acc) ↔
      θ τ x = t.subst θ ∧ Solves θ acc := by
  constructor
  · exact fun h => ⟨h _ (List.mem_cons_self ..), fun p hp => h p (List.mem_cons_of_mem _ hp)⟩
  · intro ⟨h₁, h₂⟩ p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h₁
    · exact h₂ p hp

theorem unifiesAll_cons {θ : Subst S α α} {e : Rule S α} {eqs : List (Rule S α)} :
    UnifiesAll θ (e :: eqs) ↔ Unifies θ e ∧ UnifiesAll θ eqs := by
  constructor
  · exact fun h => ⟨h _ (List.mem_cons_self ..), fun p hp => h p (List.mem_cons_of_mem _ hp)⟩
  · intro ⟨h₁, h₂⟩ p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h₁
    · exact h₂ p hp

theorem unifiesAll_append {θ : Subst S α α} {eqs eqs' : List (Rule S α)} :
    UnifiesAll θ (eqs ++ eqs') ↔ UnifiesAll θ eqs ∧ UnifiesAll θ eqs' := by
  constructor
  · exact fun h => ⟨fun p hp => h p (List.mem_append_left _ hp),
      fun p hp => h p (List.mem_append_right _ hp)⟩
  · intro ⟨h₁, h₂⟩ p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact h₁ p hp
    · exact h₂ p hp

/-! ## Eliminating a variable -/

/-- Applying a substitution to every image of the records. -/
def Assoc.mapImg (ρ : Subst S α α) (acc : Assoc S α) : Assoc S α :=
  acc.map fun p => ⟨p.1, p.2.1, p.2.2.subst ρ⟩

@[simp] theorem Assoc.dom_mapImg (ρ : Subst S α α) (acc : Assoc S α) :
    Assoc.dom (Assoc.mapImg ρ acc) = Assoc.dom acc := by
  simp [Assoc.dom, Assoc.mapImg, List.map_map]

/-- **A substitution that already agrees with `ρ` sees nothing of it.** This is the computation
every step of the algorithm turns on: once `θ` sends `x` where `ρ` does, applying `ρ` first changes
nothing. -/
theorem subst_comp_eq {ρ θ : Subst S α α}
    (hcomp : ∀ (υ : S.Srt) (w : α υ), (ρ υ w).subst θ = θ υ w) {τ : S.Srt} (u : Term S α τ) :
    (u.subst ρ).subst θ = u.subst θ := by
  rw [Term.subst_subst]
  exact congrArg (fun s => Term.subst s u) (funext fun υ => funext fun w => hcomp υ w)

theorem unifiesAll_mapSubst_iff {ρ θ : Subst S α α}
    (hcomp : ∀ (υ : S.Srt) (w : α υ), (ρ υ w).subst θ = θ υ w) (eqs : Eqns S α) :
    UnifiesAll θ (eqs.map (substEqn ρ)) ↔ UnifiesAll θ eqs := by
  have hρ : ρ.comp θ = θ := funext fun υ => funext fun w => hcomp υ w
  rw [unifiesAll_map_substEqn, hρ]

theorem solves_mapImg_iff {ρ θ : Subst S α α}
    (hcomp : ∀ (υ : S.Srt) (w : α υ), (ρ υ w).subst θ = θ υ w) (acc : Assoc S α) :
    Solves θ (Assoc.mapImg ρ acc) ↔ Solves θ acc := by
  constructor
  · intro h p hp
    have := h ⟨p.1, p.2.1, p.2.2.subst ρ⟩
      (List.mem_map_of_mem (f := fun p => ((⟨p.1, p.2.1, p.2.2.subst ρ⟩ :
        (υ : S.Srt) × α υ × Term S α υ))) hp)
    rwa [subst_comp_eq hcomp] at this
  · intro h p hp
    obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
    rw [subst_comp_eq hcomp]
    exact h p₀ hp₀

/-! ## The two dispatches

Both are split off from the recursion, which is why `unify` below is a plain recursion on its
measure: all the dependent matching is here.
-/

/-- **A variable on one side of an equation**, with the other side. The orientation is forgotten,
which the solutions do not mind (`unifies_varSide`). -/
def varSide : ∀ {τ : S.Srt}, Term S α τ → Term S α τ → Option (α τ × Term S α τ)
  | _, .var x, t => some (x, t)
  | _, .app f hf ss, .var y => some (y, .app f hf ss)
  | _, .app _ _ _, .app _ _ _ => none

theorem unifies_varSide {τ : S.Srt} {s t : Term S α τ} {x : α τ} {u : Term S α τ}
    (h : varSide s t = some (x, u)) (θ : Subst S α α) :
    Unifies θ (⟨τ, s, t⟩ : Rule S α) ↔ Unifies θ (⟨τ, Term.var x, u⟩ : Rule S α) := by
  cases s with
  | var y =>
    simp only [varSide, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Iff.rfl
  | app f hf ss =>
    cases t with
    | var y =>
      simp only [varSide, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨Eq.symm, Eq.symm⟩
    | app g hg ts => simp [varSide] at h

/-- **Where the variable came from**, and which side is left: one of the two, and the other side is
what the record will bind it to. -/
theorem varSide_mem [DecidableEq (Sigma α)] {τ : S.Srt} {s t : Term S α τ} {x : α τ}
    {u : Term S α τ} (h : varSide s t = some (x, u)) :
    ((⟨τ, x⟩ : Sigma α) ∈ s.varFinset ∧ u = t) ∨
      ((⟨τ, x⟩ : Sigma α) ∈ t.varFinset ∧ u = s) := by
  cases s with
  | var y =>
    simp only [varSide, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl ⟨by simp, rfl⟩
  | app f hf ss =>
    cases t with
    | var y =>
      simp only [varSide, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr ⟨by simp, rfl⟩
    | app g hg ts => simp [varSide] at h

section Decomp

variable [DecidableEq S.Op]

/-- **The equations an equation between two applications decomposes into**, or `none` on a clash.
Identifying the two head symbols is what makes the arguments' sorts agree, and it is the file's one
cast. -/
def decomp : ∀ {τ : S.Srt}, Term S α τ → Term S α τ → Option (Eqns S α)
  | _, .app f hf ss, .app g hg ts => by
    exact if h : f = g then by
        subst h
        exact some (List.ofFn fun i => (⟨S.argSort f i, ss i, ts i⟩ :
          (υ : S.Srt) × Term S α υ × Term S α υ))
      else none
  | _, .var _, _ => none
  | _, .app _ _ _, .var _ => none

theorem decomp_app_app {τ : S.Srt} {f : S.Op} (hf hg : S.resSort f = τ)
    (ss ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) :
    decomp (Term.app f hf ss) (Term.app f hg ts)
      = some (List.ofFn fun i => (⟨S.argSort f i, ss i, ts i⟩ :
        (υ : S.Srt) × Term S α υ × Term S α υ)) := by
  obtain rfl : hf = hg := proof_irrel hf hg
  simp [decomp]

theorem decomp_app_app_of_ne {τ : S.Srt} {f g : S.Op} (hf : S.resSort f = τ)
    (hg : S.resSort g = τ) (ss : (i : Fin (S.arity f)) → Term S α (S.argSort f i))
    (ts : (i : Fin (S.arity g)) → Term S α (S.argSort g i)) (h : f ≠ g) :
    decomp (Term.app f hf ss) (Term.app g hg ts) = none := by
  simp [decomp, h]

/-- **And the decomposition keeps the solutions.** -/
theorem unifiesAll_decomp {τ : S.Srt} {s t : Term S α τ} {eqs' : Eqns S α}
    (h : decomp s t = some eqs') (θ : Subst S α α) :
    Unifies θ (⟨τ, s, t⟩ : Rule S α) ↔ UnifiesAll θ eqs' := by
  cases s with
  | var y => simp [decomp] at h
  | app f hf ss =>
    cases t with
    | var y => simp [decomp] at h
    | app g hg ts =>
      by_cases hfg : f = g
      · subst hfg
        rw [decomp_app_app hf hg ss ts, Option.some.injEq] at h
        subst h
        constructor
        · intro hu e he
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
          have hu' : Term.app f hf (fun i => (ss i).subst θ)
              = Term.app f hg (fun i => (ts i).subst θ) := by
            simpa only [Unifies, Rule.lhs, Rule.rhs, Term.subst_app] using hu
          injection hu' with _ _ h₃
          exact congrFun h₃ i
        · intro hu
          rw [Unifies, Rule.lhs, Rule.rhs, Term.subst_app, Term.subst_app]
          obtain rfl : hf = hg := proof_irrel hf hg
          exact congrArg _ (funext fun i =>
            hu _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
      · rw [decomp_app_app_of_ne hf hg ss ts hfg] at h
        exact absurd h (by simp)

/-- **A clash has no unifier.** -/
theorem not_unifies_of_decomp_eq_none {τ : S.Srt} {s t : Term S α τ}
    (hv : varSide s t = none) (hd : decomp s t = none) (θ : Subst S α α) :
    ¬ Unifies θ (⟨τ, s, t⟩ : Rule S α) := by
  cases s with
  | var y => simp [varSide] at hv
  | app f hf ss =>
    cases t with
    | var y => simp [varSide] at hv
    | app g hg ts =>
      by_cases hfg : f = g
      · subst hfg
        rw [decomp_app_app hf hg ss ts] at hd
        exact absurd hd (by simp)
      · exact not_unifies_app_of_ne hfg θ

/-- Decomposing loses a node. -/
theorem eqnSize_decomp_lt {τ : S.Srt} {s t : Term S α τ} {eqs' : Eqns S α}
    (hd : Compute.decomp s t = some eqs') (rest : Eqns S α) :
    eqnSize (eqs' ++ rest) < eqnSize ((⟨τ, s, t⟩ : Rule S α) :: rest) := by
  cases s with
  | var y => simp [Compute.decomp] at hd
  | app f hf ss =>
    cases t with
    | var y => simp [Compute.decomp] at hd
    | app g hg ts =>
      by_cases hfg : f = g
      · subst hfg
        rw [decomp_app_app hf hg ss ts, Option.some.injEq] at hd
        subst hd
        exact eqnSize_decompose_lt (hf := hf) (hg := hg) rest
      · rw [decomp_app_app_of_ne hf hg ss ts hfg] at hd
        exact absurd hd (by simp)

end Decomp

section Elim

variable [DecidableEq (Sigma α)]

/-- **And a solution of one record agrees with the one-point substitution that record is.** -/
theorem substVar_comp {τ₀ : S.Srt} {x : α τ₀} {t : Term S α τ₀} {θ : Subst S α α}
    (h : θ τ₀ x = t.subst θ) (υ : S.Srt) (w : α υ) :
    ((Term.substVar x t) υ w).subst θ = θ υ w := by
  by_cases hw : (⟨υ, w⟩ : Sigma α) = ⟨τ₀, x⟩
  · obtain ⟨rfl, hz⟩ := Sigma.mk.injEq .. ▸ hw
    cases eq_of_heq hz
    rw [Term.substVar_self, ← h]
  · rw [Term.substVar_of_ne _ _ _ hw, Term.subst_var]

/-- **What a one-point substitution leaves of a term's variables**: the term it inserts, or the
variables that were there and are not the one it replaces. -/
theorem varFinset_subst_substVar {τ₀ : S.Srt} {x : α τ₀} {u : Term S α τ₀} {τ : S.Srt}
    {w : Term S α τ} {q : Sigma α} (hq : q ∈ (w.subst (Term.substVar x u)).varFinset) :
    q ∈ u.varFinset ∨ (q ∈ w.varFinset ∧ q ≠ ⟨τ₀, x⟩) := by
  rw [Term.varFinset_subst, Finset.mem_biUnion] at hq
  obtain ⟨p, hp, hqp⟩ := hq
  by_cases hpx : p = ⟨τ₀, x⟩
  · subst hpx
    rw [Term.substVar_self] at hqp
    exact Or.inl hqp
  · rw [Term.substVar_of_ne _ _ _ hpx, Term.varFinset_var, Finset.mem_singleton] at hqp
    subst hqp
    exact Or.inr ⟨hp, hpx⟩

/-- **The elimination step keeps the solutions.** The equation is traded for a record, and the
variable is removed from everything that is left: from the equations, because they are read after
the record, and from the images, because the records are triangular. -/
theorem elim_iff {τ₀ : S.Srt} {x : α τ₀} {u : Term S α τ₀} {rest : Eqns S α} {acc : Assoc S α}
    (θ : Subst S α α) :
    (UnifiesAll θ ((⟨τ₀, Term.var x, u⟩ : Rule S α) :: rest) ∧ Solves θ acc) ↔
      (UnifiesAll θ (rest.map (substEqn (Term.substVar x u))) ∧
        Solves θ ((⟨τ₀, x, u⟩ : (υ : S.Srt) × α υ × Term S α υ) ::
          Assoc.mapImg (Term.substVar x u) acc)) := by
  rw [unifiesAll_cons, solves_cons_iff]
  constructor
  · intro ⟨⟨hx, hrest⟩, hacc⟩
    have hx' : θ τ₀ x = u.subst θ := hx
    exact ⟨(unifiesAll_mapSubst_iff (substVar_comp hx') rest).mpr hrest, hx',
      (solves_mapImg_iff (substVar_comp hx') acc).mpr hacc⟩
  · intro ⟨hrest, hx, hacc⟩
    exact ⟨⟨hx, (unifiesAll_mapSubst_iff (substVar_comp hx) rest).mp hrest⟩,
      (solves_mapImg_iff (substVar_comp hx) acc).mp hacc⟩

/-! ## What the recursion maintains

The records are kept **reduced**: a recorded variable occurs neither in an image nor in an equation
still to be solved. Both halves are needed and each feeds the other — the images, because that is
what makes the answer's substitution idempotent; the equations, because that is what keeps the next
variable eliminated from being one already recorded.
-/

/-- **The records are reduced.** -/
structure Reduced (acc : Assoc S α) (eqs : Eqns S α) : Prop where
  /-- The domain has no repetitions. -/
  nodup : (Assoc.dom acc).Nodup
  /-- No recorded variable occurs in an image. -/
  img : ∀ q ∈ Assoc.dom acc, ∀ p ∈ acc, q ∉ p.2.2.varFinset
  /-- No recorded variable occurs in an equation left to solve. -/
  eqs : ∀ q ∈ Assoc.dom acc, ∀ e ∈ eqs, q ∉ e.2.1.varFinset ∧ q ∉ e.2.2.varFinset

@[simp] theorem reduced_nil (eqs : Eqns S α) : Reduced ([] : Assoc S α) eqs :=
  ⟨by simp, by simp, by simp⟩

theorem Reduced.tail {acc : Assoc S α} {e : Rule S α} {rest : Eqns S α}
    (h : Reduced acc (e :: rest)) : Reduced acc rest :=
  ⟨h.nodup, h.img, fun q hq e' he' => h.eqs q hq e' (List.mem_cons_of_mem _ he')⟩

/-- **And the elimination step keeps them reduced.** The variable being recorded passes the occurs
check, so it is gone from the image it is given; it is gone from the other images and from the
remaining equations because the one-point substitution removed it; and it was not recorded before,
because a recorded variable occurs in no equation and this one occurs in the equation it came
from. -/
theorem Reduced.elim {acc : Assoc S α} {τ : S.Srt} {s t : Term S α τ} {rest : Eqns S α}
    {x : α τ} {u : Term S α τ} (h : Reduced acc ((⟨τ, s, t⟩ : Rule S α) :: rest))
    (hv : varSide s t = some (x, u)) (hmem : (⟨τ, x⟩ : Sigma α) ∉ u.varFinset) :
    Reduced ((⟨τ, x, u⟩ : (υ : S.Srt) × α υ × Term S α υ) ::
      Assoc.mapImg (Term.substVar x u) acc) (rest.map (substEqn (Term.substVar x u))) := by
  have hhead : ∀ q ∈ Assoc.dom acc, q ∉ s.varFinset ∧ q ∉ t.varFinset :=
    fun q hq => h.eqs q hq _ (List.mem_cons_self ..)
  have hxu : ∀ q ∈ Assoc.dom acc, q ∉ u.varFinset := by
    intro q hq
    rcases varSide_mem hv with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact (hhead q hq).2
    · exact (hhead q hq).1
  have hxnot : (⟨τ, x⟩ : Sigma α) ∉ Assoc.dom acc := by
    intro hc
    rcases varSide_mem hv with ⟨hx, -⟩ | ⟨hx, -⟩
    · exact (hhead _ hc).1 hx
    · exact (hhead _ hc).2 hx
  refine ⟨?_, ?_, ?_⟩
  · simp only [Assoc.dom_cons, Assoc.dom_mapImg]
    exact List.nodup_cons.mpr ⟨hxnot, h.nodup⟩
  · intro q hq p hp
    simp only [Assoc.dom_cons, Assoc.dom_mapImg, List.mem_cons] at hq
    rcases List.mem_cons.mp hp with rfl | hp
    · rcases hq with rfl | hq
      · exact hmem
      · exact hxu q hq
    · simp only [Assoc.mapImg, List.mem_map] at hp
      obtain ⟨p₀, hp₀, rfl⟩ := hp
      intro hc
      rcases varFinset_subst_substVar hc with hcu | ⟨hcp, hcx⟩
      · rcases hq with rfl | hq
        · exact hmem hcu
        · exact hxu q hq hcu
      · rcases hq with rfl | hq
        · exact hcx rfl
        · exact h.img q hq p₀ hp₀ hcp
  · intro q hq e he
    simp only [Assoc.dom_cons, Assoc.dom_mapImg, List.mem_cons] at hq
    simp only [List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    have hq₀ : q ∉ e₀.2.1.varFinset ∧ q ∉ e₀.2.2.varFinset ∨ q = ⟨τ, x⟩ := by
      rcases hq with rfl | hq
      · exact Or.inr rfl
      · exact Or.inl (h.eqs q hq e₀ (List.mem_cons_of_mem _ he₀))
    have hqu : q ∉ u.varFinset := by
      rcases hq with rfl | hq
      · exact hmem
      · exact hxu q hq
    constructor
    · intro hc
      rcases varFinset_subst_substVar hc with hcu | ⟨hcp, hcx⟩
      · exact hqu hcu
      · rcases hq₀ with ⟨h₁, -⟩ | rfl
        · exact h₁ hcp
        · exact hcx rfl
    · intro hc
      rcases varFinset_subst_substVar hc with hcu | ⟨hcp, hcx⟩
      · exact hqu hcu
      · rcases hq₀ with ⟨-, h₂⟩ | rfl
        · exact h₂ hcp
        · exact hcx rfl

/-- **Reduced records are solved by the substitution they denote.** -/
theorem solves_toSubst_of_reduced {σ : Assoc S α} (h : Reduced σ ([] : Eqns S α)) :
    Solves (Assoc.toSubst σ) σ := by
  intro p hp
  have h₁ : Assoc.toSubst σ p.1 p.2.1 = p.2.2 :=
    Assoc.toSubst_of_find?_eq_some (Assoc.find?_eq_some_of_mem h.nodup hp)
  have h₂ : p.2.2.subst (Assoc.toSubst σ) = p.2.2 :=
    Term.subst_eq_self_of_eq_var fun q hq =>
      Assoc.toSubst_eq_var_of_not_mem_dom fun hc => h.img q hc p hp hq
  rw [h₁, h₂]

/-- Reading the equation through `varSide` adds no variables. -/
theorem eqnVars_varSide_subset {τ : S.Srt} {s t : Term S α τ} {x : α τ} {u : Term S α τ}
    (hv : varSide s t = some (x, u)) (rest : Eqns S α) :
    eqnVars ((⟨τ, Term.var x, u⟩ : Rule S α) :: rest)
      ⊆ eqnVars ((⟨τ, s, t⟩ : Rule S α) :: rest) := by
  intro p hp
  rw [eqnVars_cons] at hp ⊢
  rcases Finset.mem_union.mp hp with hp | hp
  · refine Finset.mem_union_left _ ?_
    rcases varSide_mem hv with ⟨hx, rfl⟩ | ⟨hx, rfl⟩
    · rcases Finset.mem_union.mp hp with hp | hp
      · rw [Rule.lhs, Term.varFinset_var, Finset.mem_singleton] at hp
        exact Finset.mem_union_left _ (hp ▸ hx)
      · exact Finset.mem_union_right _ hp
    · rcases Finset.mem_union.mp hp with hp | hp
      · rw [Rule.lhs, Term.varFinset_var, Finset.mem_singleton] at hp
        exact Finset.mem_union_right _ (hp ▸ hx)
      · exact Finset.mem_union_left _ hp
  · exact Finset.mem_union_right _ hp

theorem mem_eqnVars_head_left {τ : S.Srt} {s t : Term S α τ} {rest : Eqns S α} {q : Sigma α}
    (h : q ∈ s.varFinset) : q ∈ eqnVars ((⟨τ, s, t⟩ : Rule S α) :: rest) := by
  rw [eqnVars_cons]
  exact Finset.mem_union_left _ (Finset.mem_union_left _ h)

theorem mem_eqnVars_head_right {τ : S.Srt} {s t : Term S α τ} {rest : Eqns S α} {q : Sigma α}
    (h : q ∈ t.varFinset) : q ∈ eqnVars ((⟨τ, s, t⟩ : Rule S α) :: rest) := by
  rw [eqnVars_cons]
  exact Finset.mem_union_left _ (Finset.mem_union_right _ h)

theorem mem_eqnVars_tail {e : Rule S α} {rest : Eqns S α} {q : Sigma α}
    (h : q ∈ eqnVars rest) : q ∈ eqnVars (e :: rest) := by
  rw [eqnVars_cons]
  exact Finset.mem_union_right _ h

end Elim

section Measure

variable [DecidableEq (Sigma α)]

/-! ## The measure

§2.2's own: the number of distinct variables of the problem, and at equal variables its total
size. The development's existence proof is the same induction, which is why its measure lemmas are
reused verbatim here — only the bridge from `varSide` and `decomp` to the shapes they are stated at
is new. -/

/-- **The measure.** -/
def unifyMeas (eqs : Eqns S α) : Nat × Nat := ((eqnVars eqs).card, eqnSize eqs)

/-- The measure is lexicographic, and a step that keeps the variables within the old ones and loses
a node drops it. -/
theorem unifyMeas_lt_of_subset {eqs eqs' : Eqns S α} (hsub : eqnVars eqs' ⊆ eqnVars eqs)
    (hsize : eqnSize eqs' < eqnSize eqs) :
    Prod.Lex (· < ·) (· < ·) (unifyMeas eqs') (unifyMeas eqs) := by
  rcases lt_or_eq_of_le (Finset.card_le_card hsub) with h | h
  · exact Prod.Lex.left _ _ h
  · unfold unifyMeas
    rw [h]
    exact Prod.Lex.right _ hsize

/-- **Dropping a trivial equation drops the measure.** -/
theorem unifyMeas_drop (e : Rule S α) (rest : Eqns S α) :
    Prod.Lex (· < ·) (· < ·) (unifyMeas rest) (unifyMeas (e :: rest)) := by
  refine unifyMeas_lt_of_subset (by rw [eqnVars_cons]; exact Finset.subset_union_right) ?_
  rw [eqnSize_cons]
  have h₁ := Term.size_pos (Rule.lhs e)
  omega

/-- **Eliminating a variable drops it.** -/
theorem unifyMeas_elim {τ : S.Srt} {s t : Term S α τ} {x : α τ} {u : Term S α τ}
    (hv : varSide s t = some (x, u)) (hmem : (⟨τ, x⟩ : Sigma α) ∉ u.varFinset)
    (rest : Eqns S α) :
    Prod.Lex (· < ·) (· < ·) (unifyMeas (rest.map (substEqn (Term.substVar x u))))
      (unifyMeas ((⟨τ, s, t⟩ : Rule S α) :: rest)) :=
  Prod.Lex.left _ _ (lt_of_lt_of_le (card_eqnVars_lt_of_elim hmem rest)
    (Finset.card_le_card (eqnVars_varSide_subset hv rest)))

variable [DecidableEq S.Op]

/-- Decomposing adds no variable and loses a node. -/
theorem eqnVars_decomp_subset {τ : S.Srt} {s t : Term S α τ} {eqs' : Eqns S α}
    (hd : Compute.decomp s t = some eqs') (rest : Eqns S α) :
    eqnVars (eqs' ++ rest) ⊆ eqnVars ((⟨τ, s, t⟩ : Rule S α) :: rest) := by
  cases s with
  | var y => simp [Compute.decomp] at hd
  | app f hf ss =>
    cases t with
    | var y => simp [Compute.decomp] at hd
    | app g hg ts =>
      by_cases hfg : f = g
      · subst hfg
        rw [decomp_app_app hf hg ss ts, Option.some.injEq] at hd
        subst hd
        exact eqnVars_decompose_subset (hf := hf) (hg := hg) rest
      · rw [decomp_app_app_of_ne hf hg ss ts hfg] at hd
        exact absurd hd (by simp)

/-- **Decomposing drops it.** -/
theorem unifyMeas_decomp {τ : S.Srt} {s t : Term S α τ} {eqs' : Eqns S α}
    (hd : Compute.decomp s t = some eqs') (rest : Eqns S α) :
    Prod.Lex (· < ·) (· < ·) (unifyMeas (eqs' ++ rest))
      (unifyMeas ((⟨τ, s, t⟩ : Rule S α) :: rest)) :=
  unifyMeas_lt_of_subset (eqnVars_decomp_subset hd rest) (eqnSize_decomp_lt hd rest)

end Measure

section Recursion

variable [DecidableEq S.Op] [DecidableEq (Sigma α)]

/-! ## The recursion -/

/-- **Martelli–Montanari**, on a list of equations with the records made so far. -/
def unify : Eqns S α → Assoc S α → Answer S α
  | [], acc => .success acc
  | e :: rest, acc =>
    match _hv : varSide e.2.1 e.2.2 with
    | some (x, u) =>
      if _hmem : (⟨e.1, x⟩ : Sigma α) ∈ u.varFinset then
        (if u = Term.var x then unify rest acc else .fail)
      else
        unify (rest.map (substEqn (Term.substVar x u)))
          ((⟨e.1, x, u⟩ : (υ : S.Srt) × α υ × Term S α υ) ::
            Assoc.mapImg (Term.substVar x u) acc)
    | none =>
      match _hd : decomp e.2.1 e.2.2 with
      | some eqs' => unify (eqs' ++ rest) acc
      | none => .fail
termination_by eqs => unifyMeas eqs
decreasing_by
  all_goals simp_wf
  · exact unifyMeas_drop _ _
  · exact unifyMeas_elim _hv _hmem _
  · exact unifyMeas_decomp _hd _

@[simp] theorem unify_nil (acc : Assoc S α) : unify [] acc = .success acc := by
  rw [unify]

/-- The variable branch, at an equation written out. -/
theorem unify_varSide {τ : S.Srt} {s t : Term S α τ} {rest : Eqns S α}
    {acc : Assoc S α} {x : α τ} {u : Term S α τ} (h : varSide s t = some (x, u)) :
    unify ((⟨τ, s, t⟩ : Rule S α) :: rest) acc =
      if (⟨τ, x⟩ : Sigma α) ∈ u.varFinset then
        (if u = Term.var x then unify rest acc else .fail)
      else
        unify (rest.map (substEqn (Term.substVar x u)))
          ((⟨τ, x, u⟩ : (υ : S.Srt) × α υ × Term S α υ) ::
            Assoc.mapImg (Term.substVar x u) acc) := by
  rw [unify]
  split
  case h_1 x' u' heq =>
    rw [h, Option.some.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    rfl
  case h_2 heq =>
    rw [h] at heq
    cases heq

/-- The decomposition branch. -/
theorem unify_decomp {τ : S.Srt} {s t : Term S α τ} {rest : Eqns S α}
    {acc : Assoc S α} {eqs' : Eqns S α} (hv : varSide s t = none) (hd : decomp s t = some eqs') :
    unify ((⟨τ, s, t⟩ : Rule S α) :: rest) acc = unify (eqs' ++ rest) acc := by
  rw [unify]
  split
  case h_1 x' u' heq =>
    rw [hv] at heq
    cases heq
  case h_2 =>
    split
    case h_1 eqs'' heq =>
      rw [hd, Option.some.injEq] at heq
      subst heq
      rfl
    case h_2 heq =>
      rw [hd] at heq
      cases heq

/-- And the clash. -/
theorem unify_clash {τ : S.Srt} {s t : Term S α τ} {rest : Eqns S α}
    {acc : Assoc S α} (hv : varSide s t = none) (hd : decomp s t = none) :
    unify ((⟨τ, s, t⟩ : Rule S α) :: rest) acc = .fail := by
  rw [unify]
  split
  case h_1 x' u' heq =>
    rw [hv] at heq
    cases heq
  case h_2 =>
    split
    case h_1 eqs'' heq =>
      rw [hd] at heq
      cases heq
    case h_2 => rfl

/-- The branch that drops a trivial equation. -/
theorem unify_drop {τ : S.Srt} {s t : Term S α τ} {rest : Eqns S α}
    {acc : Assoc S α} {x : α τ} {u : Term S α τ} (hv : varSide s t = some (x, u))
    (heq : u = Term.var x) :
    unify ((⟨τ, s, t⟩ : Rule S α) :: rest) acc = unify rest acc := by
  rw [unify_varSide hv]
  simp [heq]

/-- The branch that fails the occurs check. -/
theorem unify_occurs {τ : S.Srt} {s t : Term S α τ} {rest : Eqns S α}
    {acc : Assoc S α} {x : α τ} {u : Term S α τ} (hv : varSide s t = some (x, u))
    (hmem : (⟨τ, x⟩ : Sigma α) ∈ u.varFinset) (hne : u ≠ Term.var x) :
    unify ((⟨τ, s, t⟩ : Rule S α) :: rest) acc = .fail := by
  rw [unify_varSide hv]
  simp [hmem, hne]

/-- And the branch that eliminates. -/
theorem unify_elim {τ : S.Srt} {s t : Term S α τ} {rest : Eqns S α}
    {acc : Assoc S α} {x : α τ} {u : Term S α τ} (hv : varSide s t = some (x, u))
    (hmem : (⟨τ, x⟩ : Sigma α) ∉ u.varFinset) :
    unify ((⟨τ, s, t⟩ : Rule S α) :: rest) acc =
      unify (rest.map (substEqn (Term.substVar x u)))
        ((⟨τ, x, u⟩ : (υ : S.Srt) × α υ × Term S α υ) ::
          Assoc.mapImg (Term.substVar x u) acc) := by
  rw [unify_varSide hv]
  simp [hmem]

/-- **The induction the algorithm runs**: one case per branch, each with the branch's premises and
the conclusion at the problem the branch continues with. Every statement about the unifier below is
this induction. -/
theorem unify_rec {motive : Eqns S α → Assoc S α → Prop}
    (hnil : ∀ acc, motive [] acc)
    (hdrop : ∀ {τ : S.Srt} {s t : Term S α τ} {rest : Eqns S α} {acc : Assoc S α} {x : α τ}
      {u : Term S α τ}, varSide s t = some (x, u) → u = Term.var x → motive rest acc →
      motive ((⟨τ, s, t⟩ : Rule S α) :: rest) acc)
    (hoccurs : ∀ {τ : S.Srt} {s t : Term S α τ} {rest : Eqns S α} {acc : Assoc S α} {x : α τ}
      {u : Term S α τ}, varSide s t = some (x, u) → (⟨τ, x⟩ : Sigma α) ∈ u.varFinset →
      u ≠ Term.var x → motive ((⟨τ, s, t⟩ : Rule S α) :: rest) acc)
    (helim : ∀ {τ : S.Srt} {s t : Term S α τ} {rest : Eqns S α} {acc : Assoc S α} {x : α τ}
      {u : Term S α τ}, varSide s t = some (x, u) → (⟨τ, x⟩ : Sigma α) ∉ u.varFinset →
      motive (rest.map (substEqn (Term.substVar x u)))
        ((⟨τ, x, u⟩ : (υ : S.Srt) × α υ × Term S α υ) :: Assoc.mapImg (Term.substVar x u) acc) →
      motive ((⟨τ, s, t⟩ : Rule S α) :: rest) acc)
    (hdecomp : ∀ {τ : S.Srt} {s t : Term S α τ} {rest : Eqns S α} {acc : Assoc S α}
      {eqs' : Eqns S α}, varSide s t = none → decomp s t = some eqs' →
      motive (eqs' ++ rest) acc → motive ((⟨τ, s, t⟩ : Rule S α) :: rest) acc)
    (hclash : ∀ {τ : S.Srt} {s t : Term S α τ} {rest : Eqns S α} {acc : Assoc S α},
      varSide s t = none → decomp s t = none → motive ((⟨τ, s, t⟩ : Rule S α) :: rest) acc) :
    ∀ (eqs : Eqns S α) (acc : Assoc S α), motive eqs acc
  | [], acc => hnil acc
  | ⟨τ, s, t⟩ :: rest, acc => by
    cases hv : varSide s t with
    | some xu =>
      obtain ⟨x, u⟩ := xu
      by_cases hmem : (⟨τ, x⟩ : Sigma α) ∈ u.varFinset
      · by_cases heq : u = Term.var x
        · exact hdrop hv heq (unify_rec hnil hdrop hoccurs helim hdecomp hclash rest acc)
        · exact hoccurs hv hmem heq
      · exact helim hv hmem (unify_rec hnil hdrop hoccurs helim hdecomp hclash _ _)
    | none =>
      cases hd : decomp s t with
      | some eqs' => exact hdecomp hv hd (unify_rec hnil hdrop hoccurs helim hdecomp hclash _ acc)
      | none => exact hclash hv hd
termination_by eqs _ => unifyMeas eqs
decreasing_by
  all_goals first
    | exact unifyMeas_drop _ _
    | exact unifyMeas_elim ‹_› ‹_› _
    | exact unifyMeas_decomp ‹_› _

/-! ## What the recursion preserves

One statement, in both directions: the problem's solutions and the answer's are the same. The
forward direction is what makes the answer *unify* — it is the identity substitution of the answer,
read backwards — and the backward direction is what makes it **most general**, since an arbitrary
unifier of the problem is then a solution of the records, which is `Mgu.general` verbatim.
-/

/-- **The recursion keeps the solutions.** -/
theorem unify_iff : ∀ (eqs : Eqns S α) (acc : Assoc S α), ∀ σ : Assoc S α,
    unify eqs acc = .success σ →
      ∀ θ : Subst S α α, (UnifiesAll θ eqs ∧ Solves θ acc) ↔ Solves θ σ := by
  refine unify_rec ?_ ?_ ?_ ?_ ?_ ?_
  · intro acc σ h
    rw [unify_nil] at h
    obtain rfl : acc = σ := by injection h
    exact fun θ => ⟨fun hs => hs.2, fun hs => ⟨fun e he => absurd he (by simp), hs⟩⟩
  · intro τ s t rest acc x u hv heq ih σ h θ
    rw [unify_drop hv heq] at h
    subst heq
    rw [← ih σ h θ, unifiesAll_cons, unifies_varSide hv θ]
    exact and_congr_left fun _ => and_iff_right rfl
  · intro τ s t rest acc x u hv hmem hne σ h
    rw [unify_occurs hv hmem hne] at h
    exact absurd h (by simp)
  · intro τ s t rest acc x u hv hmem ih σ h θ
    rw [unify_elim hv hmem] at h
    rw [← ih σ h θ, ← elim_iff θ, unifiesAll_cons, unifiesAll_cons, unifies_varSide hv θ]
  · intro τ s t rest acc eqs' hv hd ih σ h θ
    rw [unify_decomp hv hd] at h
    rw [← ih σ h θ, unifiesAll_cons, unifiesAll_append, unifiesAll_decomp hd θ, and_assoc]
  · intro τ s t rest acc hv hd σ h
    rw [unify_clash hv hd] at h
    exact absurd h (by simp)

/-- **A variable of a decomposed equation is a variable of the equation it came from.** -/
theorem varFinset_decomp {τ : S.Srt} {s t : Term S α τ} {eqs' : Eqns S α}
    (h : decomp s t = some eqs') {e : Rule S α} (he : e ∈ eqs') {q : Sigma α} :
    (q ∈ e.2.1.varFinset → q ∈ s.varFinset) ∧ (q ∈ e.2.2.varFinset → q ∈ t.varFinset) := by
  cases s with
  | var y => simp [decomp] at h
  | app f hf ss =>
    cases t with
    | var y => simp [decomp] at h
    | app g hg ts =>
      by_cases hfg : f = g
      · subst hfg
        rw [decomp_app_app hf hg ss ts, Option.some.injEq] at h
        subst h
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
        constructor
        · intro hq
          rw [Term.varFinset_app]
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hq⟩
        · intro hq
          rw [Term.varFinset_app]
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hq⟩
      · rw [decomp_app_app_of_ne hf hg ss ts hfg] at h
        exact absurd h (by simp)

theorem Reduced.decomp {acc : Assoc S α} {τ : S.Srt} {s t : Term S α τ} {rest eqs' : Eqns S α}
    (h : Reduced acc ((⟨τ, s, t⟩ : Rule S α) :: rest)) (hd : Compute.decomp s t = some eqs') :
    Reduced acc (eqs' ++ rest) := by
  refine ⟨h.nodup, h.img, fun q hq e he => ?_⟩
  rcases List.mem_append.mp he with he | he
  · obtain ⟨hs, ht⟩ := h.eqs q hq _ (List.mem_cons_self ..)
    exact ⟨fun hc => hs ((varFinset_decomp hd he).1 hc),
      fun hc => ht ((varFinset_decomp hd he).2 hc)⟩
  · exact h.eqs q hq e (List.mem_cons_of_mem _ he)

/-- **The recursion keeps the records reduced.** -/
theorem unify_reduced : ∀ (eqs : Eqns S α) (acc : Assoc S α), ∀ σ : Assoc S α,
    Reduced acc eqs → unify eqs acc = .success σ → Reduced σ ([] : Eqns S α) := by
  refine unify_rec ?_ ?_ ?_ ?_ ?_ ?_
  · intro acc σ hinv h
    rw [unify_nil] at h
    obtain rfl : acc = σ := by injection h
    exact hinv
  · intro τ s t rest acc x u hv heq ih σ hinv h
    rw [unify_drop hv heq] at h
    exact ih σ hinv.tail h
  · intro τ s t rest acc x u hv hmem hne σ _ h
    rw [unify_occurs hv hmem hne] at h
    exact absurd h (by simp)
  · intro τ s t rest acc x u hv hmem ih σ hinv h
    rw [unify_elim hv hmem] at h
    exact ih σ (hinv.elim hv hmem) h
  · intro τ s t rest acc eqs' hv hd ih σ hinv h
    rw [unify_decomp hv hd] at h
    exact ih σ (hinv.decomp hd) h
  · intro τ s t rest acc hv hd σ _ h
    rw [unify_clash hv hd] at h
    exact absurd h (by simp)

/-! ## The answer, read as a substitution

Reduced records need no unfolding, and that is exactly what makes the three statements below go
through: the substitution they denote solves them, so by the forward direction of `unify_iff` it
unifies; and any unifier solves them too, so by the backward direction it factors through — which
is `Mgu`, and with it idempotence, since an mgu is idempotent (`Mgu.idempotent`).
-/

/-- **The unifier is right**: what it answers is a most general unifier of the problem — and so, by
`Mgu.idempotent`, an idempotent one. -/
theorem unify_mgu {eqs : Eqns S α} {σ : Assoc S α}
    (h : unify eqs [] = .success σ) : Mgu (Assoc.toSubst σ) eqs := by
  have hred := unify_reduced eqs [] σ (reduced_nil eqs) h
  have hiff := unify_iff eqs [] σ h
  refine ⟨((hiff (Assoc.toSubst σ)).mpr (solves_toSubst_of_reduced hred)).1, ?_⟩
  intro θ hθ τ x
  have hs : Solves θ σ := (hiff θ).mp ⟨hθ, solves_nil θ⟩
  by_cases hx : (⟨τ, x⟩ : Sigma α) ∈ Assoc.dom σ
  · rw [Assoc.dom, List.mem_map] at hx
    obtain ⟨p, hp, hpx⟩ := hx
    obtain ⟨rfl, hz⟩ := Sigma.mk.injEq .. ▸ hpx
    cases eq_of_heq hz
    rw [Assoc.toSubst_of_find?_eq_some (Assoc.find?_eq_some_of_mem hred.nodup hp)]
    exact hs p hp
  · rw [Assoc.toSubst_eq_var_of_not_mem_dom hx, Term.subst_var]

/-! ## When it fails

The second half of the specification: `fail` is a claim about *all* substitutions, which is what
the chapter's two failure lemmas supply — a clash of head symbols (`not_unifies_app_of_ne`) and the
occurs check (`not_unifies_var_of_mem`).
-/

/-- **A failure is a proof that there is no unifier.** -/
theorem unify_fail : ∀ (eqs : Eqns S α) (acc : Assoc S α),
    unify eqs acc = .fail → ∀ θ : Subst S α α, ¬ (UnifiesAll θ eqs ∧ Solves θ acc) := by
  refine unify_rec ?_ ?_ ?_ ?_ ?_ ?_
  · intro acc h
    rw [unify_nil] at h
    exact absurd h (by simp)
  · intro τ s t rest acc x u hv heq ih h
    rw [unify_drop hv heq] at h
    rintro θ ⟨hu, hacc⟩
    exact ih h θ ⟨(unifiesAll_cons.mp hu).2, hacc⟩
  · intro τ s t rest acc x u hv hmem hne _
    rintro θ ⟨hu, -⟩
    exact not_unifies_var_of_mem hmem hne θ
      ((unifies_varSide hv θ).mp (unifiesAll_cons.mp hu).1)
  · intro τ s t rest acc x u hv hmem ih h
    rw [unify_elim hv hmem] at h
    intro θ hθ
    refine ih h θ ((elim_iff θ).mp ?_)
    rw [unifiesAll_cons, ← unifies_varSide hv θ, ← unifiesAll_cons]
    exact hθ
  · intro τ s t rest acc eqs' hv hd ih h
    rw [unify_decomp hv hd] at h
    rintro θ ⟨hu, hacc⟩
    refine ih h θ ⟨?_, hacc⟩
    rw [unifiesAll_append]
    exact ⟨(unifiesAll_decomp hd θ).mp (unifiesAll_cons.mp hu).1,
      (unifiesAll_cons.mp hu).2⟩
  · intro τ s t rest acc hv hd _
    rintro θ ⟨hu, -⟩
    exact not_unifies_of_decomp_eq_none hv hd θ (unifiesAll_cons.mp hu).1

/-! ## §4.1's two conventions

`Mgu` is not all the rules ask of the unifier they record. §4.1 adds that it "ne crée jamais de
variables", in two halves: its **support** lies inside the problem's variables, and so do its
**images**. Neither follows from `Mgu` — an mgu may rename to variables of its own choosing — so
both are properties of *this* algorithm, and both come from the same invariant: no step invents a
variable.

The other two conventions do follow from `Mgu`, and the development proves it: every node of an
image is an instance of a node of the problem (`MguClosed.of_mgu`), and the symbols they use
(`Mgu.eqnOccursOp_of_occurs`).
-/

/-- **A sub-problem without a unifier forces the whole without one.** Adding equations can only
make a unification problem harder, so failure on a sublist is failure outright. This is what lets an
enumerator prune a *partial* choice: the `Context` rules branch on a choice of environment rule per
hole, and the product is `card(Φ)` to the power of the number of holes, where today every
combination is built and only then unified (`context₂At`, `context₁AtData`). Testing one hole's own
equation as the product grows cuts the branch at the first hole that cannot match. -/
theorem unify_fail_of_subset {sub whole : Eqns S α} (hsub : ∀ e ∈ sub, e ∈ whole)
    (h : unify sub [] = .fail) : unify whole [] = .fail := by
  cases hw : unify whole [] with
  | fail => rfl
  | success σ =>
    refine absurd ⟨fun e he => (unify_mgu hw).unifies e (hsub e he), solves_nil _⟩
      (unify_fail sub [] h (Assoc.toSubst σ))

/-- **No step invents a variable**: whatever the answer mentions, in a domain or in an image, is a
variable of the problem or one the records it started from already mentioned. -/
theorem unify_vars : ∀ (eqs : Eqns S α) (acc : Assoc S α), ∀ σ : Assoc S α,
    unify eqs acc = .success σ →
      (∀ q ∈ Assoc.dom σ, q ∈ Assoc.dom acc ∨ q ∈ eqnVars eqs) ∧
      (∀ p ∈ σ, ∀ q ∈ p.2.2.varFinset,
        (∃ p₀ ∈ acc, q ∈ p₀.2.2.varFinset) ∨ q ∈ eqnVars eqs) := by
  refine unify_rec ?_ ?_ ?_ ?_ ?_ ?_
  · intro acc σ h
    rw [unify_nil] at h
    obtain rfl : acc = σ := by injection h
    exact ⟨fun q hq => Or.inl hq, fun p hp q hq => Or.inl ⟨p, hp, hq⟩⟩
  · intro τ s t rest acc x u hv heq ih σ h
    rw [unify_drop hv heq] at h
    obtain ⟨h₁, h₂⟩ := ih σ h
    exact ⟨fun q hq => (h₁ q hq).imp id mem_eqnVars_tail,
      fun p hp q hq => (h₂ p hp q hq).imp id mem_eqnVars_tail⟩
  · intro τ s t rest acc x u hv hmem hne σ h
    rw [unify_occurs hv hmem hne] at h
    exact absurd h (by simp)
  · intro τ s t rest acc x u hv hmem ih σ h
    rw [unify_elim hv hmem] at h
    obtain ⟨h₁, h₂⟩ := ih σ h
    have hsub : ∀ q ∈ eqnVars (rest.map (substEqn (Term.substVar x u))),
        q ∈ eqnVars ((⟨τ, s, t⟩ : Rule S α) :: rest) := fun q hq =>
      eqnVars_varSide_subset hv rest
        (Finset.mem_of_mem_erase (eqnVars_map_substEqn_subset hmem rest hq))
    have hxmem : (⟨τ, x⟩ : Sigma α) ∈ eqnVars ((⟨τ, s, t⟩ : Rule S α) :: rest) := by
      rcases varSide_mem hv with ⟨hx, -⟩ | ⟨hx, -⟩
      · exact mem_eqnVars_head_left hx
      · exact mem_eqnVars_head_right hx
    have humem : ∀ q ∈ u.varFinset, q ∈ eqnVars ((⟨τ, s, t⟩ : Rule S α) :: rest) := by
      intro q hq
      rcases varSide_mem hv with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact mem_eqnVars_head_right hq
      · exact mem_eqnVars_head_left hq
    refine ⟨fun q hq => ?_, fun p hp q hq => ?_⟩
    · rcases h₁ q hq with hc | hc
      · simp only [Assoc.dom_cons, Assoc.dom_mapImg, List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact Or.inr hxmem
        · exact Or.inl hc
      · exact Or.inr (hsub q hc)
    · rcases h₂ p hp q hq with ⟨p₀, hp₀, hq₀⟩ | hc
      · rcases List.mem_cons.mp hp₀ with rfl | hp₀
        · exact Or.inr (humem q hq₀)
        · simp only [Assoc.mapImg, List.mem_map] at hp₀
          obtain ⟨p₁, hp₁, rfl⟩ := hp₀
          rcases varFinset_subst_substVar hq₀ with hcu | ⟨hcp, -⟩
          · exact Or.inr (humem q hcu)
          · exact Or.inl ⟨p₁, hp₁, hcp⟩
      · exact Or.inr (hsub q hc)
  · intro τ s t rest acc eqs' hv hd ih σ h
    rw [unify_decomp hv hd] at h
    obtain ⟨h₁, h₂⟩ := ih σ h
    exact ⟨fun q hq => (h₁ q hq).imp id fun hc => eqnVars_decomp_subset hd rest hc,
      fun p hp q hq => (h₂ p hp q hq).imp id fun hc => eqnVars_decomp_subset hd rest hc⟩
  · intro τ s t rest acc hv hd σ h
    rw [unify_clash hv hd] at h
    exact absurd h (by simp)

/-- **Everything the answer records is a variable of the problem**, which is `SuppIn` read at the
domain. -/
theorem unify_dom_subset {eqs : Eqns S α} {σ : Assoc S α}
    (h : unify eqs [] = .success σ) {q : Sigma α} (hq : q ∈ Assoc.dom σ) : q ∈ eqnVars eqs := by
  rcases (unify_vars eqs [] σ h).1 q hq with hc | hc
  · exact absurd hc (by simp)
  · exact hc

/-- **The domain mentions no variable twice**, so it is the `xs` a rule may record. -/
theorem unify_dom_nodup {eqs : Eqns S α} {σ : Assoc S α}
    (h : unify eqs [] = .success σ) : (Assoc.dom σ).Nodup :=
  (unify_reduced eqs [] σ (reduced_nil eqs) h).nodup

/-- **The images avoid the domain**: idempotence read on the data, and the half of `hμimg` that the
rules which record a unifier ask for without testing it. -/
theorem unify_img_not_mem_dom {eqs : Eqns S α} {σ : Assoc S α}
    (h : unify eqs [] = .success σ) {p : Sigma α} (hp : p ∈ Assoc.dom σ)
    {q : Sigma α} (hq : q ∈ (Assoc.toSubst σ p.1 p.2).varFinset) : q ∉ Assoc.dom σ := by
  have hred := unify_reduced eqs [] σ (reduced_nil eqs) h
  rw [Assoc.dom, List.mem_map] at hp
  obtain ⟨p₀, hp₀, rfl⟩ := hp
  rw [Assoc.toSubst_of_find?_eq_some (Assoc.find?_eq_some_of_mem hred.nodup hp₀)] at hq
  exact fun hc => hred.img _ hc p₀ hp₀ hq

/-- **The answer moves everything it records**: an entry binding a variable to itself would be a
record for nothing, and the occurs check is what rules it out. -/
theorem unify_moves_dom {eqs : Eqns S α} {σ : Assoc S α}
    (h : unify eqs [] = .success σ) {p : Sigma α} (hp : p ∈ Assoc.dom σ) :
    Assoc.toSubst σ p.1 p.2 ≠ Term.var p.2 := by
  intro hc
  exact unify_img_not_mem_dom h hp (by rw [hc]; simp) hp

/-! ### The matching case

A `Context` step's problem is a *matching* problem: each left side is a term of the rewrite rule,
each right side the value an environment rule computes, and when the step's premise `hμfix` has its
hypothesis the two are related by a common matcher `lᵢν = tᵢ` which fixes every variable of the
system, the rule's being fresh. What the rule then needs of the unifier it records is that it move
no variable of the system either — and that is a property of *this* algorithm rather than of most
generality: `varSide` prefers the **left** side's variable.
-/

/-- **On a matching problem the algorithm records only variables the matcher moves.** The induction
carries the matcher unchanged: eliminating `x ↦ u` composes with it to itself, `u` being the
matcher's own image of `x`. The orientation then reads off the three branches — a left side that is
a variable the matcher fixes faces itself and the equation is dropped; a left side that is an
application faces an application, the matcher fixing the right side, and the equation decomposes;
and a right side that is a variable is a variable *of the system*, so the branch that would record
it is the one just dropped. -/
theorem unify_dom_notMem_of_match {V : Set (Sigma α)} {ν : Subst S α α}
    (hνfix : ∀ p ∈ V, ν p.1 p.2 = Term.var p.2) :
    ∀ (eqs : Eqns S α) (acc : Assoc S α), ∀ σ : Assoc S α, unify eqs acc = .success σ →
      UnifiesAll ν eqs → (∀ e ∈ eqs, ∀ p ∈ e.2.2.varFinset, p ∈ V) →
      (∀ p ∈ Assoc.dom acc, p ∉ V) → ∀ p ∈ Assoc.dom σ, p ∉ V := by
  -- the side facts every branch reads off the head equation
  have hhead : ∀ {τ : S.Srt} {s t : Term S α τ} {rest : Eqns S α},
      UnifiesAll ν (⟨τ, s, t⟩ :: rest) →
      (∀ e ∈ ((⟨τ, s, t⟩ : Rule S α) :: rest), ∀ p ∈ e.2.2.varFinset, p ∈ V) →
      s.subst ν = t.subst ν ∧ (∀ p ∈ t.varFinset, p ∈ V) ∧ t.subst ν = t ∧ UnifiesAll ν rest ∧
        ∀ e ∈ rest, ∀ p ∈ e.2.2.varFinset, p ∈ V := by
    intro τ s t rest hν hrhs
    have hrhse : ∀ p ∈ t.varFinset, p ∈ V := hrhs ⟨τ, s, t⟩ (List.mem_cons_self ..)
    exact ⟨hν ⟨τ, s, t⟩ (List.mem_cons_self ..), hrhse,
      Term.subst_eq_self_of_eq_var fun p hp => hνfix p (hrhse p hp),
      fun e he => hν e (List.mem_cons_of_mem _ he), fun e he => hrhs e (List.mem_cons_of_mem _ he)⟩
  -- the variable the variable branch records comes from the left side, the right side being a
  -- term of the system: were it the right side's, it would be a variable the matcher fixes
  have hleft : ∀ {τ : S.Srt} {s t : Term S α τ} {x : α τ} {u : Term S α τ},
      varSide s t = some (x, u) → s.subst ν = t.subst ν → (∀ p ∈ t.varFinset, p ∈ V) →
      s = Term.var x ∧ t = u := by
    intro τ s t x u hv hνe hrhse
    cases s with
    | var y =>
      rw [show varSide (Term.var y) t = some (y, t) from rfl, Option.some.injEq,
        Prod.mk.injEq] at hv
      exact ⟨by rw [hv.1], hv.2⟩
    | app f hf ss =>
      cases t with
      | var z =>
        have hzV : (⟨τ, z⟩ : Sigma α) ∈ V := hrhse ⟨τ, z⟩ (by simp)
        rw [Term.subst_var, hνfix ⟨τ, z⟩ hzV, Term.subst_app] at hνe
        exact absurd hνe (by simp)
      | app g hg ts =>
        rw [show varSide (Term.app f hf ss) (Term.app g hg ts) = none from rfl] at hv
        exact absurd hv (by simp)
  refine unify_rec ?_ ?_ ?_ ?_ ?_ ?_
  · intro acc σ h _ _ hacc
    rw [unify_nil, Answer.success.injEq] at h
    subst h
    exact hacc
  · intro τ s t rest acc x u hv heq ih σ h hν hrhs hacc
    obtain ⟨-, -, -, hrest, hrhsrest⟩ := hhead hν hrhs
    rw [unify_drop hv heq] at h
    exact ih σ h hrest hrhsrest hacc
  · intro τ s t rest acc x u hv hmem hne σ h _ _ _
    rw [unify_occurs hv hmem hne] at h
    exact absurd h (by simp)
  · intro τ s t rest acc x u hv hmem ih σ h hν hrhs hacc
    obtain ⟨hνe, hrhse, htfix, hrest, hrhsrest⟩ := hhead hν hrhs
    obtain ⟨rfl, rfl⟩ := hleft hv hνe hrhse
    rw [Term.subst_var, htfix] at hνe
    rw [unify_elim hv hmem] at h
    refine ih σ h
      ((unifiesAll_mapSubst_iff (substVar_comp (by rw [hνe, htfix])) rest).mpr hrest)
      (fun e he p hp => ?_) (fun p hp => ?_)
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      rcases varFinset_subst_substVar hp with hc | ⟨hc, -⟩
      · exact hrhse p hc
      · exact hrhsrest e' he' p hc
    · rw [Assoc.dom_cons, Assoc.dom_mapImg, List.mem_cons] at hp
      rcases hp with rfl | hp
      · -- the matcher fixes no variable the branch records: `x ≟ x` would have been dropped
        intro hxV
        have ht : t = Term.var x := by rw [← hνe, hνfix ⟨τ, x⟩ hxV]
        exact hmem (by rw [ht]; simp)
      · exact hacc p hp
  · intro τ s t rest acc eqs' hv hd ih σ h hν hrhs hacc
    obtain ⟨hνe, hrhse, -, hrest, hrhsrest⟩ := hhead hν hrhs
    rw [unify_decomp hv hd] at h
    refine ih σ h (fun e he => ?_) (fun e he p hp => ?_) hacc
    · rcases List.mem_append.mp he with he | he
      · exact (unifiesAll_decomp hd ν).mp hνe e he
      · exact hrest e he
    · rcases List.mem_append.mp he with he | he
      · exact hrhse p ((varFinset_decomp hd he).2 hp)
      · exact hrhsrest e he p hp
  · intro τ s t rest acc hv hd σ h _ _ _
    rw [unify_clash hv hd] at h
    exact absurd h (by simp)

/-- **The unifier's specification**, which is `exists_mgu`'s conclusion made computable: a most
general — hence idempotent — unifier, with §4.1's two conventions on its support and its images,
every node of an image an instance of a node of the problem, and the symbols it is allowed to
use. -/
theorem unify_spec {eqs : Eqns S α} {σ : Assoc S α}
    (h : unify eqs [] = .success σ) :
    Mgu (Assoc.toSubst σ) eqs ∧ (Assoc.toSubst σ).SuppIn (eqnVars eqs) ∧
      (Assoc.toSubst σ).ImgIn (eqnVars eqs) ∧ MguClosed (Assoc.toSubst σ) eqs ∧
      ∀ (p : Sigma α) (f : S.Op), Occurs f (Assoc.toSubst σ p.1 p.2) → EqnOccursOp f eqs := by
  obtain ⟨hdom, himg⟩ := unify_vars eqs [] σ h
  have hmgu := unify_mgu h
  have hdom' : ∀ q ∈ Assoc.dom σ, q ∈ eqnVars eqs := by
    intro q hq
    rcases hdom q hq with hc | hc
    · exact absurd hc (by simp)
    · exact hc
  refine ⟨hmgu, fun p hp => ?_, fun p hp q hq => ?_, MguClosed.of_mgu hmgu,
    fun _ _ hf => hmgu.eqnOccursOp_of_occurs hf⟩
  · exact Assoc.toSubst_eq_var_of_not_mem_dom fun hc => hp (hdom' p hc)
  · cases hf : Assoc.find? σ p.1 p.2 with
    | none =>
      rw [Assoc.toSubst_eq_var_of_not_mem_dom (Assoc.not_mem_dom_of_find?_eq_none hf),
        Term.varFinset_var, Finset.mem_singleton] at hq
      exact hq ▸ hp
    | some w =>
      rw [Assoc.toSubst_of_find?_eq_some hf] at hq
      rcases himg ⟨p.1, p.2, w⟩ (Assoc.mem_of_find?_eq_some hf) q hq with ⟨p₀, hp₀, -⟩ | hc
      · exact absurd hp₀ (by simp)
      · exact hc

end Recursion

/-! ## The unifier under a renaming of the variables

Where the oracle commutes with an invertible renaming of the variables (`Compute/Rewrite.lean`), so
does the unifier, and for the same reason: every branch of Martelli–Montanari is chosen by the
**shape** of the equation it looks at, and a renaming does not touch a shape. So the two runs take
the same branches, fail in the same place, and record the same variables **in the same order**.

That last clause is what the search's completeness needs beyond the answer's substitution: a rule
that unifies keeps its records as a *list*, and the covering of such a rule has to compare the
derivation's list with the enumerator's, read at a renamed system.
-/

section Renaming

variable {ρ σ : ∀ τ : S.Srt, α τ → α τ}

/-- A renaming of the variables, on an equation list. -/
def eqnsRen (ρ : ∀ τ : S.Srt, α τ → α τ) (eqs : Eqns S α) : Eqns S α :=
  eqs.map (substEqn fun υ y => Term.var (ρ υ y))

/-- On the records. -/
def Assoc.ren (ρ : ∀ τ : S.Srt, α τ → α τ) (acc : Assoc S α) : Assoc S α :=
  acc.map fun p => ⟨p.1, ρ p.1 p.2.1, p.2.2.subst fun υ y => Term.var (ρ υ y)⟩

/-- And on an answer. -/
def Answer.ren (ρ : ∀ τ : S.Srt, α τ → α τ) : Answer S α → Answer S α
  | .success a => .success (Assoc.ren ρ a)
  | .fail => .fail

/-- **The variables the records are about rename with them, in order** — which is the reading the
coverings of the rules that unify take. -/
@[simp] theorem Assoc.dom_ren (ρ : ∀ τ : S.Srt, α τ → α τ) (acc : Assoc S α) :
    Assoc.dom (Assoc.ren ρ acc) =
      (Assoc.dom acc).map fun p => (⟨p.1, ρ p.1 p.2⟩ : Sigma α) := by
  simp [Assoc.dom, Assoc.ren, List.map_map]

@[simp] theorem eqnsRen_nil (ρ : ∀ τ : S.Srt, α τ → α τ) :
    eqnsRen ρ ([] : Eqns S α) = [] := rfl

@[simp] theorem eqnsRen_cons (ρ : ∀ τ : S.Srt, α τ → α τ) (e : Rule S α) (rest : Eqns S α) :
    eqnsRen ρ (e :: rest) = substEqn (fun υ y => Term.var (ρ υ y)) e :: eqnsRen ρ rest := rfl

@[simp] theorem eqnsRen_append (ρ : ∀ τ : S.Srt, α τ → α τ) (eqs eqs' : Eqns S α) :
    eqnsRen ρ (eqs ++ eqs') = eqnsRen ρ eqs ++ eqnsRen ρ eqs' := List.map_append ..

/-- Which side of an equation is a variable does not change. -/
theorem varSide_ren {τ : S.Srt} (s t : Term S α τ) :
    varSide (s.subst fun υ y => Term.var (ρ υ y)) (t.subst fun υ y => Term.var (ρ υ y))
      = (varSide s t).map fun q =>
          (ρ τ q.1, q.2.subst fun υ y => Term.var (ρ υ y)) := by
  cases s with
  | var x => cases t <;> rfl
  | app f hf ss => cases t <;> rfl

/-- And a trivial equation is one on either side. -/
theorem subst_eq_var_ren_iff (hinv : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x) {τ : S.Srt}
    {x : α τ} {u : Term S α τ} :
    (u.subst fun υ y => Term.var (ρ υ y)) = Term.var (ρ τ x) ↔ u = Term.var x := by
  refine ⟨fun h => ?_, fun h => by rw [h]; rfl⟩
  cases u with
  | var y =>
    simp only [Term.subst_var, Term.var.injEq] at h
    rw [Term.var.injEq, ← hinv τ y, h, hinv]
  | app f hf ts => exact absurd h (by simp)

section RenDecomp

variable [DecidableEq S.Op]

/-- Nor does the decomposition of two applications. -/
theorem decomp_ren {τ : S.Srt} (s t : Term S α τ) :
    decomp (s.subst fun υ y => Term.var (ρ υ y)) (t.subst fun υ y => Term.var (ρ υ y))
      = (decomp s t).map (eqnsRen ρ) := by
  cases s with
  | var x => cases t <;> rfl
  | app f hf ss =>
    cases t with
    | var y => rfl
    | app g hg ts =>
      by_cases hfg : f = g
      · subst hfg
        rw [Term.subst_app, Term.subst_app, decomp_app_app, decomp_app_app]
        simp only [Option.map_some, eqnsRen, List.map_ofFn]
        rfl
      · rw [Term.subst_app, Term.subst_app, decomp_app_app_of_ne hf hg _ _ hfg,
          decomp_app_app_of_ne hf hg ss ts hfg]
        rfl

end RenDecomp

section RenTerm

variable [DecidableEq (Sigma α)]

/-- Eliminating a variable commutes with the renaming. -/
theorem subst_substVar_ren (hinv : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x) {υ₀ : S.Srt}
    (x : α υ₀) (u : Term S α υ₀) {τ : S.Srt} (t : Term S α τ) :
    (t.subst (Term.substVar x u)).subst (fun υ y => Term.var (ρ υ y))
      = (t.subst fun υ y => Term.var (ρ υ y)).subst
          (Term.substVar (ρ υ₀ x) (u.subst fun υ y => Term.var (ρ υ y))) := by
  rw [Term.subst_subst, Term.subst_subst]
  refine Term.subst_congr fun q _ => ?_
  by_cases hx : q = (⟨υ₀, x⟩ : Sigma α)
  · subst hx
    simp
  · rw [Term.substVar_of_ne _ _ _ hx]
    simp only [Term.subst_var]
    refine (Term.substVar_of_ne _ _ _ fun hc => hx ?_).symm
    obtain ⟨τ', y⟩ := q
    simp only [Sigma.mk.injEq] at hc ⊢
    obtain ⟨rfl, hc⟩ := hc
    exact ⟨rfl, heq_of_eq (by rw [← hinv _ y, eq_of_heq hc, hinv])⟩

/-- The occurs check is the same check. -/
theorem mem_varFinset_ren_iff (hinv : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x) {τ : S.Srt}
    {x : α τ} {u : Term S α τ} :
    (⟨τ, ρ τ x⟩ : Sigma α) ∈ (u.subst fun υ y => Term.var (ρ υ y)).varFinset
      ↔ (⟨τ, x⟩ : Sigma α) ∈ u.varFinset := by
  rw [Term.varFinset_subst]
  simp only [Finset.mem_biUnion, Term.varFinset_var, Finset.mem_singleton]
  refine ⟨fun ⟨q, hq, hqe⟩ => ?_, fun h => ⟨⟨τ, x⟩, h, rfl⟩⟩
  obtain ⟨τ', y⟩ := q
  simp only [Sigma.mk.injEq] at hqe
  obtain ⟨rfl, hqe⟩ := hqe
  obtain rfl : y = x := by rw [← hinv _ y, ← eq_of_heq hqe, hinv]
  exact hq

end RenTerm

section RenUnify

variable [DecidableEq S.Op] [DecidableEq (Sigma α)]

/-- **The unifier commutes with an invertible renaming of the variables**: the same branches, the
same answer, and the records in the same order. -/
theorem unify_ren (hinv : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x) :
    ∀ (eqs : Eqns S α) (acc : Assoc S α),
      unify (eqnsRen ρ eqs) (Assoc.ren ρ acc) = (unify eqs acc).ren ρ := by
  refine unify_rec ?_ ?_ ?_ ?_ ?_ ?_
  · intro acc
    rw [eqnsRen_nil, unify_nil, unify_nil]
    rfl
  · intro τ s t rest acc x u hv heq ih
    have hv' : varSide (s.subst fun υ y => Term.var (ρ υ y))
        (t.subst fun υ y => Term.var (ρ υ y))
        = some (ρ τ x, u.subst fun υ y => Term.var (ρ υ y)) := by rw [varSide_ren, hv]; rfl
    rw [eqnsRen_cons, substEqn, unify_drop hv' ((subst_eq_var_ren_iff hinv).mpr heq),
      unify_drop hv heq, ih]
  · intro τ s t rest acc x u hv hmem hne
    have hv' : varSide (s.subst fun υ y => Term.var (ρ υ y))
        (t.subst fun υ y => Term.var (ρ υ y))
        = some (ρ τ x, u.subst fun υ y => Term.var (ρ υ y)) := by rw [varSide_ren, hv]; rfl
    rw [eqnsRen_cons, substEqn,
      unify_occurs hv' ((mem_varFinset_ren_iff hinv).mpr hmem)
        (fun hc => hne ((subst_eq_var_ren_iff hinv).mp hc)),
      unify_occurs hv hmem hne]
    rfl
  · intro τ s t rest acc x u hv hmem ih
    have hv' : varSide (s.subst fun υ y => Term.var (ρ υ y))
        (t.subst fun υ y => Term.var (ρ υ y))
        = some (ρ τ x, u.subst fun υ y => Term.var (ρ υ y)) := by rw [varSide_ren, hv]; rfl
    rw [eqnsRen_cons, substEqn,
      unify_elim hv' (fun hc => hmem ((mem_varFinset_ren_iff hinv).mp hc)),
      unify_elim hv hmem, ← ih]
    congr 1
    · rw [eqnsRen, eqnsRen, List.map_map, List.map_map]
      refine List.map_congr_left fun e _ => ?_
      obtain ⟨υ, a, b⟩ := e
      simp only [substEqn, Function.comp_apply]
      rw [subst_substVar_ren hinv, subst_substVar_ren hinv]
    · simp only [Assoc.ren, Assoc.mapImg, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun p _ => ?_
      obtain ⟨υ, y, b⟩ := p
      simp only [Function.comp_apply]
      rw [subst_substVar_ren hinv]
  · intro τ s t rest acc eqs' hv hd ih
    have hv' : varSide (s.subst fun υ y => Term.var (ρ υ y))
        (t.subst fun υ y => Term.var (ρ υ y)) = none := by rw [varSide_ren, hv]; rfl
    have hd' : decomp (s.subst fun υ y => Term.var (ρ υ y))
        (t.subst fun υ y => Term.var (ρ υ y)) = some (eqnsRen ρ eqs') := by
      rw [decomp_ren, hd]; rfl
    rw [eqnsRen_cons, substEqn, unify_decomp hv' hd', unify_decomp hv hd, ← eqnsRen_append, ih]
  · intro τ s t rest acc hv hd
    have hv' : varSide (s.subst fun υ y => Term.var (ρ υ y))
        (t.subst fun υ y => Term.var (ρ υ y)) = none := by rw [varSide_ren, hv]; rfl
    have hd' : decomp (s.subst fun υ y => Term.var (ρ υ y))
        (t.subst fun υ y => Term.var (ρ υ y)) = none := by rw [decomp_ren, hd]; rfl
    rw [eqnsRen_cons, substEqn, unify_clash hv' hd', unify_clash hv hd]
    rfl

end RenUnify

end Renaming

end Compute
