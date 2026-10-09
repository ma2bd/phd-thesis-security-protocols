import Compute.Assoc
import Preliminaires.Size
import Mathlib.Algebra.BigOperators.Fin

/-!
# One-sided matching

Layer 1 of `PLAN-TOOL.md`. Rewriting a term by a rule of `ℛ` means **matching** the rule's
left-hand side against a subterm: finding `σ` with `lσ = t`, where only the left side has variables
to bind. The two `Context` rules and `Narrowing` match too, so this is shared with layer 3.

The work is on a **list of equations** rather than a single pair, for two reasons: the recursion on
an `app`/`app` pair produces one equation per argument, and pushing them onto the list is where the
one dependent cast lives — after the two head symbols are identified, the argument sorts agree. The
same shape is what Martelli–Montanari wants in layer 2.

Recursion is on a **fuel** counter rather than on a well-founded measure, because the recursive call
on an `app`/`app` pair is not on a structural subterm of anything — the list is rebuilt. The measure
the fuel stands for is the total size of the patterns (`Eqns.measure`), which drops by one node at
each step, so a caller supplying `measure + 1` never runs out: that is the fuel hypothesis of
`matchEqns_isSome`, and `matchTerm?` supplies it, so the fuel is invisible from outside.
-/

namespace Compute

open Preliminaires

variable {S : Signature} {α : S.Srt → Type}

/-- **A list of equations between same-sorted terms.** -/
abbrev Eqns (S : Signature) (α : S.Srt → Type) : Type :=
  List ((τ : S.Srt) × Term S α τ × Term S α τ)

/-- The total size of the patterns, which is the measure the fuel stands for. -/
def Eqns.measure (eqs : Eqns S α) : Nat :=
  (eqs.map fun e => e.2.1.size).sum

@[simp] theorem Eqns.measure_nil : Eqns.measure ([] : Eqns S α) = 0 := rfl

@[simp] theorem Eqns.measure_cons (e : (τ : S.Srt) × Term S α τ × Term S α τ) (eqs : Eqns S α) :
    Eqns.measure (e :: eqs) = e.2.1.size + Eqns.measure eqs := by
  simp [Eqns.measure]

@[simp] theorem Eqns.measure_append (eqs₁ eqs₂ : Eqns S α) :
    Eqns.measure (eqs₁ ++ eqs₂) = Eqns.measure eqs₁ + Eqns.measure eqs₂ := by
  simp [Eqns.measure]

/-- The one step that matters: replacing an `app`/`app` equation by its arguments' equations drops
the measure by exactly the head node. -/
theorem Eqns.measure_ofFn {f : S.Op}
    (ls ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) :
    Eqns.measure (List.ofFn fun i => (⟨S.argSort f i, ls i, ts i⟩ :
      (υ : S.Srt) × Term S α υ × Term S α υ)) = ∑ i, (ls i).size := by
  rw [Eqns.measure, List.map_ofFn, List.sum_ofFn]
  rfl

variable [DecidableEq S.Op] [DecidableEq (Sigma α)]

/-- **One-sided matching**: the left of each equation is the pattern, and the accumulator is the
bindings found so far. -/
def matchEqns : Nat → Eqns S α → Assoc S α → Option (Assoc S α)
  | 0, _, _ => none
  | _ + 1, [], acc => some acc
  | n + 1, ⟨τ, l, t⟩ :: rest, acc => by
    cases l with
    | var x =>
      exact match Assoc.find? acc τ x with
        | some u => if u = t then matchEqns n rest acc else none
        | none => matchEqns n rest (⟨τ, x, t⟩ :: acc)
    | app f hf ls =>
      cases t with
      | var y => exact none
      | app g hg ts =>
        exact if h : f = g then by
            subst h
            exact matchEqns n ((List.ofFn fun i => (⟨S.argSort f i, ls i, ts i⟩ :
              (υ : S.Srt) × Term S α υ × Term S α υ)) ++ rest) acc
          else none

/-! ## Its equations

The definition matches on the two terms in tactic mode, because identifying the two head symbols is
what makes the argument sorts agree and the equation compiler will not do that in a pattern. The
price is that the generated equations are a `Term.casesOn`, so the four the proofs want are derived
here, each by `iota` reduction at an instantiated pattern.
-/

section Equations

@[simp] theorem matchEqns_zero (eqs : Eqns S α) (acc : Assoc S α) :
    matchEqns 0 eqs acc = none := rfl

@[simp] theorem matchEqns_nil (n : Nat) (acc : Assoc S α) :
    matchEqns (n + 1) [] acc = some acc := rfl

theorem matchEqns_var (n : Nat) {τ : S.Srt} (x : α τ) (t : Term S α τ) (rest : Eqns S α)
    (acc : Assoc S α) :
    matchEqns (n + 1) (⟨τ, Term.var x, t⟩ :: rest) acc =
      (match Assoc.find? acc τ x with
        | some u => if u = t then matchEqns n rest acc else none
        | none => matchEqns n rest (⟨τ, x, t⟩ :: acc)) := rfl

theorem matchEqns_var_some (n : Nat) {τ : S.Srt} {x : α τ} {t u : Term S α τ} (rest : Eqns S α)
    {acc : Assoc S α} (hu : Assoc.find? acc τ x = some u) :
    matchEqns (n + 1) (⟨τ, Term.var x, t⟩ :: rest) acc =
      (if u = t then matchEqns n rest acc else none) := by
  rw [matchEqns_var]; rw [hu]

theorem matchEqns_var_none (n : Nat) {τ : S.Srt} {x : α τ} {t : Term S α τ} (rest : Eqns S α)
    {acc : Assoc S α} (hu : Assoc.find? acc τ x = none) :
    matchEqns (n + 1) (⟨τ, Term.var x, t⟩ :: rest) acc =
      matchEqns n rest (⟨τ, x, t⟩ :: acc) := by
  rw [matchEqns_var]; rw [hu]

/-- The variable case when the accumulator's entry **agrees** with the right-hand side. -/
theorem matchEqns_var_some_eq (n : Nat) {τ : S.Srt} {x : α τ} {t : Term S α τ} (rest : Eqns S α)
    {acc : Assoc S α} (hu : Assoc.find? acc τ x = some t) :
    matchEqns (n + 1) (⟨τ, Term.var x, t⟩ :: rest) acc = matchEqns n rest acc := by
  rw [matchEqns_var_some n rest hu]; simp

/-- And when it **disagrees**. -/
theorem matchEqns_var_some_of_ne (n : Nat) {τ : S.Srt} {x : α τ} {t u : Term S α τ}
    (rest : Eqns S α) {acc : Assoc S α} (hu : Assoc.find? acc τ x = some u) (hut : u ≠ t) :
    matchEqns (n + 1) (⟨τ, Term.var x, t⟩ :: rest) acc = none := by
  rw [matchEqns_var_some n rest hu]; simp [hut]

@[simp] theorem matchEqns_app_var (n : Nat) {τ : S.Srt} {f : S.Op} (hf : S.resSort f = τ)
    (ls : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) (y : α τ) (rest : Eqns S α)
    (acc : Assoc S α) :
    matchEqns (n + 1) (⟨τ, Term.app f hf ls, Term.var y⟩ :: rest) acc = none := rfl

theorem matchEqns_app_app (n : Nat) {τ : S.Srt} {f : S.Op} (hf hg : S.resSort f = τ)
    (ls ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) (rest : Eqns S α)
    (acc : Assoc S α) :
    matchEqns (n + 1) (⟨τ, Term.app f hf ls, Term.app f hg ts⟩ :: rest) acc =
      matchEqns n ((List.ofFn fun i => (⟨S.argSort f i, ls i, ts i⟩ :
        (υ : S.Srt) × Term S α υ × Term S α υ)) ++ rest) acc := by
  obtain rfl : hf = hg := proof_irrel hf hg
  simp [matchEqns]

theorem matchEqns_app_app_of_ne (n : Nat) {τ : S.Srt} {f g : S.Op} (hf : S.resSort f = τ)
    (hg : S.resSort g = τ)
    (ls : (i : Fin (S.arity f)) → Term S α (S.argSort f i))
    (ts : (i : Fin (S.arity g)) → Term S α (S.argSort g i)) (rest : Eqns S α)
    (acc : Assoc S α) (h : f ≠ g) :
    matchEqns (n + 1) (⟨τ, Term.app f hf ls, Term.app g hg ts⟩ :: rest) acc = none := by
  simp [matchEqns, h]

end Equations

/-! ## What it returns

Two statements. The first is the invariant the recursion maintains: the answer **extends** the
accumulator at the front, by bindings for variables the accumulator did not mention. The second is
soundness, which rests on it: an equation checked against the bindings found so far stays checked as
more are found, because the extension never touches the accumulator's own domain
(`Assoc.toSubst_append_of_disjoint`).
-/

section Sound

/-- **The answer extends the accumulator**, disjointly. -/
theorem matchEqns_extends : ∀ (n : Nat) (eqs : Eqns S α) (acc σ : Assoc S α),
    matchEqns n eqs acc = some σ →
      ∃ δ : Assoc S α, σ = δ ++ acc ∧ ∀ p ∈ Assoc.dom δ, p ∉ Assoc.dom acc
  | 0, _, _, _, h => by simp at h
  | _ + 1, [], acc, σ, h => by
    rw [matchEqns_nil, Option.some.injEq] at h
    exact ⟨[], h.symm, by simp⟩
  | n + 1, ⟨τ, l, t⟩ :: rest, acc, σ, h => by
    cases l with
    | var x =>
      cases hu : Assoc.find? acc τ x with
      | some u =>
        rw [matchEqns_var_some n rest hu] at h
        split at h
        · exact matchEqns_extends n rest acc σ h
        · exact absurd h (by simp)
      | none =>
        rw [matchEqns_var_none n rest hu] at h
        obtain ⟨δ, rfl, hd⟩ := matchEqns_extends n rest (⟨τ, x, t⟩ :: acc) σ h
        refine ⟨δ ++ [⟨τ, x, t⟩], by simp, fun p hp => ?_⟩
        rw [Assoc.dom, List.map_append, List.mem_append] at hp
        rcases hp with hc | hc
        · exact fun hmem => hd p (by rw [Assoc.dom]; exact hc)
            (by rw [Assoc.dom_cons, List.mem_cons]; exact Or.inr hmem)
        · obtain rfl : p = ⟨τ, x⟩ := by simpa using hc
          exact Assoc.not_mem_dom_of_find?_eq_none hu
    | app f hf ls =>
      cases t with
      | var y => exact absurd h (by simp)
      | app g hg ts =>
        by_cases hfg : f = g
        · subst hfg
          rw [matchEqns_app_app n hf hg ls ts] at h
          exact matchEqns_extends n _ acc σ h
        · rw [matchEqns_app_app_of_ne n hf hg ls ts rest acc hfg] at h
          exact absurd h (by simp)

/-- **Soundness**: the answer solves every equation in the list. -/
theorem matchEqns_sound : ∀ (n : Nat) (eqs : Eqns S α) (acc σ : Assoc S α),
    matchEqns n eqs acc = some σ → ∀ e ∈ eqs, e.2.1.subst (Assoc.toSubst σ) = e.2.2
  | 0, _, _, _, h => by simp at h
  | _ + 1, [], _, _, _ => by simp
  | n + 1, ⟨τ, l, t⟩ :: rest, acc, σ, h => by
    cases l with
    | var x =>
      cases hu : Assoc.find? acc τ x with
      | some u =>
        rcases eq_or_ne u t with rfl | hut
        · rw [matchEqns_var_some_eq n rest hu] at h
          intro e he
          rcases List.mem_cons.mp he with rfl | he
          · obtain ⟨δ, rfl, hd⟩ := matchEqns_extends n rest acc σ h
            rw [Term.subst_var, Assoc.toSubst_append_of_disjoint hd
              (Assoc.mem_dom_of_find?_eq_some hu), Assoc.toSubst_of_find?_eq_some hu]
          · exact matchEqns_sound n rest acc σ h e he
        · rw [matchEqns_var_some_of_ne n rest hu hut] at h
          exact absurd h (by simp)
      | none =>
        rw [matchEqns_var_none n rest hu] at h
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · obtain ⟨δ, rfl, hd⟩ := matchEqns_extends n rest _ σ h
          rw [Term.subst_var, Assoc.toSubst_append_of_disjoint hd
            (by simp [Assoc.dom_cons]), Assoc.toSubst_cons_self]
        · exact matchEqns_sound n rest _ σ h e he
    | app f hf ls =>
      cases t with
      | var y => exact absurd h (by simp)
      | app g hg ts =>
        by_cases hfg : f = g
        · subst hfg
          rw [matchEqns_app_app n hf hg ls ts] at h
          have hall := matchEqns_sound n _ acc σ h
          intro e he
          rcases List.mem_cons.mp he with rfl | he
          · obtain rfl : hf = hg := proof_irrel hf hg
            refine (Term.subst_app _ f hf ls).trans (congrArg _ (funext fun i => ?_))
            exact hall _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
          · exact hall e (List.mem_append_right _ he)
        · rw [matchEqns_app_app_of_ne n hf hg ls ts rest acc hfg] at h
          exact absurd h (by simp)

/-! ## When it succeeds

Soundness alone would be satisfied by a matcher that always fails. The companion statement is that
it fails only when there is nothing to find: if *some* substitution solves every equation in the
list, and the accumulator already records that substitution's values, then enough fuel — one more
than the measure — makes the matcher return an answer. Together with soundness this decides
`∃ θ, lθ = t`, which is what rewriting by a rule asks.
-/

/-- **Completeness**: a solvable list, checked against an accumulator that agrees with a solution,
gets an answer. -/
theorem matchEqns_isSome : ∀ (n : Nat) (eqs : Eqns S α) (acc : Assoc S α) (θ : Subst S α α),
    Eqns.measure eqs < n → Assoc.Agrees θ acc →
    (∀ e ∈ eqs, e.2.1.subst θ = e.2.2) → ∃ σ : Assoc S α, matchEqns n eqs acc = some σ
  | 0, eqs, _, _, hn, _, _ => by simp at hn
  | _ + 1, [], acc, _, _, _, _ => ⟨acc, by simp⟩
  | n + 1, ⟨τ, l, t⟩ :: rest, acc, θ, hn, hacc, heq => by
    have hrest : ∀ e ∈ rest, e.2.1.subst θ = e.2.2 :=
      fun e he => heq e (List.mem_cons_of_mem _ he)
    have hhead : l.subst θ = t := heq _ (List.mem_cons_self ..)
    simp only [Eqns.measure_cons] at hn
    cases l with
    | var x =>
      have hx : θ τ x = t := hhead
      have hn' : Eqns.measure rest < n := by
        rw [Term.size_var] at hn; omega
      cases hu : Assoc.find? acc τ x with
      | some u =>
        obtain rfl : u = t := (Assoc.eq_of_find?_eq_some_of_agrees hacc hu).trans hx
        rw [matchEqns_var_some_eq n rest hu]
        exact matchEqns_isSome n rest acc θ hn' hacc hrest
      | none =>
        rw [matchEqns_var_none n rest hu]
        exact matchEqns_isSome n rest _ θ hn' (Assoc.agrees_cons hx.symm hacc) hrest
    | app f hf ls =>
      cases t with
      | var y => exact absurd hhead (by simp)
      | app g hg ts =>
        obtain rfl : f = g := by
          rw [Term.subst_app] at hhead; injection hhead
        rw [matchEqns_app_app n hf hg ls ts]
        refine matchEqns_isSome n _ acc θ ?_ hacc ?_
        · rw [Eqns.measure_append, Eqns.measure_ofFn]
          rw [Term.size_app] at hn
          omega
        · intro e he
          rcases List.mem_append.mp he with he | he
          · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
            rw [Term.subst_app] at hhead
            injection hhead with _ _ hts
            exact congrFun hts i
          · exact hrest e he

/-! ## One pattern against one term

The caller's shape, with the fuel the measure demands, and the two statements with the fuel gone.
-/

/-- **Matching a pattern against a term.** -/
def matchTerm? {τ : S.Srt} (l t : Term S α τ) : Option (Assoc S α) :=
  matchEqns (l.size + 1) [⟨τ, l, t⟩] []

theorem matchTerm?_sound {τ : S.Srt} {l t : Term S α τ} {σ : Assoc S α}
    (h : matchTerm? l t = some σ) : l.subst (Assoc.toSubst σ) = t :=
  matchEqns_sound _ _ _ _ h _ (List.mem_cons_self ..)

theorem matchTerm?_isSome {τ : S.Srt} {l t : Term S α τ} {θ : Subst S α α}
    (h : l.subst θ = t) : ∃ σ : Assoc S α, matchTerm? l t = some σ :=
  matchEqns_isSome _ _ _ θ (by simp) (Assoc.agrees_nil θ) (by
    intro e he; rcases List.mem_cons.mp he with rfl | he
    · exact h
    · simp at he)

/-- **Matching decides one-sided solvability**: the matcher finds an answer exactly when some
substitution takes the pattern to the term. -/
theorem matchTerm?_isSome_iff {τ : S.Srt} {l t : Term S α τ} :
    (∃ σ : Assoc S α, matchTerm? l t = some σ) ↔ ∃ θ : Subst S α α, l.subst θ = t :=
  ⟨fun ⟨_, h⟩ => ⟨_, matchTerm?_sound h⟩, fun ⟨_, h⟩ => matchTerm?_isSome h⟩

end Sound

end Compute
