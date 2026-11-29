import Compute.Match
import Procedure.Rename
import Procedure.Replay

/-!
# The stopping condition, decided

Layer 6a of `PLAN-TOOL.md`. A standard derivation stops at a system an earlier system **subsumes**
(`XSubsumes`), and §4.5's measure drops along a phase only because of it: `Relate` and the two
`Context` rules either drop the measure or hand back a subsumed system. So a search that is to
recurse on the measure has to *prune* subsumed systems, and for that it needs the order decided —
both ways. Completeness of the test, `test = false → ¬ XSubsumes`, is what the termination proof
spends; soundness, `test = true → XSubsumes`, is what the search's own completeness spends, the
pruned systems being exactly the ones `lem:comp_std` removes.

`XSubsumes Γ Γ'` asks for an invertible renaming `ρ` under which the **non-slack** items of `Γ` —
the parameters, the rules, the constraints — are, in order, those of `Γ'`, and the slack ones —
normality conditions, records, equations — reappear in `Γ'`. The first clause pins `ρ` on every
variable of a non-slack item, positionally; the second leaves free the variables that occur only in
slack items, the recorded ones and the equations' binders, and those are matched by backtracking
against `Γ'`'s slack items. So the decision is a matcher in the shape of `Compute/Match.lean`'s,
with images forced to be variables and kept injective, run over items constructor by constructor.
-/

namespace Compute

open Preliminaires Specification Procedure

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-- **A renaming as data**: pairs of variables of one sort, read as the partial map taking each
first component to its second. -/
abbrev RenAcc (S : Signature) (α : S.Srt → Type) : Type := List ((τ : S.Srt) × α τ × α τ)

namespace RenAcc

/-- The variables the list maps. -/
def dom (acc : RenAcc S α) : List (Sigma α) := acc.map fun p => ⟨p.1, p.2.1⟩

/-- And the ones it maps them to. -/
def img (acc : RenAcc S α) : List (Sigma α) := acc.map fun p => ⟨p.1, p.2.2⟩

@[simp] theorem dom_nil : dom ([] : RenAcc S α) = [] := rfl

@[simp] theorem dom_cons (p : (τ : S.Srt) × α τ × α τ) (acc : RenAcc S α) :
    dom (p :: acc) = ⟨p.1, p.2.1⟩ :: dom acc := rfl

@[simp] theorem img_nil : img ([] : RenAcc S α) = [] := rfl

@[simp] theorem img_cons (p : (τ : S.Srt) × α τ × α τ) (acc : RenAcc S α) :
    img (p :: acc) = ⟨p.1, p.2.2⟩ :: img acc := rfl

theorem mem_dom_of_mem {acc : RenAcc S α} {p : (τ : S.Srt) × α τ × α τ} (h : p ∈ acc) :
    (⟨p.1, p.2.1⟩ : Sigma α) ∈ dom acc := List.mem_map_of_mem h

theorem mem_img_of_mem {acc : RenAcc S α} {p : (τ : S.Srt) × α τ × α τ} (h : p ∈ acc) :
    (⟨p.1, p.2.2⟩ : Sigma α) ∈ img acc := List.mem_map_of_mem h

/-- **The list records `ρ`'s values**: every entry holds the image `ρ` gives its variable. -/
def Agrees (ρ : Ren S α) (acc : RenAcc S α) : Prop := ∀ p ∈ acc, p.2.2 = ρ p.1 p.2.1

theorem agrees_nil (ρ : Ren S α) : Agrees ρ ([] : RenAcc S α) := fun _ h => absurd h (by simp)

theorem Agrees.mono {ρ : Ren S α} {acc acc' : RenAcc S α} (h : Agrees ρ acc')
    (hsub : ∀ p ∈ acc, p ∈ acc') : Agrees ρ acc := fun p hp => h p (hsub p hp)

/-- **A well-formed accumulator**: a partial function, and an injective one. -/
def Ok (acc : RenAcc S α) : Prop := (dom acc).Nodup ∧ (img acc).Nodup

theorem ok_nil : Ok ([] : RenAcc S α) := ⟨List.nodup_nil, List.nodup_nil⟩

section Find

variable [DecidableEq (Sigma α)]

/-- The image of a variable, if the list has one. -/
def find? (acc : RenAcc S α) (τ : S.Srt) (x : α τ) : Option (α τ) :=
  List.findSome? (fun p =>
    if h : (⟨p.1, p.2.1⟩ : Sigma α) = ⟨τ, x⟩ then
      some (cast (congrArg α (congrArg Sigma.fst h)) p.2.2)
    else none) acc

@[simp] theorem find?_nil {τ : S.Srt} {x : α τ} : find? ([] : RenAcc S α) τ x = none := rfl

theorem mem_of_find?_eq_some {acc : RenAcc S α} {τ : S.Srt} {x y : α τ}
    (h : find? acc τ x = some y) : (⟨τ, x, y⟩ : (τ : S.Srt) × α τ × α τ) ∈ acc := by
  obtain ⟨⟨τ', x', y'⟩, hmem, hp⟩ := List.exists_of_findSome?_eq_some h
  split at hp
  case isFalse => exact absurd hp (by simp)
  case isTrue heq =>
    obtain ⟨rfl, hx⟩ := Sigma.mk.inj heq
    obtain rfl := eq_of_heq hx
    rw [Option.some.injEq] at hp
    subst hp
    exact hmem

theorem not_mem_of_find?_eq_none {acc : RenAcc S α} {τ : S.Srt} {x : α τ}
    (h : find? acc τ x = none) (y : α τ) : (⟨τ, x, y⟩ : (τ : S.Srt) × α τ × α τ) ∉ acc := by
  intro hmem
  have := List.findSome?_eq_none_iff.mp h _ hmem
  simp at this

theorem not_mem_dom_of_find?_eq_none {acc : RenAcc S α} {τ : S.Srt} {x : α τ}
    (h : find? acc τ x = none) : (⟨τ, x⟩ : Sigma α) ∉ dom acc := by
  intro hc
  obtain ⟨⟨τ', x', y'⟩, hmem, heq⟩ := List.mem_map.mp hc
  obtain ⟨rfl, hx⟩ := Sigma.mk.inj heq
  obtain rfl := eq_of_heq hx
  exact not_mem_of_find?_eq_none h y' hmem

theorem find?_eq_some_of_mem : ∀ {acc : RenAcc S α}, (dom acc).Nodup →
    ∀ {τ : S.Srt} {x y : α τ}, (⟨τ, x, y⟩ : (τ : S.Srt) × α τ × α τ) ∈ acc →
      find? acc τ x = some y
  | [], _, _, _, _, h => absurd h (by simp)
  | ⟨τ', x', y'⟩ :: rest, hnd, τ, x, y, h => by
    rw [dom_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with heq | hmem
    · obtain ⟨rfl, hxy⟩ := Sigma.mk.inj heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq hxy)
      rw [find?, List.findSome?_cons_of_isSome (by simp)]
      simp
    · have hne : (⟨τ', x'⟩ : Sigma α) ≠ ⟨τ, x⟩ := fun hc =>
        hnd.1 (hc ▸ mem_dom_of_mem hmem)
      rw [find?, List.findSome?_cons_of_isNone (by simp [hne])]
      exact find?_eq_some_of_mem hnd.2 hmem

theorem eq_of_find?_eq_some_of_agrees {ρ : Ren S α} {acc : RenAcc S α} (hag : Agrees ρ acc)
    {τ : S.Srt} {x y : α τ} (h : find? acc τ x = some y) : y = ρ τ x :=
  hag _ (mem_of_find?_eq_some h)

/-- **One more pair**, kept functional and injective: an old variable must map as before, a new one
to a name nothing maps to yet. -/
def extend (acc : RenAcc S α) (τ : S.Srt) (x y : α τ) : Option (RenAcc S α) :=
  match find? acc τ x with
  | some y' => if (⟨τ, y'⟩ : Sigma α) = ⟨τ, y⟩ then some acc else none
  | none => if (⟨τ, y⟩ : Sigma α) ∈ img acc then none else some (⟨τ, x, y⟩ :: acc)

theorem extend_sub {acc acc' : RenAcc S α} {τ : S.Srt} {x y : α τ}
    (h : extend acc τ x y = some acc') : ∀ p ∈ acc, p ∈ acc' := by
  rw [extend] at h
  split at h
  · split at h
    · rw [Option.some.injEq] at h
      subst h
      exact fun p hp => hp
    · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · rw [Option.some.injEq] at h
      subst h
      exact fun p hp => List.mem_cons_of_mem _ hp

theorem extend_mem {acc acc' : RenAcc S α} {τ : S.Srt} {x y : α τ}
    (h : extend acc τ x y = some acc') : (⟨τ, x, y⟩ : (τ : S.Srt) × α τ × α τ) ∈ acc' := by
  rw [extend] at h
  split at h
  case h_1 y' hy' =>
    split at h
    case isTrue heq =>
      rw [Option.some.injEq] at h
      subst h
      obtain ⟨-, hy⟩ := Sigma.mk.inj heq
      obtain rfl := eq_of_heq hy
      exact mem_of_find?_eq_some hy'
    case isFalse => exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · rw [Option.some.injEq] at h
      subst h
      exact List.mem_cons_self ..

theorem extend_ok {acc acc' : RenAcc S α} (hok : Ok acc) {τ : S.Srt} {x y : α τ}
    (h : extend acc τ x y = some acc') : Ok acc' := by
  rw [extend] at h
  split at h
  case h_1 y' hy' =>
    split at h
    · rw [Option.some.injEq] at h
      subst h
      exact hok
    · exact absurd h (by simp)
  case h_2 hnone =>
    split at h
    case isTrue => exact absurd h (by simp)
    case isFalse himg =>
      rw [Option.some.injEq] at h
      subst h
      exact ⟨List.nodup_cons.mpr ⟨not_mem_dom_of_find?_eq_none hnone, hok.1⟩,
        List.nodup_cons.mpr ⟨himg, hok.2⟩⟩

theorem extend_isSome {ρ : Ren S α} (hinj : Ren.Injective ρ) {acc : RenAcc S α}
    (hag : Agrees ρ acc) {τ : S.Srt} {x y : α τ} (hxy : ρ τ x = y) :
    ∃ acc', extend acc τ x y = some acc' ∧ Agrees ρ acc' := by
  rw [extend]
  cases hu : find? acc τ x with
  | some y' =>
    obtain rfl : y' = y := (eq_of_find?_eq_some_of_agrees hag hu).trans hxy
    exact ⟨acc, by simp, hag⟩
  | none =>
    have himg : (⟨τ, y⟩ : Sigma α) ∉ img acc := by
      intro hc
      obtain ⟨⟨τ', x', y'⟩, hmem, heq⟩ := List.mem_map.mp hc
      obtain ⟨rfl, hy⟩ := Sigma.mk.inj heq
      obtain rfl := eq_of_heq hy
      have hx : x' = x := hinj _ x' x ((hag _ hmem).symm.trans hxy.symm)
      subst hx
      exact not_mem_of_find?_eq_none hu _ hmem
    refine ⟨⟨τ, x, y⟩ :: acc, by simp [himg], fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hxy.symm
    · exact hag p hp

end Find

/-- **A well-formed accumulator is part of an invertible renaming**: the partial injection it is
extends to a permutation of its domain and image (`exists_renInv_of_injOn_fix`). -/
theorem exists_renInv_of_ok {acc : RenAcc S α} (hok : Ok acc) :
    ∃ ρ σ : Ren S α, RenInv ρ σ ∧ Agrees ρ acc := by
  classical
  have hinj : ∀ p ∈ (dom acc).toFinset, ∀ q ∈ (dom acc).toFinset, p.1 = q.1 →
      (⟨p.1, (find? acc p.1 p.2).getD p.2⟩ : Sigma α) = ⟨q.1, (find? acc q.1 q.2).getD q.2⟩ →
        p = q := by
    intro p hp q hq _ hfq
    obtain ⟨⟨τp, xp, yp⟩, hmemp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    obtain ⟨⟨τq, xq, yq⟩, hmemq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    simp only [find?_eq_some_of_mem hok.1 hmemp, find?_eq_some_of_mem hok.1 hmemq,
      Option.getD_some] at hfq
    have h := List.inj_on_of_nodup_map hok.2 hmemp hmemq hfq
    exact congrArg (fun e : (τ : S.Srt) × α τ × α τ => (⟨e.1, e.2.1⟩ : Sigma α)) h
  obtain ⟨ρ, σ, hinv, hagree, -⟩ := exists_renInv_of_injOn_fix (dom acc).toFinset
    (fun p => (find? acc p.1 p.2).getD p.2) hinj
  refine ⟨ρ, σ, hinv, fun p hp => ?_⟩
  have h := hagree ⟨p.1, p.2.1⟩ (List.mem_toFinset.mpr (mem_dom_of_mem hp))
  rw [h, find?_eq_some_of_mem hok.1 hp]
  rfl

end RenAcc

/-! ## Matching up to a renaming

`Compute/Match.lean`'s recursion, with the one change that a pattern variable must meet a
**variable** and bind to it through `RenAcc.extend`. The fuel stands for the same measure. -/

section Eqns

variable [DecidableEq S.Op] [DecidableEq (Sigma α)]

/-- **Matching the left of each equation against the right, by a renaming.** -/
def renEqns : Nat → Eqns S α → RenAcc S α → Option (RenAcc S α)
  | 0, _, _ => none
  | _ + 1, [], acc => some acc
  | n + 1, ⟨τ, l, t⟩ :: rest, acc => by
    cases l with
    | var x =>
      cases t with
      | var y =>
        exact match RenAcc.extend acc τ x y with
          | some acc' => renEqns n rest acc'
          | none => none
      | app _ _ _ => exact none
    | app f hf ls =>
      cases t with
      | var y => exact none
      | app g hg ts =>
        exact if h : f = g then by
            subst h
            exact renEqns n ((List.ofFn fun i => (⟨S.argSort f i, ls i, ts i⟩ :
              (υ : S.Srt) × Term S α υ × Term S α υ)) ++ rest) acc
          else none

@[simp] theorem renEqns_zero (eqs : Eqns S α) (acc : RenAcc S α) : renEqns 0 eqs acc = none := rfl

@[simp] theorem renEqns_nil (n : Nat) (acc : RenAcc S α) : renEqns (n + 1) [] acc = some acc := rfl

theorem renEqns_var_var (n : Nat) {τ : S.Srt} (x y : α τ) (rest : Eqns S α) (acc : RenAcc S α) :
    renEqns (n + 1) (⟨τ, Term.var x, Term.var y⟩ :: rest) acc =
      (match RenAcc.extend acc τ x y with
        | some acc' => renEqns n rest acc'
        | none => none) := rfl

theorem renEqns_var_var_some (n : Nat) {τ : S.Srt} {x y : α τ} (rest : Eqns S α)
    {acc acc' : RenAcc S α} (h : RenAcc.extend acc τ x y = some acc') :
    renEqns (n + 1) (⟨τ, Term.var x, Term.var y⟩ :: rest) acc = renEqns n rest acc' := by
  rw [renEqns_var_var, h]

theorem renEqns_var_var_none (n : Nat) {τ : S.Srt} {x y : α τ} (rest : Eqns S α)
    {acc : RenAcc S α} (h : RenAcc.extend acc τ x y = none) :
    renEqns (n + 1) (⟨τ, Term.var x, Term.var y⟩ :: rest) acc = none := by
  rw [renEqns_var_var, h]

@[simp] theorem renEqns_var_app (n : Nat) {τ : S.Srt} (x : α τ) {g : S.Op} (hg : S.resSort g = τ)
    (ts : (i : Fin (S.arity g)) → Term S α (S.argSort g i)) (rest : Eqns S α)
    (acc : RenAcc S α) :
    renEqns (n + 1) (⟨τ, Term.var x, Term.app g hg ts⟩ :: rest) acc = none := rfl

@[simp] theorem renEqns_app_var (n : Nat) {τ : S.Srt} {f : S.Op} (hf : S.resSort f = τ)
    (ls : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) (y : α τ) (rest : Eqns S α)
    (acc : RenAcc S α) :
    renEqns (n + 1) (⟨τ, Term.app f hf ls, Term.var y⟩ :: rest) acc = none := rfl

theorem renEqns_app_app (n : Nat) {τ : S.Srt} {f : S.Op} (hf hg : S.resSort f = τ)
    (ls ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) (rest : Eqns S α)
    (acc : RenAcc S α) :
    renEqns (n + 1) (⟨τ, Term.app f hf ls, Term.app f hg ts⟩ :: rest) acc =
      renEqns n ((List.ofFn fun i => (⟨S.argSort f i, ls i, ts i⟩ :
        (υ : S.Srt) × Term S α υ × Term S α υ)) ++ rest) acc := by
  obtain rfl : hf = hg := proof_irrel hf hg
  simp [renEqns]

theorem renEqns_app_app_of_ne (n : Nat) {τ : S.Srt} {f g : S.Op} (hf : S.resSort f = τ)
    (hg : S.resSort g = τ) (ls : (i : Fin (S.arity f)) → Term S α (S.argSort f i))
    (ts : (i : Fin (S.arity g)) → Term S α (S.argSort g i)) (rest : Eqns S α) (acc : RenAcc S α)
    (h : f ≠ g) :
    renEqns (n + 1) (⟨τ, Term.app f hf ls, Term.app g hg ts⟩ :: rest) acc = none := by
  simp [renEqns, h]

/-- **The answer extends the accumulator.** -/
theorem renEqns_sub : ∀ (n : Nat) (eqs : Eqns S α) (acc acc' : RenAcc S α),
    renEqns n eqs acc = some acc' → ∀ p ∈ acc, p ∈ acc'
  | 0, _, _, _, h => by simp at h
  | _ + 1, [], acc, acc', h => by
    rw [renEqns_nil, Option.some.injEq] at h
    subst h
    exact fun p hp => hp
  | n + 1, ⟨τ, l, t⟩ :: rest, acc, acc', h => by
    cases l with
    | var x =>
      cases t with
      | var y =>
        cases hu : RenAcc.extend acc τ x y with
        | some acc₁ =>
          rw [renEqns_var_var_some n rest hu] at h
          exact fun p hp => renEqns_sub n rest acc₁ acc' h p (RenAcc.extend_sub hu p hp)
        | none => rw [renEqns_var_var_none n rest hu] at h; exact absurd h (by simp)
      | app _ _ _ => exact absurd h (by simp)
    | app f hf ls =>
      cases t with
      | var y => exact absurd h (by simp)
      | app g hg ts =>
        by_cases hfg : f = g
        · subst hfg
          rw [renEqns_app_app n hf hg ls ts] at h
          exact renEqns_sub n _ acc acc' h
        · rw [renEqns_app_app_of_ne n hf hg ls ts rest acc hfg] at h
          exact absurd h (by simp)

/-- **And keeps it well formed.** -/
theorem renEqns_ok : ∀ (n : Nat) (eqs : Eqns S α) (acc acc' : RenAcc S α),
    RenAcc.Ok acc → renEqns n eqs acc = some acc' → RenAcc.Ok acc'
  | 0, _, _, _, _, h => by simp at h
  | _ + 1, [], acc, acc', hok, h => by
    rw [renEqns_nil, Option.some.injEq] at h
    subst h
    exact hok
  | n + 1, ⟨τ, l, t⟩ :: rest, acc, acc', hok, h => by
    cases l with
    | var x =>
      cases t with
      | var y =>
        cases hu : RenAcc.extend acc τ x y with
        | some acc₁ =>
          rw [renEqns_var_var_some n rest hu] at h
          exact renEqns_ok n rest acc₁ acc' (RenAcc.extend_ok hok hu) h
        | none => rw [renEqns_var_var_none n rest hu] at h; exact absurd h (by simp)
      | app _ _ _ => exact absurd h (by simp)
    | app f hf ls =>
      cases t with
      | var y => exact absurd h (by simp)
      | app g hg ts =>
        by_cases hfg : f = g
        · subst hfg
          rw [renEqns_app_app n hf hg ls ts] at h
          exact renEqns_ok n _ acc acc' hok h
        · rw [renEqns_app_app_of_ne n hf hg ls ts rest acc hfg] at h
          exact absurd h (by simp)

/-- **Soundness**: every renaming the answer records solves every equation in the list. -/
theorem renEqns_sound : ∀ (n : Nat) (eqs : Eqns S α) (acc acc' : RenAcc S α),
    renEqns n eqs acc = some acc' → ∀ ρ : Ren S α, RenAcc.Agrees ρ acc' →
      ∀ e ∈ eqs, e.2.1.subst ρ.toSubst = e.2.2
  | 0, _, _, _, h => by simp at h
  | _ + 1, [], _, _, _ => by simp
  | n + 1, ⟨τ, l, t⟩ :: rest, acc, acc', h => by
    cases l with
    | var x =>
      cases t with
      | var y =>
        cases hu : RenAcc.extend acc τ x y with
        | some acc₁ =>
          rw [renEqns_var_var_some n rest hu] at h
          intro ρ hag e he
          rcases List.mem_cons.mp he with rfl | he
          · have hxy := hag _ (renEqns_sub n rest acc₁ acc' h _ (RenAcc.extend_mem hu))
            change (Term.var x).subst ρ.toSubst = Term.var y
            rw [Term.subst_var, Ren.toSubst_apply, ← hxy]
          · exact renEqns_sound n rest acc₁ acc' h ρ hag e he
        | none => rw [renEqns_var_var_none n rest hu] at h; exact absurd h (by simp)
      | app _ _ _ => exact absurd h (by simp)
    | app f hf ls =>
      cases t with
      | var y => exact absurd h (by simp)
      | app g hg ts =>
        by_cases hfg : f = g
        · subst hfg
          rw [renEqns_app_app n hf hg ls ts] at h
          intro ρ hag
          have hall := renEqns_sound n _ acc acc' h ρ hag
          intro e he
          rcases List.mem_cons.mp he with rfl | he
          · obtain rfl : hf = hg := proof_irrel hf hg
            refine (Term.subst_app _ f hf ls).trans (congrArg _ (funext fun i => ?_))
            exact hall _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
          · exact hall e (List.mem_append_right _ he)
        · rw [renEqns_app_app_of_ne n hf hg ls ts rest acc hfg] at h
          exact absurd h (by simp)

/-- **Completeness**: a list an injective renaming solves, checked against an accumulator agreeing
with it, gets an answer that still agrees with it. -/
theorem renEqns_isSome : ∀ (n : Nat) (eqs : Eqns S α) (acc : RenAcc S α) (ρ : Ren S α),
    Eqns.measure eqs < n → Ren.Injective ρ → RenAcc.Agrees ρ acc →
    (∀ e ∈ eqs, e.2.1.subst ρ.toSubst = e.2.2) →
      ∃ acc' : RenAcc S α, renEqns n eqs acc = some acc' ∧ RenAcc.Agrees ρ acc'
  | 0, eqs, _, _, hn, _, _, _ => by simp at hn
  | _ + 1, [], acc, _, _, _, hag, _ => ⟨acc, by simp, hag⟩
  | n + 1, ⟨τ, l, t⟩ :: rest, acc, ρ, hn, hinj, hag, heq => by
    have hrest : ∀ e ∈ rest, e.2.1.subst ρ.toSubst = e.2.2 :=
      fun e he => heq e (List.mem_cons_of_mem _ he)
    have hhead : l.subst ρ.toSubst = t := heq _ (List.mem_cons_self ..)
    simp only [Eqns.measure_cons] at hn
    cases l with
    | var x =>
      have hx : Term.var (ρ τ x) = t := by rw [← hhead, Term.subst_var, Ren.toSubst_apply]
      have hn' : Eqns.measure rest < n := by
        rw [Term.size_var] at hn; omega
      cases t with
      | var y =>
        obtain ⟨acc₁, hu, hag₁⟩ := RenAcc.extend_isSome hinj hag (Term.var.inj hx)
        rw [renEqns_var_var_some n rest hu]
        exact renEqns_isSome n rest acc₁ ρ hn' hinj hag₁ hrest
      | app _ _ _ => exact absurd hx (by simp)
    | app f hf ls =>
      cases t with
      | var y => exact absurd hhead (by simp)
      | app g hg ts =>
        obtain rfl : f = g := by
          rw [Term.subst_app] at hhead; injection hhead
        rw [renEqns_app_app n hf hg ls ts]
        refine renEqns_isSome n _ acc ρ ?_ hinj hag ?_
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

end Eqns

/-! ## Items

An item pair poses a list of equations: its variables as variable-to-variable equations, its
recipes as they are, and its values at `default` — one index standing for all of them under
`[Subsingleton ι]`, as everywhere in the enumerators. Two items of different constructors, or of
different sorts, pose none. -/

section Binders

variable [DecidableEq S.Srt]

/-- The equations two lists of binders pose, position by position. -/
def bindersEqns : List (Sigma α) → List (Sigma α) → Option (Eqns S α)
  | [], [] => some []
  | ⟨τ, x⟩ :: l, ⟨τ', y⟩ :: l' =>
    if h : τ' = τ then
      (bindersEqns l l').map fun eqs => ⟨τ, Term.var x, Term.var (h ▸ y)⟩ :: eqs
    else none
  | _, _ => none

theorem bindersEqns_sound {ρ : Ren S α} : ∀ {Zs Zs' : List (Sigma α)} {eqs : Eqns S α},
    bindersEqns Zs Zs' = some eqs → (∀ e ∈ eqs, e.2.1.subst ρ.toSubst = e.2.2) →
      Zs.map (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) = Zs'
  | [], [], _, _, _ => by simp
  | [], _ :: _, _, h, _ => by simp [bindersEqns] at h
  | _ :: _, [], _, h, _ => by simp [bindersEqns] at h
  | ⟨τ, x⟩ :: l, ⟨τ', y⟩ :: l', eqs, h, hsol => by
    simp only [bindersEqns] at h
    split at h
    case isFalse => exact absurd h (by simp)
    case isTrue hτ =>
      subst hτ
      cases heqs : bindersEqns l l' with
      | none => rw [heqs] at h; exact absurd h (by simp)
      | some eqs₀ =>
        rw [heqs, Option.map_some, Option.some.injEq] at h
        subst h
        have hx := hsol _ (List.mem_cons_self ..)
        rw [Term.subst_var, Ren.toSubst_apply] at hx
        rw [List.map_cons, Term.var.inj hx,
          bindersEqns_sound heqs fun e he => hsol e (List.mem_cons_of_mem _ he)]

theorem bindersEqns_isSome {ρ : Ren S α} : ∀ Zs : List (Sigma α),
    ∃ eqs : Eqns S α,
      bindersEqns Zs (Zs.map fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) = some eqs ∧
        ∀ e ∈ eqs, e.2.1.subst ρ.toSubst = e.2.2
  | [] => ⟨[], rfl, by simp⟩
  | ⟨τ, x⟩ :: l => by
    obtain ⟨eqs, h, hsol⟩ := bindersEqns_isSome (ρ := ρ) l
    refine ⟨⟨τ, Term.var x, Term.var (ρ τ x)⟩ :: eqs, ?_, ?_⟩
    · simp [bindersEqns, h]
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · rw [Term.subst_var, Ren.toSubst_apply]
      · exact hsol e he

end Binders

/-- A variable equation solved by a renaming says what the renaming does to the variable. -/
theorem eq_of_var_eqn {ρ : Ren S α} {τ : S.Srt} {x y : α τ}
    (h : (Term.var x).subst ρ.toSubst = Term.var y) : ρ τ x = y := by
  rw [Term.subst_var, Ren.toSubst_apply] at h
  exact Term.var.inj h

/-- A value equation at `default` is the equation of the values. -/
theorem val_of_eqn [Subsingleton ι] [Inhabited ι] {ρ : Ren S α} {τ : S.Srt} {t t' : Val S α ι τ}
    (h : (t default).subst ρ.toSubst = t' default) : Val.isubst (diag ρ.toSubst) t = t' :=
  funext fun i => by rw [Subsingleton.elim i default]; exact h

section ItemEqns

variable [DecidableEq S.Srt] [Inhabited ι]

/-- **The equations an item pair poses**: the variables, the recipes, the values at `default`. -/
def itemEqns : XItem S α ι → XItem S α ι → Option (Eqns S α)
  | .pub (τ := τ) w, .pub (τ := τ') w' =>
    if h : τ' = τ then some [⟨τ, Term.var w, Term.var (h ▸ w')⟩] else none
  | .ded (τ := τ) X t, .ded (τ := τ') X' t' =>
    if h : τ' = τ then
      some [⟨τ, Term.var X, Term.var (h ▸ X')⟩, ⟨τ, t default, (h ▸ t') default⟩]
    else none
  | .eq (τ := τ) u v, .eq (τ := τ') u' v' =>
    if h : τ' = τ then
      some [⟨τ, u default, (h ▸ u') default⟩, ⟨τ, v default, (h ▸ v') default⟩]
    else none
  | .neq (τ := τ) u v, .neq (τ := τ') u' v' =>
    if h : τ' = τ then
      some [⟨τ, u default, (h ▸ u') default⟩, ⟨τ, v default, (h ▸ v') default⟩]
    else none
  | .know (τ := τ) M t, .know (τ := τ') M' t' =>
    if h : τ' = τ then some [⟨τ, M, h ▸ M'⟩, ⟨τ, t default, (h ▸ t') default⟩] else none
  | .eqn (τ := τ) Zs M N, .eqn (τ := τ') Zs' M' N' =>
    if h : τ' = τ then
      (bindersEqns Zs Zs').map fun eqs => ⟨τ, M, h ▸ M'⟩ :: ⟨τ, N, h ▸ N'⟩ :: eqs
    else none
  | .norm (τ := τ) t, .norm (τ := τ') t' =>
    if h : τ' = τ then some [⟨τ, t default, (h ▸ t') default⟩] else none
  | .solFo (τ := τ) x t, .solFo (τ := τ') x' t' =>
    if h : τ' = τ then
      some [⟨τ, Term.var x, Term.var (h ▸ x')⟩, ⟨τ, t default, (h ▸ t') default⟩]
    else none
  | .solSo (τ := τ) X M, .solSo (τ := τ') X' M' =>
    if h : τ' = τ then some [⟨τ, Term.var X, Term.var (h ▸ X')⟩, ⟨τ, M, h ▸ M'⟩] else none
  | _, _ => none

theorem itemEqns_sound [Subsingleton ι] {ρ : Ren S α} {it it' : XItem S α ι} {eqs : Eqns S α}
    (h : itemEqns it it' = some eqs) (hsol : ∀ e ∈ eqs, e.2.1.subst ρ.toSubst = e.2.2) :
    XItem.ren ρ it = it' := by
  cases it <;> cases it' <;> (try (simp only [itemEqns] at h; cases h))
  case pub.pub τ w τ' w' =>
    simp only [itemEqns] at h
    split at h
    case isFalse => exact absurd h (by simp)
    case isTrue hτ =>
      subst hτ
      rw [Option.some.injEq] at h
      subst h
      rw [XItem.ren, eq_of_var_eqn (hsol _ (List.mem_cons_self ..))]
  case ded.ded τ X t τ' X' t' =>
    simp only [itemEqns] at h
    split at h
    case isFalse => exact absurd h (by simp)
    case isTrue hτ =>
      subst hτ
      rw [Option.some.injEq] at h
      subst h
      rw [XItem.ren, eq_of_var_eqn (hsol _ (List.mem_cons_self ..)),
        val_of_eqn (hsol _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))]
  case eq.eq τ u v τ' u' v' =>
    simp only [itemEqns] at h
    split at h
    case isFalse => exact absurd h (by simp)
    case isTrue hτ =>
      subst hτ
      rw [Option.some.injEq] at h
      subst h
      rw [XItem.ren, val_of_eqn (hsol _ (List.mem_cons_self ..)),
        val_of_eqn (hsol _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))]
  case neq.neq τ u v τ' u' v' =>
    simp only [itemEqns] at h
    split at h
    case isFalse => exact absurd h (by simp)
    case isTrue hτ =>
      subst hτ
      rw [Option.some.injEq] at h
      subst h
      rw [XItem.ren, val_of_eqn (hsol _ (List.mem_cons_self ..)),
        val_of_eqn (hsol _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))]
  case know.know τ M t τ' M' t' =>
    simp only [itemEqns] at h
    split at h
    case isFalse => exact absurd h (by simp)
    case isTrue hτ =>
      subst hτ
      rw [Option.some.injEq] at h
      subst h
      rw [XItem.ren, hsol _ (List.mem_cons_self ..),
        val_of_eqn (hsol _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))]
  case eqn.eqn Zs τ M N Zs' τ' M' N' =>
    simp only [itemEqns] at h
    split at h
    case isFalse => exact absurd h (by simp)
    case isTrue hτ =>
      subst hτ
      cases heqs : bindersEqns Zs Zs' with
      | none => rw [heqs] at h; exact absurd h (by simp)
      | some eqs₀ =>
        rw [heqs, Option.map_some, Option.some.injEq] at h
        subst h
        rw [XItem.ren, hsol _ (List.mem_cons_self ..),
          hsol _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
          bindersEqns_sound heqs fun e he =>
            hsol e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))]
  case norm.norm τ t τ' t' =>
    simp only [itemEqns] at h
    split at h
    case isFalse => exact absurd h (by simp)
    case isTrue hτ =>
      subst hτ
      rw [Option.some.injEq] at h
      subst h
      rw [XItem.ren, val_of_eqn (hsol _ (List.mem_cons_self ..))]
  case solFo.solFo τ x t τ' x' t' =>
    simp only [itemEqns] at h
    split at h
    case isFalse => exact absurd h (by simp)
    case isTrue hτ =>
      subst hτ
      rw [Option.some.injEq] at h
      subst h
      rw [XItem.ren, eq_of_var_eqn (hsol _ (List.mem_cons_self ..)),
        val_of_eqn (hsol _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))]
  case solSo.solSo τ X M τ' X' M' =>
    simp only [itemEqns] at h
    split at h
    case isFalse => exact absurd h (by simp)
    case isTrue hτ =>
      subst hτ
      rw [Option.some.injEq] at h
      subst h
      rw [XItem.ren, eq_of_var_eqn (hsol _ (List.mem_cons_self ..)),
        hsol _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))]

theorem itemEqns_isSome {ρ : Ren S α} (it : XItem S α ι) :
    ∃ eqs : Eqns S α, itemEqns it (XItem.ren ρ it) = some eqs ∧
      ∀ e ∈ eqs, e.2.1.subst ρ.toSubst = e.2.2 := by
  have hvar : ∀ {τ : S.Srt} (x : α τ), (Term.var x).subst ρ.toSubst = Term.var (ρ τ x) :=
    fun x => by rw [Term.subst_var, Ren.toSubst_apply]
  cases it with
  | @pub τ w =>
    refine ⟨[⟨τ, Term.var w, Term.var (ρ τ w)⟩], by simp [XItem.ren, itemEqns], ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hvar w
    · simp at he
  | @ded τ X t =>
    refine ⟨[⟨τ, Term.var X, Term.var (ρ τ X)⟩,
      ⟨τ, t default, Val.isubst (diag ρ.toSubst) t default⟩], by simp [XItem.ren, itemEqns], ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hvar X
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · simp at he
  | @eq τ u v =>
    refine ⟨[⟨τ, u default, Val.isubst (diag ρ.toSubst) u default⟩,
      ⟨τ, v default, Val.isubst (diag ρ.toSubst) v default⟩], by simp [XItem.ren, itemEqns], ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · simp at he
  | @neq τ u v =>
    refine ⟨[⟨τ, u default, Val.isubst (diag ρ.toSubst) u default⟩,
      ⟨τ, v default, Val.isubst (diag ρ.toSubst) v default⟩], by simp [XItem.ren, itemEqns], ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · simp at he
  | @know τ M t =>
    refine ⟨[⟨τ, M, M.subst ρ.toSubst⟩, ⟨τ, t default, Val.isubst (diag ρ.toSubst) t default⟩],
      by simp [XItem.ren, itemEqns], ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · simp at he
  | @eqn Zs τ M N =>
    obtain ⟨eqs₀, h₀, hsol₀⟩ := bindersEqns_isSome (ρ := ρ) Zs
    refine ⟨⟨τ, M, M.subst ρ.toSubst⟩ :: ⟨τ, N, N.subst ρ.toSubst⟩ :: eqs₀,
      by simp [XItem.ren, itemEqns, h₀], ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · exact hsol₀ e he
  | @norm τ t =>
    refine ⟨[⟨τ, t default, Val.isubst (diag ρ.toSubst) t default⟩],
      by simp [XItem.ren, itemEqns], ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · simp at he
  | @solFo τ x t =>
    refine ⟨[⟨τ, Term.var x, Term.var (ρ τ x)⟩,
      ⟨τ, t default, Val.isubst (diag ρ.toSubst) t default⟩], by simp [XItem.ren, itemEqns], ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hvar x
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · simp at he
  | @solSo τ X M =>
    refine ⟨[⟨τ, Term.var X, Term.var (ρ τ X)⟩, ⟨τ, M, M.subst ρ.toSubst⟩],
      by simp [XItem.ren, itemEqns], ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hvar X
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · simp at he

end ItemEqns

section Items

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Inhabited ι]

/-- **One item against another, by a renaming.** -/
def renItem (acc : RenAcc S α) (it it' : XItem S α ι) : Option (RenAcc S α) :=
  match itemEqns it it' with
  | some eqs => renEqns (Eqns.measure eqs + 1) eqs acc
  | none => none

theorem renItem_sub {acc acc' : RenAcc S α} {it it' : XItem S α ι}
    (h : renItem acc it it' = some acc') : ∀ p ∈ acc, p ∈ acc' := by
  rw [renItem] at h
  split at h
  · exact renEqns_sub _ _ acc acc' h
  · exact absurd h (by simp)

theorem renItem_ok {acc acc' : RenAcc S α} (hok : RenAcc.Ok acc) {it it' : XItem S α ι}
    (h : renItem acc it it' = some acc') : RenAcc.Ok acc' := by
  rw [renItem] at h
  split at h
  · exact renEqns_ok _ _ acc acc' hok h
  · exact absurd h (by simp)

theorem renItem_sound [Subsingleton ι] {acc acc' : RenAcc S α} {it it' : XItem S α ι}
    (h : renItem acc it it' = some acc') {ρ : Ren S α} (hag : RenAcc.Agrees ρ acc') :
    XItem.ren ρ it = it' := by
  rw [renItem] at h
  split at h
  case h_1 eqs heqs => exact itemEqns_sound heqs (renEqns_sound _ _ acc acc' h ρ hag)
  case h_2 => exact absurd h (by simp)

theorem renItem_isSome {ρ : Ren S α} (hinj : Ren.Injective ρ) {acc : RenAcc S α}
    (hag : RenAcc.Agrees ρ acc) (it : XItem S α ι) :
    ∃ acc', renItem acc it (XItem.ren ρ it) = some acc' ∧ RenAcc.Agrees ρ acc' := by
  obtain ⟨eqs, heqs, hsol⟩ := itemEqns_isSome (ρ := ρ) it
  rw [renItem, heqs]
  exact renEqns_isSome _ eqs acc ρ (Nat.lt_succ_self _) hinj hag hsol

end Items

/-! ## Systems, and the decision

The non-slack items positionally, then the slack ones each against any slack item of the other
system, the accumulator threaded through and the search backtracking over the candidates. -/

section Systems

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Inhabited ι]

/-- **Two lists of items, position by position.** -/
def renItems : RenAcc S α → List (XItem S α ι) → List (XItem S α ι) → Option (RenAcc S α)
  | acc, [], [] => some acc
  | acc, it :: l, it' :: l' =>
    match renItem acc it it' with
    | some acc' => renItems acc' l l'
    | none => none
  | _, _, _ => none

theorem renItems_sub : ∀ {acc acc' : RenAcc S α} {A B : List (XItem S α ι)},
    renItems acc A B = some acc' → ∀ p ∈ acc, p ∈ acc'
  | acc, acc', [], [], h, p, hp => by
    rw [renItems, Option.some.injEq] at h
    exact h ▸ hp
  | acc, acc', [], _ :: _, h, _, _ => by simp [renItems] at h
  | acc, acc', _ :: _, [], h, _, _ => by simp [renItems] at h
  | acc, acc', it :: l, it' :: l', h, p, hp => by
    rw [renItems] at h
    split at h
    case h_1 acc₁ h₁ => exact renItems_sub h p (renItem_sub h₁ p hp)
    case h_2 => exact absurd h (by simp)

theorem renItems_ok : ∀ {acc acc' : RenAcc S α} {A B : List (XItem S α ι)},
    RenAcc.Ok acc → renItems acc A B = some acc' → RenAcc.Ok acc'
  | acc, acc', [], [], hok, h => by
    rw [renItems, Option.some.injEq] at h
    exact h ▸ hok
  | acc, acc', [], _ :: _, _, h => by simp [renItems] at h
  | acc, acc', _ :: _, [], _, h => by simp [renItems] at h
  | acc, acc', it :: l, it' :: l', hok, h => by
    rw [renItems] at h
    split at h
    case h_1 acc₁ h₁ => exact renItems_ok (renItem_ok hok h₁) h
    case h_2 => exact absurd h (by simp)

theorem renItems_sound [Subsingleton ι] : ∀ {acc acc' : RenAcc S α} {A B : List (XItem S α ι)},
    renItems acc A B = some acc' → ∀ ρ : Ren S α, RenAcc.Agrees ρ acc' → xRen ρ A = B
  | _, _, [], [], _, _, _ => rfl
  | acc, acc', [], _ :: _, h, _, _ => by simp [renItems] at h
  | acc, acc', _ :: _, [], h, _, _ => by simp [renItems] at h
  | acc, acc', it :: l, it' :: l', h, ρ, hag => by
    rw [renItems] at h
    split at h
    case h_1 acc₁ h₁ =>
      rw [xRen_cons, renItem_sound h₁ (hag.mono (renItems_sub h)), renItems_sound h ρ hag]
    case h_2 => exact absurd h (by simp)

theorem renItems_isSome {ρ : Ren S α} (hinj : Ren.Injective ρ) :
    ∀ {acc : RenAcc S α}, RenAcc.Agrees ρ acc → ∀ A : List (XItem S α ι),
      ∃ acc', renItems acc A (xRen ρ A) = some acc' ∧ RenAcc.Agrees ρ acc'
  | acc, hag, [] => ⟨acc, rfl, hag⟩
  | acc, hag, it :: l => by
    obtain ⟨acc₁, h₁, hag₁⟩ := renItem_isSome hinj hag it
    obtain ⟨acc', h, hag'⟩ := renItems_isSome hinj hag₁ l
    exact ⟨acc', by rw [xRen_cons, renItems, h₁]; exact h, hag'⟩

/-- **Each slack item against any candidate**, backtracking. -/
def renSlack (cands : List (XItem S α ι)) :
    RenAcc S α → List (XItem S α ι) → Option (RenAcc S α)
  | acc, [] => some acc
  | acc, it :: rest =>
    cands.findSome? fun it' =>
      match renItem acc it it' with
      | some acc' => renSlack cands acc' rest
      | none => none

theorem renSlack_sub {cands : List (XItem S α ι)} :
    ∀ {acc acc' : RenAcc S α} {l : List (XItem S α ι)},
      renSlack cands acc l = some acc' → ∀ p ∈ acc, p ∈ acc'
  | acc, acc', [], h, p, hp => by
    rw [renSlack, Option.some.injEq] at h
    exact h ▸ hp
  | acc, acc', it :: rest, h, p, hp => by
    rw [renSlack] at h
    obtain ⟨it', -, hf⟩ := List.exists_of_findSome?_eq_some h
    split at hf
    case h_1 acc₁ h₁ => exact renSlack_sub hf p (renItem_sub h₁ p hp)
    case h_2 => exact absurd hf (by simp)

theorem renSlack_ok {cands : List (XItem S α ι)} :
    ∀ {acc acc' : RenAcc S α} {l : List (XItem S α ι)},
      RenAcc.Ok acc → renSlack cands acc l = some acc' → RenAcc.Ok acc'
  | acc, acc', [], hok, h => by
    rw [renSlack, Option.some.injEq] at h
    exact h ▸ hok
  | acc, acc', it :: rest, hok, h => by
    rw [renSlack] at h
    obtain ⟨it', -, hf⟩ := List.exists_of_findSome?_eq_some h
    split at hf
    case h_1 acc₁ h₁ => exact renSlack_ok (renItem_ok hok h₁) hf
    case h_2 => exact absurd hf (by simp)

theorem renSlack_sound [Subsingleton ι] {cands : List (XItem S α ι)} :
    ∀ {acc acc' : RenAcc S α} {l : List (XItem S α ι)}, renSlack cands acc l = some acc' →
      ∀ ρ : Ren S α, RenAcc.Agrees ρ acc' → ∀ it ∈ l, ∃ it' ∈ cands, XItem.ren ρ it = it'
  | _, _, [], _, _, _, _, h => absurd h (by simp)
  | acc, acc', it₀ :: rest, h, ρ, hag, it, hit => by
    rw [renSlack] at h
    obtain ⟨it', hit', hf⟩ := List.exists_of_findSome?_eq_some h
    split at hf
    case h_1 acc₁ h₁ =>
      rcases List.mem_cons.mp hit with rfl | hit
      · exact ⟨it', hit', renItem_sound h₁ (hag.mono (renSlack_sub hf))⟩
      · exact renSlack_sound hf ρ hag it hit
    case h_2 => exact absurd hf (by simp)

theorem renSlack_isSome {ρ : Ren S α} (hinj : Ren.Injective ρ) {cands : List (XItem S α ι)} :
    ∀ {acc : RenAcc S α} {l : List (XItem S α ι)}, RenAcc.Agrees ρ acc →
      (∀ it ∈ l, XItem.ren ρ it ∈ cands) → (renSlack cands acc l).isSome = true
  | _, [], _, _ => rfl
  | acc, it :: rest, hag, hmem => by
    obtain ⟨acc₁, h₁, hag₁⟩ := renItem_isSome hinj hag it
    have ih := renSlack_isSome hinj hag₁ fun it hit => hmem it (List.mem_cons_of_mem _ hit)
    rw [renSlack, List.findSome?_isSome_iff]
    refine ⟨XItem.ren ρ it, hmem it (List.mem_cons_self ..), ?_⟩
    rw [h₁]
    exact ih

/-- **The decision.** -/
def subsumesTest (Γ Γ' : XSystem S α ι) : Bool :=
  match renItems [] (xDropSlack Γ) (xDropSlack Γ') with
  | none => false
  | some acc => (renSlack (Γ'.filter XItem.isSlack) acc (Γ.filter XItem.isSlack)).isSome

/-- **Soundness**: a positive test is the stopping condition's subsumption. -/
theorem xSubsumes_of_subsumesTest [Subsingleton ι] {Γ Γ' : XSystem S α ι}
    (h : subsumesTest Γ Γ' = true) : XSubsumes Γ Γ' := by
  rw [subsumesTest] at h
  split at h
  case h_1 => exact absurd h (by simp)
  case h_2 acc₁ h₁ =>
    obtain ⟨acc₂, h₂⟩ := Option.isSome_iff_exists.mp h
    have hok : RenAcc.Ok acc₂ := renSlack_ok (renItems_ok RenAcc.ok_nil h₁) h₂
    obtain ⟨ρ, σ, hinv, hag⟩ := RenAcc.exists_renInv_of_ok hok
    refine ⟨ρ, σ, hinv, ?_, fun it hit hslack => ?_⟩
    · rw [xDropSlack_xRen]
      exact renItems_sound h₁ ρ (hag.mono (renSlack_sub h₂))
    · obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hit
      rw [XItem.isSlack_ren] at hslack
      obtain ⟨it', hit', heq⟩ := renSlack_sound h₂ ρ hag it₀ (List.mem_filter.mpr ⟨hit₀, hslack⟩)
      rw [heq]
      exact (List.mem_filter.mp hit').1

/-- **Completeness**: the subsumption passes the test. -/
theorem subsumesTest_of_xSubsumes {Γ Γ' : XSystem S α ι} (h : XSubsumes Γ Γ') :
    subsumesTest Γ Γ' = true := by
  obtain ⟨ρ, σ, hinv, heq, hslack⟩ := h
  rw [xDropSlack_xRen] at heq
  obtain ⟨acc₁, h₁, hag₁⟩ :=
    renItems_isSome hinv.injective (RenAcc.agrees_nil ρ) (xDropSlack Γ)
  rw [heq] at h₁
  rw [subsumesTest, h₁]
  refine renSlack_isSome hinv.injective hag₁ fun it hit => ?_
  obtain ⟨hmem, hs⟩ := List.mem_filter.mp hit
  exact List.mem_filter.mpr ⟨hslack _ (List.mem_map_of_mem hmem) (by rwa [XItem.isSlack_ren]),
    by rwa [XItem.isSlack_ren]⟩

/-- **So the stopping condition is decided.** -/
theorem subsumesTest_iff [Subsingleton ι] {Γ Γ' : XSystem S α ι} :
    subsumesTest Γ Γ' = true ↔ XSubsumes Γ Γ' :=
  ⟨xSubsumes_of_subsumesTest, subsumesTest_of_xSubsumes⟩

/-! ## Item equality, and the stopping condition at the identity renaming

The S-equivalence search prunes on `XSubN` — the same non-slack part as a list, the slack items
kept — which is what the measure's planks prove and what lets the pruned end's extra equations be
read at the source without a renaming. It is decided by item equality, and item equality by the
structural match above with a trivial accumulator: `renItem` either fails or finds the one renaming
carrying one item onto the other, and the items are equal exactly when that renaming is the identity
on what it maps. -/

/-- **Two items are equal**, decided directly by structural comparison (avoiding `renItem`). -/
def itemEqTest : XItem S α ι → XItem S α ι → Bool
  | @XItem.pub _ _ _ τ w, @XItem.pub _ _ _ τ' w' =>
    decide ((⟨τ, w⟩ : Sigma α) = ⟨τ', w'⟩)
  | @XItem.ded _ _ _ τ X t, @XItem.ded _ _ _ τ' X' t' =>
    if h : τ = τ' then
      decide ((⟨τ, X⟩ : Sigma α) = ⟨τ', X'⟩) && decide (h ▸ t default = t' default)
    else false
  | @XItem.eq _ _ _ τ u v, @XItem.eq _ _ _ τ' u' v' =>
    if h : τ = τ' then
      decide (h ▸ u default = u' default) && decide (h ▸ v default = v' default)
    else false
  | @XItem.neq _ _ _ τ u v, @XItem.neq _ _ _ τ' u' v' =>
    if h : τ = τ' then
      decide (h ▸ u default = u' default) && decide (h ▸ v default = v' default)
    else false
  | @XItem.know _ _ _ τ M t, @XItem.know _ _ _ τ' M' t' =>
    if h : τ = τ' then
      decide (h ▸ M = M') && decide (h ▸ t default = t' default)
    else false
  | @XItem.eqn _ _ _ Zs τ M N, @XItem.eqn _ _ _ Zs' τ' M' N' =>
    if h : τ = τ' then
      decide (Zs = Zs') && decide (h ▸ M = M') && decide (h ▸ N = N')
    else false
  | @XItem.norm _ _ _ τ t, @XItem.norm _ _ _ τ' t' =>
    if h : τ = τ' then decide (h ▸ t default = t' default) else false
  | @XItem.solFo _ _ _ τ x t, @XItem.solFo _ _ _ τ' x' t' =>
    if h : τ = τ' then
      decide ((⟨τ, x⟩ : Sigma α) = ⟨τ', x'⟩) && decide (h ▸ t default = t' default)
    else false
  | @XItem.solSo _ _ _ τ X M, @XItem.solSo _ _ _ τ' X' M' =>
    if h : τ = τ' then
      decide ((⟨τ, X⟩ : Sigma α) = ⟨τ', X'⟩) && decide (h ▸ M = M')
    else false
  | _, _ => false

theorem itemEqTest_iff [Subsingleton ι] {it it' : XItem S α ι} :
    itemEqTest it it' = true ↔ it = it' := by
  have hval : ∀ {τ : S.Srt} {t t' : Val S α ι τ}, t default = t' default ↔ t = t' := by
    intro τ t t'
    exact ⟨fun h => funext fun i => by rw [Subsingleton.elim i default, h], fun h => congrFun h _⟩
  cases it <;> cases it' <;>
    simp only [itemEqTest, Bool.false_eq_true, reduceCtorEq]
  · simp only [decide_eq_true_eq, Sigma.mk.injEq, XItem.pub.injEq]
  · split
    · rename_i h; subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Sigma.mk.injEq, true_and, heq_eq_eq,
        hval, XItem.ded.injEq]
    · rename_i h; exact ⟨fun hc => Bool.noConfusion hc, fun heq => (h (by cases heq; rfl)).elim⟩
  · split
    · rename_i h; subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq, hval, XItem.eq.injEq, true_and, heq_eq_eq]
    · rename_i h; exact ⟨fun hc => Bool.noConfusion hc, fun heq => (h (by cases heq; rfl)).elim⟩
  · split
    · rename_i h; subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq, hval, XItem.neq.injEq, true_and, heq_eq_eq]
    · rename_i h; exact ⟨fun hc => Bool.noConfusion hc, fun heq => (h (by cases heq; rfl)).elim⟩
  · split
    · rename_i h; subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq, hval, XItem.know.injEq, true_and, heq_eq_eq]
    · rename_i h; exact ⟨fun hc => Bool.noConfusion hc, fun heq => (h (by cases heq; rfl)).elim⟩
  · split
    · rename_i h; subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq, XItem.eqn.injEq, true_and, heq_eq_eq,
        and_assoc]
    · rename_i h; exact ⟨fun hc => Bool.noConfusion hc, fun heq => (h (by cases heq; rfl)).elim⟩
  · split
    · rename_i h; subst h
      simp only [decide_eq_true_eq, hval, XItem.norm.injEq, true_and, heq_eq_eq]
    · rename_i h; exact ⟨fun hc => Bool.noConfusion hc, fun heq => (h (by cases heq; rfl)).elim⟩
  · split
    · rename_i h; subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Sigma.mk.injEq, true_and, heq_eq_eq,
        hval, XItem.solFo.injEq]
    · rename_i h; exact ⟨fun hc => Bool.noConfusion hc, fun heq => (h (by cases heq; rfl)).elim⟩
  · split
    · rename_i h; subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Sigma.mk.injEq, true_and, heq_eq_eq,
        XItem.solSo.injEq]
    · rename_i h; exact ⟨fun hc => Bool.noConfusion hc, fun heq => (h (by cases heq; rfl)).elim⟩

/-- Lists of items, item by item. -/
def listEqTest : List (XItem S α ι) → List (XItem S α ι) → Bool
  | [], [] => true
  | it :: l, it' :: l' => itemEqTest it it' && listEqTest l l'
  | _, _ => false

theorem listEqTest_iff [Subsingleton ι] :
    ∀ {l l' : List (XItem S α ι)}, listEqTest l l' = true ↔ l = l'
  | [], [] => by simp [listEqTest]
  | [], _ :: _ => by simp [listEqTest]
  | _ :: _, [] => by simp [listEqTest]
  | it :: l, it' :: l' => by
    rw [listEqTest, Bool.and_eq_true, itemEqTest_iff, listEqTest_iff, List.cons.injEq]

/-- **The stopping condition at the identity renaming**: the non-slack parts are the same list,
and every slack item of the first system is an item of the second. -/
def subNTest (Γ Γ' : XSystem S α ι) : Bool :=
  listEqTest (xDropSlack Γ) (xDropSlack Γ') &&
    let s' := Γ'.filter XItem.isSlack
    (Γ.filter XItem.isSlack).all fun it => s'.any (itemEqTest it)

/-- **It decides `XSubN`.** -/
theorem subNTest_iff [Subsingleton ι] {Γ Γ' : XSystem S α ι} :
    subNTest Γ Γ' = true ↔ XSubN Γ Γ' := by
  rw [subNTest, Bool.and_eq_true, listEqTest_iff, List.all_eq_true, XSubN]
  refine and_congr Iff.rfl ⟨fun h it hit hs => ?_, fun h it hit => ?_⟩
  · obtain ⟨it', hit', heq⟩ := List.any_eq_true.mp (h it (List.mem_filter.mpr ⟨hit, hs⟩))
    rw [itemEqTest_iff] at heq
    exact heq ▸ (List.mem_filter.mp hit').1
  · obtain ⟨hmem, hs⟩ := List.mem_filter.mp hit
    exact List.any_eq_true.mpr
      ⟨it, List.mem_filter.mpr ⟨h it hmem hs, hs⟩, itemEqTest_iff.mpr rfl⟩

end Systems

end Compute
