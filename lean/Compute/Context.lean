import Compute.Steps
import Compute.Decomp
import Compute.Rewrite

/-!
# The two `Context` rules, enumerated

Layer 3's last two rules, and the only two that read §4.1's **decompositions**. `Context` fires at a
rewrite rule `l → r` of `ℛ`, a decomposition `D[l₁,…,lₙ,y₁,…,y_p,z₁,…,z_q]` of its left-hand side,
and an environment rule of the system for each `lᵢ` — so what the rule branches on is a choice
*per hole*, which is why `Compute/Deduce.lean`'s `piList` is not the right shape here and the
product is taken along the list of holes instead.

Three readings make the premises come out:

* the decomposition comes from `decompList`, which builds a `Decomp` outright for each public cut of
  the rule's left-hand side;
* the choice of an environment rule at each hole is a list of **dependent** triples
  `⟨q, M, t⟩`, so that the sort each `know` item carries is identified once, where the item is read
  (`knowList`), and never again;
* `rcp` and `tv` are then *lookups* in that list, which is what makes `hrules` and `hfresh` hold by
  construction: a hole of `d.ls` finds its chosen rule, and a hole of `d.ys ++ d.zs` finds nothing
  and so takes the fresh variable `Ys` gives it.

Both rules cut the system in two and put their block at the cut. The enumerators take **one** cut,
the end — `Γ₁ := Γ`, `Γ₂ := []` — which costs nothing in soundness (the rule allows any cut) and is
the cut whose conditions are *weakest*, the recipes' legality and the values' being covered both
being read in `Γ₁`. It is also the position the thesis' own `XContext₁Step.move` and
`XContext₂Step.move` show is available, up to the arity zone the block belongs to; making that
precise is completeness' business, not soundness'.
-/

namespace Compute

open Preliminaires Specification Procedure

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## What a block resolves -/

section BlockSolved

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **The block resolves nothing**: it is constraints, normality conditions and one equation, and
none of those records a variable as solved. So the unifier's well-formedness and the test that it
moves nothing the system has resolved can both be read at the system alone, which is what lets them
be transported without the block — and in particular without the family of names it binds. -/
theorem solvedVar_block₂ {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    (Ys : (q : Sigma (Hole S α)) → α q.1) (rcp : Subst S (Hole S α) α)
    (ctx' : Term S (Hole S α) τ₀) :
    ∀ it ∈ d.block₂ (ι := ι) Ys rcp ctx', XItem.solvedVar it = none := by
  intro it hit
  rw [Decomp.block₂] at hit
  rcases List.mem_append.mp hit with hit' | hit'
  · rcases List.mem_append.mp hit' with hit'' | hit''
    · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hit''
      rfl
    · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hit''
      rfl
  · rw [List.mem_singleton] at hit'
    subst hit'
    rfl

/-- And the same of `Context-1`'s block, which adds an environment rule. -/
theorem solvedVar_block₁ {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    (Ys : (q : Sigma (Hole S α)) → α q.1) (rcp rcp' : Subst S (Hole S α) α)
    (r : Term S α τ₀) : ∀ it ∈ d.block₁ (ι := ι) Ys rcp rcp' r, XItem.solvedVar it = none := by
  intro it hit
  rw [Decomp.block₁] at hit
  rcases List.mem_append.mp hit with hit' | hit'
  · rcases List.mem_append.mp hit' with hit'' | hit''
    · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hit''
      rfl
    · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hit''
      rfl
  · rcases List.mem_cons.mp hit' with rfl | hit''
    · rfl
    · rw [List.mem_singleton] at hit''
      subst hit''
      rfl

end BlockSolved

/-- **So a block in the middle of a system adds nothing to what it has resolved.** -/
theorem xSolved_middle {Γ₁ B Γ₂ : XSystem S α ι}
    (hB : ∀ it ∈ B, XItem.solvedVar it = none) :
    xSolved (Γ₁ ++ B ++ Γ₂) = xSolved (Γ₁ ++ Γ₂) := by
  ext p
  simp only [xSolved, Set.mem_ofPred_eq, List.map_append, List.mem_append]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · obtain ⟨it, hit, he⟩ := List.mem_map.mp h
      exact absurd (he.symm.trans (hB it hit)) (by simp)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h

/-! ## The environment rules at a sort

`hrules` asks for a `know` item of the system at the hole's own sort, and an item of the system
carries its sort with it. The sort is identified **here**, once, and what comes out is already at
the sort asked for.
-/

section Know

variable [DecidableEq S.Srt]

/-- **The environment rules of a system at a given sort.** -/
def knowList (τ : S.Srt) (Γ : XSystem S α ι) : List (Term S α τ × Val S α ι τ) :=
  Γ.filterMap fun it =>
    match it with
    | @XItem.know _ _ _ υ M t => if h : υ = τ then some (h ▸ M, h ▸ t) else none
    | _ => none

/-- **And each of them is one.** -/
theorem mem_knowList {τ : S.Srt} {Γ : XSystem S α ι} {M : Term S α τ} {t : Val S α ι τ}
    (h : (M, t) ∈ knowList τ Γ) : XItem.know M t ∈ Γ := by
  rw [knowList, List.mem_filterMap] at h
  obtain ⟨it, hit, he⟩ := h
  cases it with
  | @know υ M' t' =>
    by_cases hυ : υ = τ
    · subst hυ
      simp only [dite_eq_ite] at he
      obtain ⟨rfl, rfl⟩ := he
      exact hit
    · simp [hυ] at he
  | _ => exact absurd he (by simp)

/-- **And every environment rule of the system is in the list.** -/
theorem mem_knowList_of_know {τ : S.Srt} {Γ : XSystem S α ι} {M : Term S α τ}
    {t : Val S α ι τ} (h : XItem.know M t ∈ Γ) : (M, t) ∈ knowList τ Γ := by
  rw [knowList, List.mem_filterMap]
  exact ⟨XItem.know M t, h, by simp⟩

end Know

/-! ## A choice of environment rule at each hole -/

section Choice

variable [DecidableEq S.Srt]

/-- A hole together with the environment rule chosen for it. -/
abbrev HoleRule (S : Signature) (α : S.Srt → Type) (ι : Type) : Type :=
  (q : Sigma (Hole S α)) × Term S α q.1 × Val S α ι q.1

/-- **Every way of choosing an environment rule for each hole of a list.** -/
def choiceList (Γ : XSystem S α ι) : List (Sigma (Hole S α)) → List (List (HoleRule S α ι))
  | [] => [[]]
  | q :: qs => (knowList q.1 Γ).flatMap fun v =>
      (choiceList Γ qs).map fun cs => (⟨q, v⟩ : HoleRule S α ι) :: cs

/-- **What a choice holds are environment rules of the system.** -/
theorem mem_choiceList_know {Γ : XSystem S α ι} : ∀ {qs : List (Sigma (Hole S α))}
    {cs : List (HoleRule S α ι)}, cs ∈ choiceList Γ qs →
    ∀ c ∈ cs, XItem.know c.2.1 c.2.2 ∈ Γ
  | [], cs, h, c, hc => by
    rw [choiceList, List.mem_singleton] at h
    subst h
    simp at hc
  | q :: qs, cs, h, c, hc => by
    rw [choiceList, List.mem_flatMap] at h
    obtain ⟨v, hv, h⟩ := h
    rw [List.mem_map] at h
    obtain ⟨cs', hcs', rfl⟩ := h
    rcases List.mem_cons.mp hc with rfl | hc
    · exact mem_knowList hv
    · exact mem_choiceList_know hcs' c hc

/-- **Its keys are the list's holes** — no more. -/
theorem mem_choiceList_keys {Γ : XSystem S α ι} : ∀ {qs : List (Sigma (Hole S α))}
    {cs : List (HoleRule S α ι)}, cs ∈ choiceList Γ qs → ∀ c ∈ cs, c.1 ∈ qs
  | [], cs, h, c, hc => by
    rw [choiceList, List.mem_singleton] at h
    subst h
    simp at hc
  | q :: qs, cs, h, c, hc => by
    rw [choiceList, List.mem_flatMap] at h
    obtain ⟨v, hv, h⟩ := h
    rw [List.mem_map] at h
    obtain ⟨cs', hcs', rfl⟩ := h
    rcases List.mem_cons.mp hc with rfl | hc
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_choiceList_keys hcs' c hc)

end Choice

/-! ## Reading the choice back -/

section Lookup

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)]

/-- **The rule chosen for a hole**, if this hole was given one. -/
def lookupHole : List (HoleRule S α ι) → (q : Sigma (Hole S α)) →
    Option (Term S α q.1 × Val S α ι q.1)
  | [], _ => none
  | c :: rest, q =>
    if h : c.1 = q then
      some (cast (congrArg (fun r : Sigma (Hole S α) => Term S α r.1 × Val S α ι r.1) h) c.2)
    else lookupHole rest q

/-- **What it finds, it was given.** -/
theorem lookupHole_mem : ∀ {cs : List (HoleRule S α ι)} {q : Sigma (Hole S α)}
    {v : Term S α q.1 × Val S α ι q.1}, lookupHole cs q = some v →
    (⟨q, v⟩ : HoleRule S α ι) ∈ cs
  | [], _, _, h => by rw [lookupHole] at h; exact absurd h (by simp)
  | c :: rest, q, v, h => by
    rw [lookupHole] at h
    split at h
    case isTrue hc =>
      subst hc
      rw [Option.some.injEq] at h
      rw [← h]
      exact List.mem_cons_self ..
    case isFalse => exact List.mem_cons_of_mem _ (lookupHole_mem h)

/-- **And it finds something at every hole it was given.** -/
theorem lookupHole_isSome : ∀ {cs : List (HoleRule S α ι)} {q : Sigma (Hole S α)},
    (∃ v, (⟨q, v⟩ : HoleRule S α ι) ∈ cs) → (lookupHole cs q).isSome
  | [], _, ⟨_, hv⟩ => by simp at hv
  | c :: rest, q, ⟨v, hv⟩ => by
    rw [lookupHole]
    split
    case isTrue => simp
    case isFalse hc =>
      refine lookupHole_isSome ⟨v, ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact absurd rfl hc
      · exact hv

/-- **And no hole of the list is left without one.** -/
theorem choiceList_isSome {Γ : XSystem S α ι} : ∀ {qs : List (Sigma (Hole S α))}
    {cs : List (HoleRule S α ι)}, cs ∈ choiceList Γ qs → ∀ q ∈ qs,
    (lookupHole cs q).isSome
  | [], _, _, _, hq => by simp at hq
  | q₀ :: qs, cs, h, q, hq => by
    rw [choiceList, List.mem_flatMap] at h
    obtain ⟨v, hv, h⟩ := h
    rw [List.mem_map] at h
    obtain ⟨cs', hcs', rfl⟩ := h
    rcases List.mem_cons.mp hq with rfl | hq
    · exact lookupHole_isSome ⟨v, List.mem_cons_self ..⟩
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (choiceList_isSome hcs' q hq)
      exact lookupHole_isSome ⟨w, List.mem_cons_of_mem _ (lookupHole_mem hw)⟩

/-- **And every choice the rule could make is one the list makes.** This is what the `Context`
rules' completeness reads of it: the rule picks an environment rule of the system at each hole of
`d.ls`, and the enumeration of the choices makes every such pick — so the two steps agree at the
holes, which `rcpOf_of_lookup` and `tvOf_of_lookup` then read off. -/
theorem exists_mem_choiceList {Γ : XSystem S α ι} {rcp : Subst S (Hole S α) α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} :
    ∀ qs : List (Sigma (Hole S α)), (∀ q ∈ qs, XRule Γ (rcp q.1 q.2) (tv q.1 q.2)) →
    ∃ cs ∈ choiceList Γ qs, ∀ q ∈ qs, lookupHole cs q = some (rcp q.1 q.2, tv q.1 q.2)
  | [], _ => ⟨[], by rw [choiceList]; exact List.mem_singleton_self _, by simp⟩
  | q :: qs, h => by
    obtain ⟨cs, hcs, hlook⟩ :=
      exists_mem_choiceList qs fun r hr => h r (List.mem_cons_of_mem _ hr)
    refine ⟨(⟨q, rcp q.1 q.2, tv q.1 q.2⟩ : HoleRule S α ι) :: cs, ?_, fun r hr => ?_⟩
    · rw [choiceList, List.mem_flatMap]
      exact ⟨(rcp q.1 q.2, tv q.1 q.2), mem_knowList_of_know (h q (List.mem_cons_self ..)),
        List.mem_map.mpr ⟨cs, hcs, rfl⟩⟩
    · rw [lookupHole]
      split
      case isTrue hqr => subst hqr; rfl
      case isFalse hqr =>
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact absurd rfl hqr
        · exact hlook r hr'

end Lookup

/-! ## The two functions the rule asks for

`rcp` and `tv` are total functions of a hole, and the premises read them only at the holes of the
decomposition: `tv` only at `d.ls`, `rcp` there and at `d.ys ++ d.zs`, where it must be the fresh
variable. Both are *lookups*, so both hold by construction.
-/

section Data

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)]

/-- **The recipe each hole gets**: the chosen rule's at a hole it was given one for, and the fresh
variable at every other. -/
def rcpOf (cs : List (HoleRule S α ι)) (Ys : (q : Sigma (Hole S α)) → α q.1) :
    Subst S (Hole S α) α := fun τ m =>
  match lookupHole cs ⟨τ, m⟩ with
  | some v => v.1
  | none => Term.var (Ys ⟨τ, m⟩)

/-- **And the value that recipe computes**, where there is one. -/
def tvOf (cs : List (HoleRule S α ι)) : ∀ τ : S.Srt, Term S α τ → Val S α ι τ := fun τ m =>
  match lookupHole cs ⟨τ, m⟩ with
  | some v => v.2
  | none => fun _ => m

theorem rcpOf_of_lookup {cs : List (HoleRule S α ι)} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {τ : S.Srt} {m : Hole S α τ} {v : Term S α τ × Val S α ι τ}
    (h : lookupHole cs ⟨τ, m⟩ = some v) : rcpOf cs Ys τ m = v.1 := by
  simp only [rcpOf, h]

theorem tvOf_of_lookup {cs : List (HoleRule S α ι)} {τ : S.Srt} {m : Hole S α τ}
    {v : Term S α τ × Val S α ι τ} (h : lookupHole cs ⟨τ, m⟩ = some v) :
    tvOf cs τ m = v.2 := by
  simp only [tvOf, h]

/-- **`hrules`, by construction**: the recipe and the value a hole of the list gets are an
environment rule of the system. -/
theorem know_rcpOf {Γ : XSystem S α ι} {qs : List (Sigma (Hole S α))}
    {cs : List (HoleRule S α ι)} (hcs : cs ∈ choiceList Γ qs)
    (Ys : (q : Sigma (Hole S α)) → α q.1) {q : Sigma (Hole S α)} (hq : q ∈ qs) :
    XItem.know (rcpOf cs Ys q.1 q.2) (tvOf cs q.1 q.2) ∈ Γ := by
  obtain ⟨τ, m⟩ := q
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (choiceList_isSome hcs _ hq)
  rw [rcpOf_of_lookup hv, tvOf_of_lookup hv]
  exact mem_choiceList_know hcs _ (lookupHole_mem hv)

/-- **And `hfresh`, by construction too**: a hole the choice does not cover takes the fresh
variable. -/
theorem rcpOf_var {Γ : XSystem S α ι} {qs : List (Sigma (Hole S α))}
    {cs : List (HoleRule S α ι)} (hcs : cs ∈ choiceList Γ qs)
    (Ys : (q : Sigma (Hole S α)) → α q.1) {q : Sigma (Hole S α)} (hq : q ∉ qs) :
    rcpOf cs Ys q.1 q.2 = Term.var (Ys q) := by
  obtain ⟨τ, m⟩ := q
  cases h : lookupHole cs (⟨τ, m⟩ : Sigma (Hole S α)) with
  | none => simp only [rcpOf, h]
  | some v => exact absurd (mem_choiceList_keys hcs _ (lookupHole_mem h)) hq

end Data

/-! ## The problems the rule poses, and the variables it invents

Two problems, in the two orientations, and they are not the same problem:

* the **unifier** is taken of `tv q =? q` — the value the chosen rule computes against the term the
  hole stands for — which is `hmgu`'s own orientation;
* the **matcher** is taken the other way round, `q ≼ tv q`, because `hμfix`'s hypothesis is that
  *some* `ν` takes the `lᵢ` to those values. That premise is a **conditional**, and the only one in
  the ten rules: the enumerator discharges it by deciding its hypothesis (one-sided matching
  decides exactly that, `matchEqns_isSome`) and asking for its conclusion only when the hypothesis
  holds.

The variables the block introduces are minted last, against everything the rule asks them to avoid:
the system's variables, the unifier's own support, and the rule's variables at the holes.
-/

section Problems

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Inhabited ι]

/-- **The problem the step solves**: at each hole of `d.ls`, the term it stands for against the
value the rule chosen there computes — the hole's term on the **left**.

The orientation is not a presentation choice. §2.2's algorithm prefers the left side's variable
(`varSide`), so with the hole's term on the left its answer moves the *rule's* variables and leaves
the system's alone — which is exactly the **oriented** unifier the two `Context` rules need, their
premise `hμfix` being unsatisfiable by any other when the problem has a common matcher. Read the
other way round the algorithm would answer with a unifier that moves a variable of the system, the
rule's own premise would fail, and the enumerator would list no step at all in that case. -/
def ctxMatch (cs : List (HoleRule S α ι)) (ls : List (Sigma (Hole S α))) : Eqns S α :=
  ls.map fun q => ⟨q.1, q.2, tvOf cs q.1 q.2 (default : ι)⟩

/-- Whether the matching problem has an answer, which is `hμfix`'s hypothesis. -/
def ctxMatches (eqs : Eqns S α) : Bool := (matchEqns (Eqns.measure eqs + 1) eqs []).isSome

/-- **Whether a hole's own equation can be unified at all**: the one-equation problem the hole `q`
poses against the value of the rule chosen for it. -/
def holeUnifies (q : Sigma (Hole S α)) (v : Term S α q.1 × Val S α ι q.1) : Bool :=
  ! (unify [⟨q.1, q.2, v.2 (default : ι)⟩] ([] : Assoc S α)).isFail

/-- **The choices, pruned hole by hole.** `choiceList` is a product over the holes, so it is
`card(Φ)` to the power of their number, and `context₂At`/`context₁AtData` then unify each
combination and discard the ones that fail — every combination built, most thrown away. Here a hole
whose own equation has no unifier kills its branch at once, which is sound because a sub-problem
without a unifier forces the whole without one (`unify_fail_of_subset`): the enumerators keep
exactly what they kept (`mem_choiceList_of_mem_choiceListU`, `mem_choiceListU_of_unify`). -/
def choiceListU (Γ : XSystem S α ι) : List (Sigma (Hole S α)) → List (List (HoleRule S α ι))
  | [] => [[]]
  | q :: qs => (knowList q.1 Γ).flatMap fun v =>
      if holeUnifies q v then
        (choiceListU Γ qs).map fun cs => (⟨q, v⟩ : HoleRule S α ι) :: cs
      else []

/-- **Pruning only removes.** -/
theorem mem_choiceList_of_mem_choiceListU {Γ : XSystem S α ι} :
    ∀ {qs : List (Sigma (Hole S α))} {cs : List (HoleRule S α ι)},
    cs ∈ choiceListU Γ qs → cs ∈ choiceList Γ qs
  | [], cs, h => by rw [choiceListU] at h; rw [choiceList]; exact h
  | q :: qs, cs, h => by
    rw [choiceListU, List.mem_flatMap] at h
    obtain ⟨v, hv, h⟩ := h
    rw [choiceList, List.mem_flatMap]
    refine ⟨v, hv, ?_⟩
    split at h
    · obtain ⟨cs', hcs', rfl⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨cs', mem_choiceList_of_mem_choiceListU hcs', rfl⟩
    · exact absurd h (by simp)

omit [Inhabited ι] in
/-- A lookup past a head that is a different hole. -/
theorem lookupHole_cons_of_ne {q q' : Sigma (Hole S α)} {v : Term S α q.1 × Val S α ι q.1}
    {cs : List (HoleRule S α ι)} (h : q ≠ q') :
    lookupHole ((⟨q, v⟩ : HoleRule S α ι) :: cs) q' = lookupHole cs q' := by
  rw [lookupHole]
  split
  · rename_i hc; exact absurd hc h
  · rfl

/-- **And it removes nothing the enumerators keep**: a choice whose whole problem has a unifier
survives every one of the per-hole tests, the holes being listed once each (`Decomp.nodup`). -/
theorem mem_choiceListU_of_unify {Γ : XSystem S α ι} :
    ∀ {qs : List (Sigma (Hole S α))} {cs : List (HoleRule S α ι)}, qs.Nodup →
    cs ∈ choiceList Γ qs → unify (ctxMatch cs qs) ([] : Assoc S α) ≠ .fail →
    cs ∈ choiceListU Γ qs
  | [], cs, _, h, _ => by rw [choiceList] at h; rw [choiceListU]; exact h
  | q :: qs, cs, hnd, h, hne => by
    rw [choiceList, List.mem_flatMap] at h
    obtain ⟨v, hv, h⟩ := h
    obtain ⟨cs', hcs', rfl⟩ := List.mem_map.mp h
    have hhead : tvOf ((⟨q, v⟩ : HoleRule S α ι) :: cs') q.1 q.2 = v.2 :=
      tvOf_of_lookup (by
        rw [lookupHole]
        split
        · rfl
        · rename_i hc; exact absurd rfl hc)
    have hsplit : ctxMatch ((⟨q, v⟩ : HoleRule S α ι) :: cs') (q :: qs)
        = (⟨q.1, q.2, v.2 (default : ι)⟩ : (τ : S.Srt) × Term S α τ × Term S α τ) ::
          ctxMatch ((⟨q, v⟩ : HoleRule S α ι) :: cs') qs := by
      rw [ctxMatch, List.map_cons, ctxMatch, hhead]
    have htail : ctxMatch ((⟨q, v⟩ : HoleRule S α ι) :: cs') qs = ctxMatch cs' qs :=
      List.map_congr_left fun q' hq' => by
        rw [tvOf, tvOf,
          lookupHole_cons_of_ne (fun hc => (List.nodup_cons.mp hnd).1 (by rw [hc]; exact hq'))]
    rw [choiceListU, List.mem_flatMap]
    refine ⟨v, hv, ?_⟩
    have hnf : unify [(⟨q.1, q.2, v.2 (default : ι)⟩ : (τ : S.Srt) × Term S α τ × Term S α τ)]
        ([] : Assoc S α) ≠ .fail := by
      intro hfail
      refine hne (unify_fail_of_subset ?_ hfail)
      intro e he
      rw [List.mem_singleton] at he
      rw [hsplit, he]
      exact List.mem_cons_self ..
    have hq : holeUnifies q v = true := by
      rw [holeUnifies]
      cases h' : unify [(⟨q.1, q.2, v.2 (default : ι)⟩ : (τ : S.Srt) × Term S α τ × Term S α τ)]
          ([] : Assoc S α) with
      | fail => exact absurd h' hnf
      | success _ => simp [Answer.isFail]
    simp only [hq, ite_true]
    refine List.mem_map.mpr ⟨cs', mem_choiceListU_of_unify (List.nodup_cons.mp hnd).2 hcs' ?_, rfl⟩
    rw [← htail]
    intro hfail
    refine hne (unify_fail_of_subset ?_ hfail)
    intro e he
    rw [hsplit]
    exact List.mem_cons_of_mem _ he

/-- **What the problem's variables are**: the holes' own and their values'. -/
theorem mem_eqnVars_ctxMatch [Subsingleton ι] {cs : List (HoleRule S α ι)} :
    ∀ {ls : List (Sigma (Hole S α))} {p : Sigma α}, p ∈ eqnVars (ctxMatch cs ls) →
    ∃ q ∈ ls, p ∈ Val.vars (tvOf cs q.1 q.2) ∪ ↑(q.2).varFinset
  | [], p, hp => by rw [ctxMatch] at hp; simp at hp
  | q :: qs, p, hp => by
    rw [ctxMatch, List.map_cons, eqnVars_cons] at hp
    simp only [Finset.mem_union] at hp
    rcases hp with (hp | hp) | hp
    · exact ⟨q, List.mem_cons_self .., Or.inr hp⟩
    · exact ⟨q, List.mem_cons_self .., Or.inl (by
        rw [vars_eq_varFinset (tvOf cs q.1 q.2) (default : ι)]
        exact hp)⟩
    · obtain ⟨q', hq', h⟩ := mem_eqnVars_ctxMatch hp
      exact ⟨q', List.mem_cons_of_mem _ hq', h⟩

end Problems

section Forbid

variable [DecidableEq (Sigma α)] [Fintype ι]

/-- The set the block's fresh variables are minted against. -/
def ctxForbid (Γ : XSystem S α ι) (σ : Assoc S α) (ps : List (Sigma (Hole S α))) :
    Finset (Sigma α) :=
  xVarsFinset Γ ∪ (Assoc.dom σ).toFinset ∪ ps.foldr (fun q acc => (q.2).varFinset ∪ acc) ∅

theorem mem_foldr_holeVars :
    ∀ {ps : List (Sigma (Hole S α))} {q : Sigma (Hole S α)}, q ∈ ps →
    ∀ {p : Sigma α}, p ∈ (q.2).varFinset →
    p ∈ ps.foldr (fun q acc => (q.2).varFinset ∪ acc) (∅ : Finset (Sigma α))
  | [], _, hq, _, _ => by simp at hq
  | _ :: ps, q, hq, p, hp => by
    rw [List.foldr_cons, Finset.mem_union]
    rcases List.mem_cons.mp hq with rfl | hq
    · exact Or.inl hp
    · exact Or.inr (mem_foldr_holeVars hq hp)

theorem mem_ctxForbid_of_mem_vars {Γ : XSystem S α ι} {σ : Assoc S α}
    {ps : List (Sigma (Hole S α))} {q : Sigma (Hole S α)} (hq : q ∈ ps) {p : Sigma α}
    (hp : p ∈ (q.2).varFinset) : p ∈ ctxForbid Γ σ ps :=
  Finset.mem_union_right _ (mem_foldr_holeVars hq hp)

theorem mem_ctxForbid_of_mem_xVars {Γ : XSystem S α ι} {σ : Assoc S α}
    {ps : List (Sigma (Hole S α))} {p : Sigma α} (hp : p ∈ xVars Γ) : p ∈ ctxForbid Γ σ ps :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (mem_xVarsFinset.mpr hp))

theorem mem_ctxForbid_of_mem_dom {Γ : XSystem S α ι} {σ : Assoc S α}
    {ps : List (Sigma (Hole S α))} {p : Sigma α} (hp : p ∈ Assoc.dom σ) :
    p ∈ ctxForbid Γ σ ps :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr hp))

end Forbid

/-! ## Two readings of a decomposition -/

section Reading

variable [Kinds S] [DecidableEq (Sigma α)]

/-- A hole standing for a variable is not one of the `lᵢ`: the three groups are disjoint, which is
what `Decomp.nodup` says. -/
theorem not_mem_ls {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l) {q : Sigma (Hole S α)}
    (hq : q ∈ d.ys ++ d.zs) : q ∉ d.ls := by
  obtain ⟨hlsys, -, hdisj⟩ := List.nodup_append.mp d.nodup
  obtain ⟨-, -, hdisj'⟩ := List.nodup_append.mp hlsys
  rcases List.mem_append.mp hq with hq | hq
  · exact fun hc => hdisj' q hc q hq rfl
  · exact fun hc => hdisj q (List.mem_append_left _ hc) q hq rfl

/-- A hole standing for one of the `lᵢ` or their variables is not a `z`-hole. -/
theorem not_mem_zs {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l) {q : Sigma (Hole S α)}
    (hq : q ∈ d.ls ++ d.ys) : q ∉ d.zs := by
  obtain ⟨-, -, hdisj⟩ := List.nodup_append.mp d.nodup
  exact fun hc => hdisj q hq q hc rfl

/-- **A context that is not a bare hole is `Proper`** — which is what the test reads. -/
theorem proper_of_isApp {τ₀ : S.Srt} {l : Term S α τ₀} {d : Decomp l}
    (h : isApp d.ctx = true) : d.Proper := by
  intro m
  cases hctx : d.ctx with
  | var x => rw [hctx] at h; exact absurd h (by simp)
  | app f hf ts => simp

end Reading

/-! ## `Context-2`

The branch that learns **no** environment rule: the rule's right-hand side is covered by the same
decomposition, and the block records only the equation between the recipe for `l` and the recipe
for `r`.
-/

section Ys

variable [Kinds S] [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Fresh S α]
  [Fintype ι]

/-- **The variables the block introduces**, minted against everything the rule asks them to
avoid: the system's variables, the unifier's own support, and the rule's variables at the holes. -/
def ctxYs {τ₀ : S.Srt} {l : Term S α τ₀} (Γ : XSystem S α ι) (σ : Assoc S α) (d : Decomp l) :
    (q : Sigma (Hole S α)) → α q.1 :=
  freshKeyList (ctxForbid Γ σ d.pars) (d.ys ++ d.zs)

theorem ctxYs_notMem {τ₀ : S.Srt} {l : Term S α τ₀} (Γ : XSystem S α ι) (σ : Assoc S α)
    (d : Decomp l) (q : Sigma (Hole S α)) :
    (⟨q.1, ctxYs Γ σ d q⟩ : Sigma α) ∉ ctxForbid Γ σ d.pars :=
  freshKeyList_notMem _ _ q

theorem ctxYs_inj {τ₀ : S.Srt} {l : Term S α τ₀} (Γ : XSystem S α ι) (σ : Assoc S α)
    (d : Decomp l) {q : Sigma (Hole S α)} (hq : q ∈ d.ys ++ d.zs) {q' : Sigma (Hole S α)}
    (hq' : q' ∈ d.ys ++ d.zs)
    (h : (⟨q.1, ctxYs Γ σ d q⟩ : Sigma α) = ⟨q'.1, ctxYs Γ σ d q'⟩) : q = q' :=
  freshKeyList_inj _ _ q hq q' hq' h

end Ys

/-! ## The end of an arity zone

The two `Context` rules insert their block at a cut of the system, and §4.5's measure reads the cut
at the **end of an arity zone**: every constraint after it stands at a strictly higher level, so no
constraint of the same arity follows the block. Without it, a `Coalesce` of the pre-resolution run
that follows can keep the block's constraint and record the system's own, and the order of the
system's items is lost — which is what the stopping condition's list-exact order cannot afford. So
the enumerators take the cuts at zone ends only; the completeness construction, which puts the block
immediately before the constraint it works at, is moved to the zone end of that constraint
(`XContext₂Prem.move`), the block and the par-free tail it jumps over being interchangeable for
every reading the construction carries. -/

section ZoneEnd

variable [DecidableEq (Sigma α)]

/-- **Whether a cut is the end of an arity zone.** -/
def zoneEndTest (Γ₁ Γ₂ : XSystem S α ι) : Bool :=
  (xDedList Γ₂).all fun p => decide (nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p)

theorem zoneEndTest_iff {Γ₁ Γ₂ : XSystem S α ι} :
    zoneEndTest Γ₁ Γ₂ = true ↔ ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p := by
  rw [zoneEndTest, List.all_eq_true]
  constructor
  · exact fun h p hp => decide_eq_true_iff.mp (h p (mem_xDedList.mpr hp))
  · exact fun h p hp => decide_eq_true_iff.mpr (h p (mem_xDedList.mp hp))

/-- **The cuts at zone ends.** -/
def zoneCuts (Γ : XSystem S α ι) : List (XSystem S α ι × XSystem S α ι) :=
  (cuts Γ).filter fun c => zoneEndTest c.1 c.2

theorem eq_of_mem_zoneCuts {Γ : XSystem S α ι} {c : XSystem S α ι × XSystem S α ι}
    (h : c ∈ zoneCuts Γ) : Γ = c.1 ++ c.2 :=
  eq_of_mem_cuts (List.mem_filter.mp h).1

theorem zone_of_mem_zoneCuts {Γ : XSystem S α ι} {c : XSystem S α ι × XSystem S α ι}
    (h : c ∈ zoneCuts Γ) : ∀ p ∈ xDed c.2, nPars c.1 < dedLevel (c.1 ++ c.2) p :=
  zoneEndTest_iff.mp (List.mem_filter.mp h).2

theorem mem_zoneCuts_of_eq {Γ₁ Γ₂ : XSystem S α ι}
    (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p) :
    (Γ₁, Γ₂) ∈ zoneCuts (Γ₁ ++ Γ₂) :=
  List.mem_filter.mpr ⟨mem_cuts_of_eq Γ₁ Γ₂, zoneEndTest_iff.mpr hzone⟩

end ZoneEnd

section Context₂Ok

variable [Kinds S] [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Fresh S α]
  [Inhabited ι] [Fintype ι]

/-- **The tests `Context-2` asks**, all of them finite. The last is `hμfix`'s **conditional**: the
unifier must fix the system's variables, but only when the `lᵢ` can be matched into the values the
chosen rules compute. -/
def Context₂Ok (Γ₁ Γ₂ : XSystem S α ι) {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    (ctx' : Term S (Hole S α) τ₀) (cs : List (HoleRule S α ι)) (σ : Assoc S α) : Prop :=
  isApp d.ctx = true ∧
  (∀ q ∈ holeList ctx', q ∈ d.pars) ∧
  (∀ q ∈ d.ls, XRecipeOpen Γ₁ (rcpOf cs (ctxYs (Γ₁ ++ Γ₂) σ d) q.1 q.2)) ∧
  (∀ q ∈ d.ls, ∀ p ∈ Val.varsFinset (tvOf cs q.1 q.2), p ∈ xCoveredFinset Γ₁) ∧
  (∀ p ∈ Assoc.dom σ, p ∉ xIntroFinset (Γ₁ ++ Γ₂)) ∧
  (∀ p ∈ Assoc.dom σ, ∀ q ∈ (Assoc.toSubst σ p.1 p.2).varFinset,
    q ∉ xSolvedFinset (Γ₁ ++ Γ₂)) ∧
  (∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xSolvedFinset (Γ₁ ++ Γ₂)) ∧
  (∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVarsFinset (Γ₁ ++ Γ₂)) ∧
  (∀ p ∈ Assoc.dom σ, p ∉ xSolvedFinset (Γ₁ ++
    d.block₂ (ctxYs (Γ₁ ++ Γ₂) σ d) (rcpOf cs (ctxYs (Γ₁ ++ Γ₂) σ d)) ctx' ++ Γ₂)) ∧
  (ctxMatches (ctxMatch cs d.ls) = false ∨
    ∀ p ∈ xVarsFinset (Γ₁ ++ Γ₂), Assoc.toSubst σ p.1 p.2 = Term.var p.2)

/-- **The premises `Context-2`'s step is made of**, read off the enumerator's guard: the
unifier's answer and `Context₂Ok` are the bundle. -/
theorem context₂Prem_of_ok [Subsingleton ι] {R : Rules S α}
    {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀} {d : Decomp l}
    {ctx' : Term S (Hole S α) τ₀} {cs : List (HoleRule S α ι)} {σ : Assoc S α}
    (hR : (⟨τ₀, l, r⟩ : Rule S α) ∈ R) (hpub' : PubTerm ctx')
    (hinst' : ctx'.subst (fun _ m => m) = r)
    (hcs : cs ∈ choiceList (Γ₁ ++ Γ₂) d.ls)
    (hu : unify (ctxMatch cs d.ls) [] = .success σ)
    (htests : Context₂Ok Γ₁ Γ₂ d ctx' cs σ) :
    XContext₂Prem R Γ₁ Γ₂ (r := r) d ctx' (rcpOf cs (ctxYs (Γ₁ ++ Γ₂) σ d)) (tvOf cs)
      (ctxYs (Γ₁ ++ Γ₂) σ d) (Assoc.toSubst σ) (Assoc.dom σ) := by
  obtain ⟨happ, hvars', hleg, hcov, hintro, himgsol, hqfo, hqfresh, hfosol, hfix⟩ := htests
  obtain ⟨hmgu, -, himgIn, -, -⟩ := unify_spec hu
  refine ⟨hR, proper_of_isApp happ, hpub', hinst',
    fun q hq => hvars' q (mem_holeList.mpr hq),
    fun q hq => know_rcpOf hcs _ hq,
    fun q hq => rcpOf_var hcs _ (not_mem_ls d hq),
    ?_, ?_, fun p hp => Assoc.toSubst_eq_var_of_not_mem_dom hp, ?_, ?_, ?_, ?_, ?_,
    unify_dom_nodup hu, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- hunif
    intro q hq
    refine (isubst_diag_eq_iff (default : ι)).mpr ?_
    exact (hmgu.unifies (⟨q.1, q.2, tvOf cs q.1 q.2 (default : ι)⟩ : Rule S α)
      (List.mem_map.mpr ⟨q, hq, rfl⟩)).symm
  · -- hμ
    intro p hp
    refine Assoc.toSubst_eq_var_of_not_mem_dom fun hc => ?_
    exact hfosol p hc (mem_xSolvedFinset.mpr hp)
  · -- hxs
    exact fun p hp => mem_eqnVars_ctxMatch (unify_dom_subset hu hp)
  · -- hleg
    exact hleg
  · -- hcovls
    exact fun q hq p hp => mem_xCoveredFinset.mp (hcov q hq p (Val.mem_varsFinset hp))
  · -- hYnew
    intro q hq hc
    refine absurd ?_ (ctxYs_notMem (Γ₁ ++ Γ₂) σ d q)
    rcases hc with hc | hc
    · rcases hc with hc | hc
      · exact mem_ctxForbid_of_mem_xVars hc
      · exact mem_ctxForbid_of_mem_dom hc
    · obtain ⟨q', hq', hc⟩ := Set.mem_iUnion₂.mp hc
      exact mem_ctxForbid_of_mem_vars hq' (by simpa using hc)
  · -- hYinj
    exact fun q hq q' hq' heq => ctxYs_inj (Γ₁ ++ Γ₂) σ d hq hq' heq
  · -- hxsfresh
    exact fun p hp hc => hintro p hp (mem_xIntroFinset.mpr hc)
  · -- hμimg
    exact fun p hp q hq => ⟨unify_img_not_mem_dom hu hp hq,
      fun hc => himgsol p hp q hq (mem_xSolvedFinset.mpr hc)⟩
  · -- hqfo
    exact fun q hq p hp hc => hqfo q hq p hp (mem_xSolvedFinset.mpr hc)
  · -- hqfresh
    exact fun q hq p hp hc => hqfresh q hq p hp (mem_xVarsFinset.mpr hc)
  · -- hμvars
    exact fun p hp q hq => mem_eqnVars_ctxMatch (himgIn p (unify_dom_subset hu hp) q hq)
  · -- hmgu
    intro i
    have hlist : (d.ls.map fun q => (⟨q.1, tvOf cs q.1 q.2 i, q.2⟩ : Rule S α))
        = (ctxMatch cs d.ls).map fun e => (⟨e.1, e.2.2, e.2.1⟩ : Rule S α) := by
      rw [ctxMatch, List.map_map]
      refine List.map_congr_left fun q _ => ?_
      simp only [Function.comp_apply]
      rw [val_apply_eq (tvOf cs q.1 q.2) i (default : ι)]
    rw [hlist]
    exact hmgu.swap
  · -- hμfix
    rintro i ⟨ν, hν⟩ p hp
    rcases hfix with hnone | hfixall
    · exfalso
      obtain ⟨σ', hσ'⟩ := matchEqns_isSome (Eqns.measure (ctxMatch cs d.ls) + 1)
        (ctxMatch cs d.ls) [] ν (Nat.lt_succ_self _) (Assoc.agrees_nil ν) (by
          intro e he
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
          rw [val_apply_eq (tvOf cs q.1 q.2) (default : ι) i]
          exact hν q hq)
      rw [ctxMatches, hσ'] at hnone
      exact absurd hnone (by simp)
    · exact hfixall p (mem_xVarsFinset.mpr hp)

end Context₂Ok

section Context₂

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι]

instance decidableContext₂Ok {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l : Term S α τ₀}
    {d : Decomp l} {ctx' : Term S (Hole S α) τ₀} {cs : List (HoleRule S α ι)} {σ : Assoc S α} :
    Decidable (Context₂Ok Γ₁ Γ₂ d ctx' cs σ) :=
  decidable_of_iff (isApp d.ctx = true ∧
    (∀ q ∈ holeList ctx', q ∈ d.pars) ∧
    (∀ q ∈ d.ls, XRecipeOpen Γ₁ (rcpOf cs (ctxYs (Γ₁ ++ Γ₂) σ d) q.1 q.2)) ∧
    (∀ q ∈ d.ls, ∀ p ∈ Val.varsFinset (tvOf cs q.1 q.2), p ∈ xCoveredFinset Γ₁) ∧
    (∀ p ∈ Assoc.dom σ, p ∉ xIntroFinset (Γ₁ ++ Γ₂)) ∧
    (∀ p ∈ Assoc.dom σ, ∀ q ∈ (Assoc.toSubst σ p.1 p.2).varFinset,
      q ∉ xSolvedFinset (Γ₁ ++ Γ₂)) ∧
    (∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xSolvedFinset (Γ₁ ++ Γ₂)) ∧
    (∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVarsFinset (Γ₁ ++ Γ₂)) ∧
    (∀ p ∈ Assoc.dom σ, p ∉ xSolvedFinset (Γ₁ ++
      d.block₂ (ctxYs (Γ₁ ++ Γ₂) σ d) (rcpOf cs (ctxYs (Γ₁ ++ Γ₂) σ d)) ctx' ++ Γ₂)) ∧
    (ctxMatches (ctxMatch cs d.ls) = false ∨
      ∀ p ∈ xVarsFinset (Γ₁ ++ Γ₂), Assoc.toSubst σ p.1 p.2 = Term.var p.2)) Iff.rfl

/-- **`Context-2` at a rule, a decomposition, a cut of the right-hand side and a choice.** -/
def context₂At (Γ₁ Γ₂ : XSystem S α ι) {τ₀ : S.Srt} {l : Term S α τ₀}
    (d : Decomp l) (ctx' : Term S (Hole S α) τ₀) (cs : List (HoleRule S α ι)) :
    List (XSystem S α ι) :=
  match unify (ctxMatch cs d.ls) [] with
  | .success σ =>
    if Context₂Ok Γ₁ Γ₂ d ctx' cs σ then
      [xSubstFo (Assoc.toSubst σ)
          (Γ₁ ++ d.block₂ (ctxYs (Γ₁ ++ Γ₂) σ d) (rcpOf cs (ctxYs (Γ₁ ++ Γ₂) σ d)) ctx' ++ Γ₂) ++
        xRecordsFo (Assoc.dom σ) (Assoc.toSubst σ)]
    else []
  | _ => []

theorem context₂At_success {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt}
    {l : Term S α τ₀} {d : Decomp l} {ctx' : Term S (Hole S α) τ₀}
    {cs : List (HoleRule S α ι)} {σ : Assoc S α}
    (h : unify (ctxMatch cs d.ls) [] = .success σ) :
    context₂At Γ₁ Γ₂ d ctx' cs =
      (if Context₂Ok Γ₁ Γ₂ d ctx' cs σ then
        [xSubstFo (Assoc.toSubst σ)
            (Γ₁ ++ d.block₂ (ctxYs (Γ₁ ++ Γ₂) σ d) (rcpOf cs (ctxYs (Γ₁ ++ Γ₂) σ d)) ctx' ++ Γ₂) ++
          xRecordsFo (Assoc.dom σ) (Assoc.toSubst σ)]
      else []) := by
  rw [context₂At, h]

theorem context₂At_fail {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt}
    {l : Term S α τ₀} {d : Decomp l} {ctx' : Term S (Hole S α) τ₀}
    {cs : List (HoleRule S α ι)} (h : unify (ctxMatch cs d.ls) [] = .fail) :
    context₂At Γ₁ Γ₂ d ctx' cs = [] := by
  rw [context₂At, h]

/-- **The premises the step is made of**, given what the dispatch knows about the rule: the bundle
`XContext₂Prem` at the enumerator's own data — the unifier the algorithm computes, the recipes and
values looked up in the choice, the family of names minted at the cut. -/
theorem context₂At_prem [Subsingleton ι] {R : Rules S α}
    {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀} {d : Decomp l}
    {ctx' : Term S (Hole S α) τ₀} {cs : List (HoleRule S α ι)} {Δ : XSystem S α ι}
    (hR : (⟨τ₀, l, r⟩ : Rule S α) ∈ R) (hpub' : PubTerm ctx')
    (hinst' : ctx'.subst (fun _ m => m) = r)
    (hcs : cs ∈ choiceList (Γ₁ ++ Γ₂) d.ls)
    (h : Δ ∈ context₂At Γ₁ Γ₂ d ctx' cs) :
    ∃ σ : Assoc S α,
      Δ = xSubstFo (Assoc.toSubst σ)
          (Γ₁ ++ d.block₂ (ctxYs (Γ₁ ++ Γ₂) σ d) (rcpOf cs (ctxYs (Γ₁ ++ Γ₂) σ d)) ctx' ++ Γ₂) ++
        xRecordsFo (Assoc.dom σ) (Assoc.toSubst σ) ∧
      XContext₂Prem R Γ₁ Γ₂ (r := r) d ctx' (rcpOf cs (ctxYs (Γ₁ ++ Γ₂) σ d)) (tvOf cs)
        (ctxYs (Γ₁ ++ Γ₂) σ d) (Assoc.toSubst σ) (Assoc.dom σ) := by
  cases hu : unify (ctxMatch cs d.ls) [] with
  | fail => rw [context₂At_fail hu] at h; exact absurd h (by simp)
  | success σ =>
    rw [context₂At_success hu] at h
    split at h
    case isFalse => exact absurd h (by simp)
    case isTrue htests =>
      rw [List.mem_singleton] at h
      subst h
      exact ⟨σ, rfl, context₂Prem_of_ok hR hpub' hinst' hcs hu htests⟩

/-- **Soundness.** -/
theorem context₂At_sound [Subsingleton ι] {R : Rules S α}
    {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀} {d : Decomp l}
    {ctx' : Term S (Hole S α) τ₀} {cs : List (HoleRule S α ι)} {Δ : XSystem S α ι}
    (hR : (⟨τ₀, l, r⟩ : Rule S α) ∈ R) (hpub' : PubTerm ctx')
    (hinst' : ctx'.subst (fun _ m => m) = r)
    (hcs : cs ∈ choiceList (Γ₁ ++ Γ₂) d.ls)
    (h : Δ ∈ context₂At Γ₁ Γ₂ d ctx' cs) : XMainStep R (Γ₁ ++ Γ₂) Δ := by
  obtain ⟨σ, rfl, hprem⟩ := context₂At_prem hR hpub' hinst' hcs h
  exact hprem.toStep.toMainStep

/-- **Completeness of the step at the datum the enumerator makes.** `Context-2` branches on the
nose there, as the other rules that unify do: the unifier is determined by the problem and by the
records (`Mgu.eq_of_suppIn`, both hypotheses being premises of the rule), and everything else the
step chooses — the cut, the decomposition, the second context, the rule at each hole and the family
of names the block binds — is read here at the enumerator's own choice of it. Each of the ten checks
is one of the rule's premises, through layer 0's twins. -/
theorem context₂At_complete [Subsingleton ι] {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt}
    {l : Term S α τ₀} (d : Decomp l) {ctx' : Term S (Hole S α) τ₀} {cs : List (HoleRule S α ι)}
    {σa : Assoc S α} {μ : Subst S α α}
    (hu : unify (ctxMatch cs d.ls) [] = .success σa)
    (hmgu : ∀ i : ι, Mgu μ (d.ls.map fun q => (⟨q.1, tvOf cs q.1 q.2 i, q.2⟩ : Rule S α)))
    (hsupp : ∀ p : Sigma α, p ∉ Assoc.dom σa → μ p.1 p.2 = Term.var p.2)
    (himgdom : ∀ p ∈ Assoc.dom σa, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ Assoc.dom σa)
    (hproper : d.Proper)
    (hvars' : ∀ q : Sigma (Hole S α), HoleIn q ctx' → q ∈ d.pars)
    (hleg : ∀ q ∈ d.ls, XRecipeOpen Γ₁ (rcpOf cs (ctxYs (Γ₁ ++ Γ₂) σa d) q.1 q.2))
    (hcovls : ∀ q ∈ d.ls, Val.vars (tvOf cs q.1 q.2) ⊆ xCovered Γ₁)
    (hxsfresh : ∀ p ∈ Assoc.dom σa, p ∉ xIntro (Γ₁ ++ Γ₂))
    (himgsol : ∀ p ∈ Assoc.dom σa, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xSolved (Γ₁ ++ Γ₂))
    (hqfo : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xSolved (Γ₁ ++ Γ₂))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hμ : FoOk μ (Γ₁ ++ Γ₂))
    (hμfix : ctxMatches (ctxMatch cs d.ls) = true →
      ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2) :
    xSubstFo μ (Γ₁ ++ d.block₂ (ctxYs (Γ₁ ++ Γ₂) σa d)
          (rcpOf cs (ctxYs (Γ₁ ++ Γ₂) σa d)) ctx' ++ Γ₂)
        ++ xRecordsFo (Assoc.dom σa) μ
      ∈ context₂At Γ₁ Γ₂ d ctx' cs := by
  have hlist : (ctxMatch cs d.ls).map (fun e => (⟨e.1, e.2.2, e.2.1⟩ : Rule S α))
      = d.ls.map fun q => (⟨q.1, tvOf cs q.1 q.2 (default : ι), q.2⟩ : Rule S α) := by
    rw [ctxMatch, List.map_map]
    rfl
  obtain rfl : μ = Assoc.toSubst σa := funext fun υ => funext fun x =>
    (hmgu (default : ι)).eq_of_suppIn (hlist ▸ (unify_spec hu).1.swap) hsupp
      (fun p hp => Assoc.toSubst_eq_var_of_not_mem_dom hp) himgdom ⟨υ, x⟩
  rw [context₂At_success hu]
  split
  · exact List.mem_singleton.mpr rfl
  · next hc =>
    refine absurd ⟨?_, fun q hq => hvars' q (mem_holeList.mp hq), hleg,
      fun q hq p hp => mem_xCoveredFinset.mpr (hcovls q hq (Val.mem_vars_of_mem_varsFinset hp)),
      fun p hp hm => hxsfresh p hp (mem_xIntroFinset.mp hm),
      fun p hp q hq hm => himgsol p hp q hq (mem_xSolvedFinset.mp hm),
      fun q hq p hp hm => hqfo q hq p hp (mem_xSolvedFinset.mp hm),
      fun q hq p hp hm => hqfresh q hq p hp (mem_xVarsFinset.mp hm),
      fun p hp hm => unify_moves_dom hu hp (hμ p (by
        rw [← xSolved_middle (solvedVar_block₂ d _ _ ctx')]
        exact mem_xSolvedFinset.mp hm)), ?_⟩ hc
    · cases hctx : d.ctx with
      | var m => exact absurd hctx (hproper m)
      | app f hf args => rfl
    · cases hm : ctxMatches (ctxMatch cs d.ls) with
      | false => exact Or.inl rfl
      | true => exact Or.inr fun p hp => hμfix hm p (mem_xVarsFinset.mp hp)

/-- **The enumerator**: every two-way cut of the system, every rule of the list renamed fresh for
it, every decomposition of its left-hand side, every public cut of its right-hand side, and every
choice of an environment rule at the holes. The rule is renamed for the same reason `Narrowing`
renames it — the premises ask its variables to be fresh for the system — which is why the relation
is over `renClosure R`.

The **cut** is enumerated and not fixed: it is the thesis' free arity `k ∈ {0,…,k₀}`, and a
constraint's arity is its content, so taking the single cut `(Γ, [])` — the thesis' `k = k₀` — would
lose every step whose block goes at a lower arity. Among the cuts of a given arity only the **zone
end** is taken (`zoneCuts`), §4.5's reading of the rule; the construction's step, which inserts the
block immediately before the constraint it works at, is moved there. -/
private def cutOk (Γ₁ : XSystem S α ι) {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    (cs : List (HoleRule S α ι)) (rcp : Subst S (Hole S α) α) : Bool :=
  decide (∀ q ∈ d.ls, XRecipeOpen Γ₁ (rcp q.1 q.2)) &&
    decide (∀ q ∈ d.ls, ∀ v ∈ Val.varsFinset (tvOf cs q.1 q.2), v ∈ xCoveredFinset Γ₁)

def stepContext₂ (R₀ : RuleList S α) (Γ : XSystem S α ι) : List (XSystem S α ι) :=
  let V := xVarsFinset Γ
  let introV := xIntroFinset Γ
  let solvedV := xSolvedFinset Γ
  let cuts := zoneCuts Γ
  R₀.flatMap fun p =>
    let ren := freshRenList V (Term.varList p.2.1)
    let σr := Assoc.toSubst ren
    let l' := p.2.1.subst σr
    let r' := p.2.2.subst σr
    (decompList l').flatMap fun d =>
      if isApp d.ctx &&
          decide (∀ q ∈ d.pars, ∀ v ∈ (q.2).varFinset, v ∉ solvedV) &&
          decide (∀ q ∈ d.pars, ∀ v ∈ (q.2).varFinset, v ∉ V) then
        let ctxs := (ctxList r').filter fun (ctx' : Term S (Hole S α) p.1) =>
          decide (∀ q ∈ holeList ctx', q ∈ d.pars)
        if ctxs.isEmpty then []
        else
          (choiceListU Γ d.ls).flatMap fun cs =>
            match unify (ctxMatch cs d.ls) [] with
            | .success σ =>
              if decide (∀ v ∈ Assoc.dom σ, v ∉ introV) &&
                  decide (∀ v ∈ Assoc.dom σ, ∀ w ∈ (Assoc.toSubst σ v.1 v.2).varFinset,
                    w ∉ solvedV) &&
                  decide (∀ v ∈ Assoc.dom σ, v ∉ solvedV) &&
                  decide (ctxMatches (ctxMatch cs d.ls) = false ∨
                    ∀ v ∈ V, Assoc.toSubst σ v.1 v.2 = Term.var v.2) then
                let yt := freshKeyTable
                  (V ∪ (Assoc.dom σ).toFinset ∪
                    d.pars.foldr (fun q acc => (q.2).varFinset ∪ acc) ∅)
                  (d.ys ++ d.zs)
                let ys := lookupKeyAux yt.2 yt.1
                let rcp := rcpOf cs ys
                let σs := Assoc.toSubst σ
                let recs := xRecordsFo (Assoc.dom σ) σs
                cuts.flatMap fun (c : XSystem S α ι × XSystem S α ι) =>
                  if cutOk c.1 d cs rcp then
                    ctxs.map fun ctx' =>
                      xSubstFoAssoc σ (c.1 ++ d.block₂ ys rcp ctx' ++ c.2) ++ recs
                  else []
              else []
            | .fail => []
      else []

/-- **Membership characterization of `stepContext₂`**, equivalent to the unhoisted enumeration. -/
theorem mem_stepContext₂_iff [Subsingleton ι] {R₀ : RuleList S α} {Γ Δ : XSystem S α ι} :
    Δ ∈ stepContext₂ R₀ Γ ↔
      ∃ c ∈ zoneCuts Γ, ∃ p ∈ R₀,
        ∃ d ∈ decompList (p.2.1.subst (ruleRen Γ p.2.1)),
          ∃ ctx' ∈ ctxList (p.2.2.subst (ruleRen Γ p.2.1)),
            ∃ cs ∈ choiceListU Γ d.ls, Δ ∈ context₂At c.1 c.2 d ctx' cs := by
  constructor
  · intro h
    unfold stepContext₂ at h
    rw [List.mem_flatMap] at h
    obtain ⟨p, hp, h⟩ := h
    rw [List.mem_flatMap] at h
    obtain ⟨d, hd, h⟩ := h
    split at h
    · rename_i hdok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdok
      obtain ⟨⟨happ, hqfo⟩, hqfr⟩ := hdok
      dsimp only at h
      split at h
      · exact absurd h List.not_mem_nil
      · rw [List.mem_flatMap] at h
        obtain ⟨cs, hcs, h⟩ := h
        cases hu : unify (ctxMatch cs d.ls) [] with
        | fail => rw [hu] at h; exact absurd h List.not_mem_nil
        | success σ =>
          rw [hu] at h
          dsimp only at h
          split at h
          · rename_i hσok
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hσok
            obtain ⟨⟨⟨hintro, himg⟩, hdomsol⟩, hfix⟩ := hσok
            rw [List.mem_flatMap] at h
            obtain ⟨c, hc, h⟩ := h
            have hΓ : Γ = c.1 ++ c.2 := eq_of_mem_zoneCuts hc
            have hV : xVarsFinset Γ = xVarsFinset (c.1 ++ c.2) := congrArg xVarsFinset hΓ
            have hI : xIntroFinset Γ = xIntroFinset (c.1 ++ c.2) := congrArg xIntroFinset hΓ
            have hS : xSolvedFinset Γ = xSolvedFinset (c.1 ++ c.2) := congrArg xSolvedFinset hΓ
            split at h
            · rename_i hcok
              simp only [cutOk, Bool.and_eq_true, decide_eq_true_eq] at hcok
              obtain ⟨hleg, hcov⟩ := hcok
              rw [List.mem_map] at h
              obtain ⟨ctx', hctx', rfl⟩ := h
              rw [List.mem_filter, decide_eq_true_eq] at hctx'
              have hys : lookupKeyAux
                  (freshKeyTable (xVarsFinset Γ ∪ (Assoc.dom σ).toFinset ∪
                    d.pars.foldr (fun q acc => (q.2).varFinset ∪ acc) ∅) (d.ys ++ d.zs)).2
                  (freshKeyTable (xVarsFinset Γ ∪ (Assoc.dom σ).toFinset ∪
                    d.pars.foldr (fun q acc => (q.2).varFinset ∪ acc) ∅) (d.ys ++ d.zs)).1 =
                  ctxYs (c.1 ++ c.2) σ d := by
                rw [lookupKeyAux_freshKeyTable, ctxYs, ctxForbid]
                exact congrArg (fun W => freshKeyList
                  (W ∪ (Assoc.dom σ).toFinset ∪
                    d.pars.foldr (fun q acc => (q.2).varFinset ∪ acc) ∅) (d.ys ++ d.zs)) hV
              dsimp only [ruleRen]
              refine ⟨c, hc, p, hp, d, hd, ctx', hctx'.1, cs, hcs, ?_⟩
              have hok : Context₂Ok c.1 c.2 d ctx' cs σ := by
                refine ⟨happ, hctx'.2, ?_, hcov, hI ▸ hintro, hS ▸ himg, hS ▸ hqfo,
                  fun q hq v hv hc => hqfr q hq v hv (hV ▸ hc), fun v hv hc => ?_,
                  hfix.imp_right fun hf v hv => hf v (hV ▸ hv)⟩
                · simpa only [hys] using hleg
                · rw [mem_xSolvedFinset, xSolved_middle (solvedVar_block₂ d _ _ ctx'),
                    ← mem_xSolvedFinset, ← hS] at hc
                  exact hdomsol v hv hc
              rw [context₂At_success hu]
              simp only [hok, ↓reduceIte, hys, xSubstFoAssoc_eq, List.mem_singleton]
            · exact absurd h List.not_mem_nil
          · exact absurd h List.not_mem_nil
    · exact absurd h List.not_mem_nil
  · rintro ⟨c, hc, p, hp, d, hd, ctx', hctx', cs, hcs, h⟩
    dsimp only [ruleRen] at d hd hctx' hcs h
    have hΓ : Γ = c.1 ++ c.2 := eq_of_mem_zoneCuts hc
    have hV : xVarsFinset Γ = xVarsFinset (c.1 ++ c.2) := congrArg xVarsFinset hΓ
    have hI : xIntroFinset Γ = xIntroFinset (c.1 ++ c.2) := congrArg xIntroFinset hΓ
    have hS : xSolvedFinset Γ = xSolvedFinset (c.1 ++ c.2) := congrArg xSolvedFinset hΓ
    cases hu : unify (ctxMatch cs d.ls) [] with
    | fail => rw [context₂At_fail hu] at h; exact absurd h List.not_mem_nil
    | success σ =>
      rw [context₂At_success hu] at h
      split at h
      case isFalse => exact absurd h List.not_mem_nil
      case isTrue hok =>
        rw [List.mem_singleton] at h
        obtain ⟨happ, hvars', hleg, hcov, hintro, himg, hqfo, hqfr, hfosol, hfix⟩ := hok
        have hys : lookupKeyAux
            (freshKeyTable (xVarsFinset Γ ∪ (Assoc.dom σ).toFinset ∪
              d.pars.foldr (fun q acc => (q.2).varFinset ∪ acc) ∅) (d.ys ++ d.zs)).2
            (freshKeyTable (xVarsFinset Γ ∪ (Assoc.dom σ).toFinset ∪
              d.pars.foldr (fun q acc => (q.2).varFinset ∪ acc) ∅) (d.ys ++ d.zs)).1 =
            ctxYs (c.1 ++ c.2) σ d := by
          rw [lookupKeyAux_freshKeyTable, ctxYs, ctxForbid]
          exact congrArg (fun W => freshKeyList
            (W ∪ (Assoc.dom σ).toFinset ∪
              d.pars.foldr (fun q acc => (q.2).varFinset ∪ acc) ∅) (d.ys ++ d.zs)) hV
        have hdomsol : ∀ v ∈ Assoc.dom σ, v ∉ xSolvedFinset Γ := fun v hv hc => by
          apply hfosol v hv
          rw [mem_xSolvedFinset, xSolved_middle (solvedVar_block₂ d _ _ ctx'),
            ← mem_xSolvedFinset, ← hS]
          exact hc
        have hdok : (isApp d.ctx &&
            decide (∀ q ∈ d.pars, ∀ v ∈ (q.2).varFinset, v ∉ xSolvedFinset Γ) &&
            decide (∀ q ∈ d.pars, ∀ v ∈ (q.2).varFinset, v ∉ xVarsFinset Γ)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨happ, hS ▸ hqfo⟩, fun q hq v hv hc => hqfr q hq v hv (hV ▸ hc)⟩
        have hctxMem : ctx' ∈ (ctxList (p.2.2.subst
            (Assoc.toSubst (freshRenList (xVarsFinset Γ) (Term.varList p.2.1))))).filter
            (fun (ctx' : Term S (Hole S α) p.1) => decide (∀ q ∈ holeList ctx', q ∈ d.pars)) :=
          List.mem_filter.mpr ⟨hctx', decide_eq_true hvars'⟩
        have hneEmpty : ((ctxList (p.2.2.subst
            (Assoc.toSubst (freshRenList (xVarsFinset Γ) (Term.varList p.2.1))))).filter
            (fun (ctx' : Term S (Hole S α) p.1) =>
              decide (∀ q ∈ holeList ctx', q ∈ d.pars))).isEmpty = false :=
          List.isEmpty_eq_false_iff_exists_mem.mpr ⟨ctx', hctxMem⟩
        have hσok : (decide (∀ v ∈ Assoc.dom σ, v ∉ xIntroFinset Γ) &&
            decide (∀ v ∈ Assoc.dom σ, ∀ w ∈ (Assoc.toSubst σ v.1 v.2).varFinset,
              w ∉ xSolvedFinset Γ) &&
            decide (∀ v ∈ Assoc.dom σ, v ∉ xSolvedFinset Γ) &&
            decide (ctxMatches (ctxMatch cs d.ls) = false ∨
              ∀ v ∈ xVarsFinset Γ, Assoc.toSubst σ v.1 v.2 = Term.var v.2)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨hI ▸ hintro, hS ▸ himg⟩, hdomsol⟩,
            hfix.imp_right fun hf v hv => hf v (hV ▸ hv)⟩
        have hcok : cutOk c.1 d cs (rcpOf cs (ctxYs (c.1 ++ c.2) σ d)) = true := by
          simp only [cutOk, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hleg, hcov⟩
        unfold stepContext₂
        refine List.mem_flatMap.mpr ⟨p, hp, ?_⟩
        refine List.mem_flatMap.mpr ⟨d, hd, ?_⟩
        dsimp only
        simp only [hdok, ↓reduceIte, hneEmpty, Bool.false_eq_true]
        refine List.mem_flatMap.mpr ⟨cs, hcs, ?_⟩
        simp only [hu, hσok, ↓reduceIte]
        refine List.mem_flatMap.mpr ⟨c, hc, ?_⟩
        simp only [hys, hcok, ↓reduceIte]
        refine List.mem_map.mpr ⟨ctx', hctxMem, ?_⟩
        rw [xSubstFoAssoc_eq, h]

/-- **And the enumerator's list contains the step**, at the cut, the rule, the decomposition, the
cut of the right-hand side and the choice the step names — the four lists being complete
(`mem_cuts_of_eq`, `mem_decompList`, `mem_ctxList_of_pub`, `exists_mem_choiceList`). -/
theorem mem_stepContext₂_of_mem_context₂At [Subsingleton ι] {R₀ : RuleList S α}
    {Γ Γ₁ Γ₂ : XSystem S α ι} (hcut : Γ = Γ₁ ++ Γ₂)
    (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p) {p : Rule S α} (hp : p ∈ R₀)
    {d : Decomp (p.2.1.subst (ruleRen Γ p.2.1))}
    (hd : d ∈ decompList (p.2.1.subst (ruleRen Γ p.2.1)))
    {ctx' : Term S (Hole S α) p.1} (hctx : ctx' ∈ ctxList (p.2.2.subst (ruleRen Γ p.2.1)))
    {cs : List (HoleRule S α ι)} (hcs : cs ∈ choiceListU Γ d.ls) {Δ : XSystem S α ι}
    (h : Δ ∈ context₂At Γ₁ Γ₂ d ctx' cs) : Δ ∈ stepContext₂ R₀ Γ :=
  mem_stepContext₂_iff.mpr ⟨(Γ₁, Γ₂), by rw [hcut]; exact mem_zoneCuts_of_eq hzone,
    p, hp, d, hd, ctx', hctx, cs, hcs, h⟩

/-- **The same, with the rule's renamed left-hand side named** — which is how a covering reaches
it, the decomposition it carries being one of a term the copy matching only *equates* to the
enumerator's. -/
theorem mem_stepContext₂_of_mem_context₂At' [Subsingleton ι] {R₀ : RuleList S α}
    {Γ Γ₁ Γ₂ : XSystem S α ι} (hcut : Γ = Γ₁ ++ Γ₂)
    (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p) {p : Rule S α} (hp : p ∈ R₀)
    {L : Term S α p.1} (hL : L = p.2.1.subst (ruleRen Γ p.2.1)) {d : Decomp L}
    (hd : d ∈ decompList L)
    {ctx' : Term S (Hole S α) p.1} (hctx : ctx' ∈ ctxList (p.2.2.subst (ruleRen Γ p.2.1)))
    {cs : List (HoleRule S α ι)} (hcs : cs ∈ choiceListU Γ d.ls) {Δ : XSystem S α ι}
    (h : Δ ∈ context₂At Γ₁ Γ₂ d ctx' cs) : Δ ∈ stepContext₂ R₀ Γ := by
  subst hL
  exact mem_stepContext₂_of_mem_context₂At hcut hzone hp hd hctx hcs h

/-- **Soundness of the enumerator.** -/
theorem stepContext₂_sound [Subsingleton ι] {R₀ : RuleList S α}
    {Γ Δ : XSystem S α ι} (h : Δ ∈ stepContext₂ R₀ Γ) :
    XMainStep (renClosureInj {q | q ∈ R₀}) Γ Δ := by
  obtain ⟨c, hc, p, hp, d, -, ctx', hctx, cs, hcs, h⟩ := mem_stepContext₂_iff.mp h
  have hΓ : Γ = c.1 ++ c.2 := eq_of_mem_zoneCuts hc
  rw [hΓ]
  exact context₂At_sound
    (mem_renClosureInj_subst (subset_renClosureInj hp) (isRen_ruleRen Γ p.2.1)
      (injOnVars_ruleRen Γ p.2.1))
    (pubTerm_of_mem_ctxList hctx) (inst_of_mem_ctxList hctx)
    (by rw [← hΓ]; exact mem_choiceList_of_mem_choiceListU hcs) h

end Context₂


/-! ## `Context-1`

The branch that **adds** an environment rule: the rule's right-hand side sits strictly inside one of
the `lᵢ`, so the reduct is something new, and the block records it as a
rule of the frame together with the equation between the two recipes for `l`.

Three things are read here that `Context-2` does not need, and all three are **determined**:

* `rcp'` is `rcp` at the `lᵢ` and the `yᵢ`, and the sort's own constant `c_τ` at the `z_j` — which
  is what makes the rule branch finitely;
* `zc` closes the rule off at the `z_j`, sending each of their variables to that same constant;
* the reduct's position is a **test**, and its second case asks `r` to be normal for the rules —
  which for the renamed rules is the same condition (`normal_renClosure_iff`).
-/

section Closing

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)]

/-- **The recipe the `z`-holes get**: the sort's own constant. Elsewhere it is `rcp`. -/
def rcpOf' (cs : List (HoleRule S α ι)) (Ys : (q : Sigma (Hole S α)) → α q.1)
    (zs : List (Sigma (Hole S α))) : Subst S (Hole S α) α := fun τ m =>
  if (⟨τ, m⟩ : Sigma (Hole S α)) ∈ zs then cstTerm S α τ else rcpOf cs Ys τ m

/-- **And the substitution that closes the rule off at their variables.** -/
def zcOf (zs : List (Sigma (Hole S α))) : Subst S α α := fun τ y =>
  if (⟨τ, Term.var y⟩ : Sigma (Hole S α)) ∈ zs then cstTerm S α τ else Term.var y

theorem rcpOf'_of_mem {cs : List (HoleRule S α ι)} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {zs : List (Sigma (Hole S α))} {q : Sigma (Hole S α)} (h : q ∈ zs) :
    rcpOf' cs Ys zs q.1 q.2 = cstTerm S α q.1 := by
  obtain ⟨τ, m⟩ := q
  simp [rcpOf', h]

theorem rcpOf'_of_not_mem {cs : List (HoleRule S α ι)} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {zs : List (Sigma (Hole S α))} {q : Sigma (Hole S α)} (h : q ∉ zs) :
    rcpOf' cs Ys zs q.1 q.2 = rcpOf cs Ys q.1 q.2 := by
  obtain ⟨τ, m⟩ := q
  simp [rcpOf', h]

end Closing

section ClosingDecomp

variable [Kinds S] [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)]

/-- **`hzc`**: the closing substitution takes a `z`-hole to the constant its recipe is. -/
theorem zcOf_hole {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l) {q : Sigma (Hole S α)}
    (hq : q ∈ d.zs) : (q.2).subst (zcOf d.zs) = cstTerm S α q.1 := by
  obtain ⟨y, hy⟩ := (d.zsVar q hq).1
  have hmem : (⟨q.1, Term.var y⟩ : Sigma (Hole S α)) ∈ d.zs := by rw [← hy]; exact hq
  simp [hy, zcOf, hmem]

/-- **`hzfix`**: and it fixes the `lᵢ` and their variables, a `z`-hole standing for a variable none
of them mentions. -/
theorem zcOf_fix {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l) {q : Sigma (Hole S α)}
    (hq : q ∈ d.ls ++ d.ys) : (q.2).subst (zcOf d.zs) = q.2 := by
  refine Term.subst_eq_self_of_eq_var fun x hx => ?_
  have hnot : (⟨x.1, Term.var x.2⟩ : Sigma (Hole S α)) ∉ d.zs := by
    intro hc
    rcases List.mem_append.mp hq with hq' | hq'
    · exact (d.zsVar _ hc).2 q hq' ⟨x.2, rfl, hx⟩
    · obtain ⟨p, -, hpv⟩ := d.ysVar q hq'
      obtain ⟨z, hz, -⟩ := hpv
      rw [hz, Term.varFinset_var, Finset.mem_singleton] at hx
      subst hx
      exact not_mem_zs d hq (by rw [← hz] at hc; exact hc)
  simp [zcOf, hnot]

end ClosingDecomp

section Context₁

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι]

/-- **The tests `Context-1` asks**: `Context-2`'s, with the cut of the right-hand side replaced by
the reduct's **position** — strictly inside one of the `lᵢ` — and the constants at the
`z`-holes asked to be public. -/
def Context₁Ok (Γ₁ Γ₂ : XSystem S α ι) {τ₀ : S.Srt} {l : Term S α τ₀}
    (d : Decomp l) (r : Term S α τ₀) (cs : List (HoleRule S α ι)) (σ : Assoc S α) : Prop :=
  isApp d.ctx = true ∧
  ((∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ Term.subtermsFinset q.2 ∧
      (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩)) ∧
  (∀ q ∈ d.zs, Kinds.Pub (S.cst q.1)) ∧
  (∀ q ∈ d.ls, XRecipeOpen Γ₁ (rcpOf cs (ctxYs (Γ₁ ++ Γ₂) σ d) q.1 q.2)) ∧
  (∀ q ∈ d.ls, ∀ p ∈ Val.varsFinset (tvOf cs q.1 q.2), p ∈ xCoveredFinset Γ₁) ∧
  (∀ p ∈ Assoc.dom σ, p ∉ xIntroFinset (Γ₁ ++ Γ₂)) ∧
  (∀ p ∈ Assoc.dom σ, ∀ q ∈ (Assoc.toSubst σ p.1 p.2).varFinset,
    q ∉ xSolvedFinset (Γ₁ ++ Γ₂)) ∧
  (∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xSolvedFinset (Γ₁ ++ Γ₂)) ∧
  (∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVarsFinset (Γ₁ ++ Γ₂)) ∧
  (∀ p ∈ Assoc.dom σ, p ∉ xSolvedFinset (Γ₁ ++ d.block₁ (ctxYs (Γ₁ ++ Γ₂) σ d)
    (rcpOf cs (ctxYs (Γ₁ ++ Γ₂) σ d))
    (rcpOf' cs (ctxYs (Γ₁ ++ Γ₂) σ d) d.zs) r ++ Γ₂)) ∧
  (ctxMatches (ctxMatch cs d.ls) = false ∨
    ∀ p ∈ xVarsFinset (Γ₁ ++ Γ₂), Assoc.toSubst σ p.1 p.2 = Term.var p.2)

instance decidableContext₁Ok {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt}
    {l : Term S α τ₀} {d : Decomp l} {r : Term S α τ₀} {cs : List (HoleRule S α ι)}
    {σ : Assoc S α} : Decidable (Context₁Ok Γ₁ Γ₂ d r cs σ) :=
  decidable_of_iff (isApp d.ctx = true ∧
    ((∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ Term.subtermsFinset q.2 ∧
        (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩)) ∧
    (∀ q ∈ d.zs, Kinds.Pub (S.cst q.1)) ∧
    (∀ q ∈ d.ls, XRecipeOpen Γ₁ (rcpOf cs (ctxYs (Γ₁ ++ Γ₂) σ d) q.1 q.2)) ∧
    (∀ q ∈ d.ls, ∀ p ∈ Val.varsFinset (tvOf cs q.1 q.2), p ∈ xCoveredFinset Γ₁) ∧
    (∀ p ∈ Assoc.dom σ, p ∉ xIntroFinset (Γ₁ ++ Γ₂)) ∧
    (∀ p ∈ Assoc.dom σ, ∀ q ∈ (Assoc.toSubst σ p.1 p.2).varFinset,
      q ∉ xSolvedFinset (Γ₁ ++ Γ₂)) ∧
    (∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xSolvedFinset (Γ₁ ++ Γ₂)) ∧
    (∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVarsFinset (Γ₁ ++ Γ₂)) ∧
    (∀ p ∈ Assoc.dom σ, p ∉ xSolvedFinset (Γ₁ ++ d.block₁ (ctxYs (Γ₁ ++ Γ₂) σ d)
      (rcpOf cs (ctxYs (Γ₁ ++ Γ₂) σ d))
      (rcpOf' cs (ctxYs (Γ₁ ++ Γ₂) σ d) d.zs) r ++ Γ₂)) ∧
    (ctxMatches (ctxMatch cs d.ls) = false ∨
      ∀ p ∈ xVarsFinset (Γ₁ ++ Γ₂), Assoc.toSubst σ p.1 p.2 = Term.var p.2)) Iff.rfl

/-- **`Context-1` at a rule, a decomposition and a choice.** -/
def context₁At (Γ₁ Γ₂ : XSystem S α ι) {τ₀ : S.Srt}
    {l : Term S α τ₀} (d : Decomp l) (r : Term S α τ₀) (cs : List (HoleRule S α ι)) :
    List (XSystem S α ι) :=
  match unify (ctxMatch cs d.ls) [] with
  | .success σ =>
    if Context₁Ok Γ₁ Γ₂ d r cs σ then
      [xSubstFo (Assoc.toSubst σ)
          (Γ₁ ++ d.block₁ (ctxYs (Γ₁ ++ Γ₂) σ d) (rcpOf cs (ctxYs (Γ₁ ++ Γ₂) σ d))
            (rcpOf' cs (ctxYs (Γ₁ ++ Γ₂) σ d) d.zs) r ++ Γ₂) ++
        xRecordsFo (Assoc.dom σ) (Assoc.toSubst σ)]
    else []
  | _ => []

theorem context₁At_success {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt}
    {l : Term S α τ₀} {d : Decomp l} {r : Term S α τ₀} {cs : List (HoleRule S α ι)}
    {σ : Assoc S α} (h : unify (ctxMatch cs d.ls) [] = .success σ) :
    context₁At Γ₁ Γ₂ d r cs =
      (if Context₁Ok Γ₁ Γ₂ d r cs σ then
        [xSubstFo (Assoc.toSubst σ)
            (Γ₁ ++ d.block₁ (ctxYs (Γ₁ ++ Γ₂) σ d) (rcpOf cs (ctxYs (Γ₁ ++ Γ₂) σ d))
              (rcpOf' cs (ctxYs (Γ₁ ++ Γ₂) σ d) d.zs) r ++ Γ₂) ++
          xRecordsFo (Assoc.dom σ) (Assoc.toSubst σ)]
      else []) := by
  rw [context₁At, h]

theorem context₁At_fail {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt}
    {l : Term S α τ₀} {d : Decomp l} {r : Term S α τ₀} {cs : List (HoleRule S α ι)}
    (h : unify (ctxMatch cs d.ls) [] = .fail) :
    context₁At Γ₁ Γ₂ d r cs = [] := by
  rw [context₁At, h]

end Context₁

section Context₁Prem

variable [Kinds S] [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Fresh S α]
  [Inhabited ι] [Fintype ι]

/-- **The premises `Context-1`'s step is made of**, read off the enumerator's guard: the
unifier's answer and `Context₁Ok` are the bundle. -/
theorem context₁Prem_of_ok [Subsingleton ι] {R₀ : RuleList S α}
    {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀} {d : Decomp l}
    {cs : List (HoleRule S α ι)} {σ : Assoc S α}
    (hR : (⟨τ₀, l, r⟩ : Rule S α) ∈ renClosureInj R₀.toRules)
    (hcs : cs ∈ choiceList (Γ₁ ++ Γ₂) d.ls)
    (hu : unify (ctxMatch cs d.ls) [] = .success σ)
    (htests : Context₁Ok Γ₁ Γ₂ d r cs σ) :
    XContext₁Prem (renClosureInj R₀.toRules) Γ₁ Γ₂ (r := r) d
      (rcpOf cs (ctxYs (Γ₁ ++ Γ₂) σ d)) (rcpOf' cs (ctxYs (Γ₁ ++ Γ₂) σ d) d.zs) (zcOf d.zs)
      (tvOf cs) (ctxYs (Γ₁ ++ Γ₂) σ d) (Assoc.toSubst σ) (Assoc.dom σ) := by
  obtain ⟨happ, hr, hzpub, hleg, hcov, hintro, himgsol, hqfo, hqfresh, hfosol, hfix⟩ := htests
  obtain ⟨hmgu, -, himgIn, -, -⟩ := unify_spec hu
  refine ⟨hR, proper_of_isApp happ, ?_,
    fun q hq => know_rcpOf hcs _ hq,
    fun q hq => rcpOf_var hcs _ (not_mem_ls d hq),
    fun q hq => rcpOf'_of_not_mem (not_mem_zs d hq),
    fun q hq => ⟨by
        rw [rcpOf'_of_mem hq]
        exact pubTerm_cstTerm (hzpub q hq), rcpOf'_of_mem hq⟩,
    fun q hq => by rw [zcOf_hole d hq, rcpOf'_of_mem hq],
    fun q hq => zcOf_fix d hq,
    ?_, ?_, fun p hp => Assoc.toSubst_eq_var_of_not_mem_dom hp, ?_, ?_, ?_, ?_, ?_,
    unify_dom_nodup hu, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- hr
    obtain ⟨q, hq, hsub, hne⟩ := hr
    exact ⟨q, hq, Term.mem_subtermsFinset.mp hsub, hne⟩
  · -- hunif
    intro q hq
    refine (isubst_diag_eq_iff (default : ι)).mpr ?_
    exact (hmgu.unifies (⟨q.1, q.2, tvOf cs q.1 q.2 (default : ι)⟩ : Rule S α)
      (List.mem_map.mpr ⟨q, hq, rfl⟩)).symm
  · -- hμ
    intro p hp
    refine Assoc.toSubst_eq_var_of_not_mem_dom fun hc => ?_
    exact hfosol p hc (mem_xSolvedFinset.mpr hp)
  · -- hxs
    exact fun p hp => mem_eqnVars_ctxMatch (unify_dom_subset hu hp)
  · -- hleg
    exact hleg
  · -- hcovls
    exact fun q hq p hp => mem_xCoveredFinset.mp (hcov q hq p (Val.mem_varsFinset hp))
  · -- hYnew
    intro q hq hc
    refine absurd ?_ (ctxYs_notMem (Γ₁ ++ Γ₂) σ d q)
    rcases hc with hc | hc
    · rcases hc with hc | hc
      · exact mem_ctxForbid_of_mem_xVars hc
      · exact mem_ctxForbid_of_mem_dom hc
    · obtain ⟨q', hq', hc⟩ := Set.mem_iUnion₂.mp hc
      exact mem_ctxForbid_of_mem_vars hq' (by simpa using hc)
  · -- hYinj
    exact fun q hq q' hq' heq => ctxYs_inj (Γ₁ ++ Γ₂) σ d hq hq' heq
  · -- hxsfresh
    exact fun p hp hc => hintro p hp (mem_xIntroFinset.mpr hc)
  · -- hμimg
    exact fun p hp q hq => ⟨unify_img_not_mem_dom hu hp hq,
      fun hc => himgsol p hp q hq (mem_xSolvedFinset.mpr hc)⟩
  · -- hqfo
    exact fun q hq p hp hc => hqfo q hq p hp (mem_xSolvedFinset.mpr hc)
  · -- hqfresh
    exact fun q hq p hp hc => hqfresh q hq p hp (mem_xVarsFinset.mpr hc)
  · -- hμvars
    exact fun p hp q hq => mem_eqnVars_ctxMatch (himgIn p (unify_dom_subset hu hp) q hq)
  · -- hmgu
    intro i
    have hlist : (d.ls.map fun q => (⟨q.1, tvOf cs q.1 q.2 i, q.2⟩ : Rule S α))
        = (ctxMatch cs d.ls).map fun e => (⟨e.1, e.2.2, e.2.1⟩ : Rule S α) := by
      rw [ctxMatch, List.map_map]
      refine List.map_congr_left fun q _ => ?_
      simp only [Function.comp_apply]
      rw [val_apply_eq (tvOf cs q.1 q.2) i (default : ι)]
    rw [hlist]
    exact hmgu.swap
  · -- hμfix
    rintro i ⟨ν, hν⟩ p hp
    rcases hfix with hnone | hfixall
    · exfalso
      obtain ⟨σ', hσ'⟩ := matchEqns_isSome (Eqns.measure (ctxMatch cs d.ls) + 1)
        (ctxMatch cs d.ls) [] ν (Nat.lt_succ_self _) (Assoc.agrees_nil ν) (by
          intro e he
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
          rw [val_apply_eq (tvOf cs q.1 q.2) (default : ι) i]
          exact hν q hq)
      rw [ctxMatches, hσ'] at hnone
      exact absurd hnone (by simp)
    · exact hfixall p (mem_xVarsFinset.mpr hp)

end Context₁Prem

section Context₁

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι]

/-- **The premises `Context-1`'s step is made of**, at the enumerator's data. -/
theorem context₁At_prem [Subsingleton ι] {R₀ : RuleList S α}
    {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀} {d : Decomp l}
    {cs : List (HoleRule S α ι)} {Δ : XSystem S α ι}
    (hR : (⟨τ₀, l, r⟩ : Rule S α) ∈ renClosureInj R₀.toRules)
    (hcs : cs ∈ choiceList (Γ₁ ++ Γ₂) d.ls)
    (h : Δ ∈ context₁At Γ₁ Γ₂ d r cs) :
    ∃ σ : Assoc S α,
      Δ = xSubstFo (Assoc.toSubst σ)
          (Γ₁ ++ d.block₁ (ctxYs (Γ₁ ++ Γ₂) σ d) (rcpOf cs (ctxYs (Γ₁ ++ Γ₂) σ d))
            (rcpOf' cs (ctxYs (Γ₁ ++ Γ₂) σ d) d.zs) r ++ Γ₂) ++
        xRecordsFo (Assoc.dom σ) (Assoc.toSubst σ) ∧
      XContext₁Prem (renClosureInj R₀.toRules) Γ₁ Γ₂ (r := r) d
        (rcpOf cs (ctxYs (Γ₁ ++ Γ₂) σ d)) (rcpOf' cs (ctxYs (Γ₁ ++ Γ₂) σ d) d.zs) (zcOf d.zs)
        (tvOf cs) (ctxYs (Γ₁ ++ Γ₂) σ d) (Assoc.toSubst σ) (Assoc.dom σ) := by
  cases hu : unify (ctxMatch cs d.ls) [] with
  | fail => rw [context₁At_fail hu] at h; exact absurd h (by simp)
  | success σ =>
    rw [context₁At_success hu] at h
    split at h
    case isFalse => exact absurd h (by simp)
    case isTrue htests =>
      rw [List.mem_singleton] at h
      subst h
      exact ⟨σ, rfl, context₁Prem_of_ok hR hcs hu htests⟩

/-- **Soundness.** -/
theorem context₁At_sound [Subsingleton ι] {R₀ : RuleList S α}
    {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀} {d : Decomp l}
    {cs : List (HoleRule S α ι)} {Δ : XSystem S α ι}
    (hR : (⟨τ₀, l, r⟩ : Rule S α) ∈ renClosureInj R₀.toRules)
    (hcs : cs ∈ choiceList (Γ₁ ++ Γ₂) d.ls)
    (h : Δ ∈ context₁At Γ₁ Γ₂ d r cs) :
    XMainStep (renClosureInj R₀.toRules) (Γ₁ ++ Γ₂) Δ := by
  obtain ⟨σ, rfl, hprem⟩ := context₁At_prem hR hcs h
  exact hprem.toStep.toMainStep

/-- **Completeness of the step at the datum the enumerator makes**, for `Context-1`: the same
reading as `Context-2`'s, with the cut of the right-hand side replaced by the reduct's **position**
and the constants at the `z`-holes asked to be public — both of which the rule's own premises give,
the second through `PubTerm` read at the constant's head. -/
theorem context₁At_complete [Subsingleton ι]
    {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l) {r : Term S α τ₀}
    {cs : List (HoleRule S α ι)} {σa : Assoc S α} {μ : Subst S α α}
    {rcp' : Subst S (Hole S α) α}
    (hu : unify (ctxMatch cs d.ls) [] = .success σa)
    (hmgu : ∀ i : ι, Mgu μ (d.ls.map fun q => (⟨q.1, tvOf cs q.1 q.2 i, q.2⟩ : Rule S α)))
    (hsupp : ∀ p : Sigma α, p ∉ Assoc.dom σa → μ p.1 p.2 = Term.var p.2)
    (himgdom : ∀ p ∈ Assoc.dom σa, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ Assoc.dom σa)
    (hproper : d.Proper)
    (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩))
    (hzpub : ∀ q ∈ d.zs, PubTerm (rcp' q.1 q.2) ∧ rcp' q.1 q.2 = cstTerm S α q.1)
    (hleg : ∀ q ∈ d.ls, XRecipeOpen Γ₁ (rcpOf cs (ctxYs (Γ₁ ++ Γ₂) σa d) q.1 q.2))
    (hcovls : ∀ q ∈ d.ls, Val.vars (tvOf cs q.1 q.2) ⊆ xCovered Γ₁)
    (hxsfresh : ∀ p ∈ Assoc.dom σa, p ∉ xIntro (Γ₁ ++ Γ₂))
    (himgsol : ∀ p ∈ Assoc.dom σa, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xSolved (Γ₁ ++ Γ₂))
    (hqfo : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xSolved (Γ₁ ++ Γ₂))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hμ : FoOk μ (Γ₁ ++ Γ₂))
    (hμfix : ctxMatches (ctxMatch cs d.ls) = true →
      ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2) :
    xSubstFo μ (Γ₁ ++ d.block₁ (ctxYs (Γ₁ ++ Γ₂) σa d) (rcpOf cs (ctxYs (Γ₁ ++ Γ₂) σa d))
          (rcpOf' cs (ctxYs (Γ₁ ++ Γ₂) σa d) d.zs) r ++ Γ₂)
        ++ xRecordsFo (Assoc.dom σa) μ
      ∈ context₁At Γ₁ Γ₂ d r cs := by
  have hlist : (ctxMatch cs d.ls).map (fun e => (⟨e.1, e.2.2, e.2.1⟩ : Rule S α))
      = d.ls.map fun q => (⟨q.1, tvOf cs q.1 q.2 (default : ι), q.2⟩ : Rule S α) := by
    rw [ctxMatch, List.map_map]
    rfl
  obtain rfl : μ = Assoc.toSubst σa := funext fun υ => funext fun x =>
    (hmgu (default : ι)).eq_of_suppIn (hlist ▸ (unify_spec hu).1.swap) hsupp
      (fun p hp => Assoc.toSubst_eq_var_of_not_mem_dom hp) himgdom ⟨υ, x⟩
  rw [context₁At_success hu]
  split
  · exact List.mem_singleton.mpr rfl
  · next hc =>
    refine absurd ⟨?_, ?_, fun q hq => ?_, hleg,
      fun q hq p hp => mem_xCoveredFinset.mpr (hcovls q hq (Val.mem_vars_of_mem_varsFinset hp)),
      fun p hp hm => hxsfresh p hp (mem_xIntroFinset.mp hm),
      fun p hp q hq hm => himgsol p hp q hq (mem_xSolvedFinset.mp hm),
      fun q hq p hp hm => hqfo q hq p hp (mem_xSolvedFinset.mp hm),
      fun q hq p hp hm => hqfresh q hq p hp (mem_xVarsFinset.mp hm),
      fun p hp hm => unify_moves_dom hu hp (hμ p (by
        rw [← xSolved_middle (solvedVar_block₁ d _ _ _ r)]
        exact mem_xSolvedFinset.mp hm)), ?_⟩ hc
    · cases hctx : d.ctx with
      | var m => exact absurd hctx (hproper m)
      | app f hf args => rfl
    · obtain ⟨q, hq, hsub, hne⟩ := hr
      exact ⟨q, hq, Term.mem_subtermsFinset.mpr hsub, hne⟩
    · have h := (hzpub q hq).1
      rw [(hzpub q hq).2, cstTerm, constTerm] at h
      exact h _ (Occurs.head _ _)
    · cases hm : ctxMatches (ctxMatch cs d.ls) with
      | false => exact Or.inl rfl
      | true => exact Or.inr fun p hp => hμfix hm p (mem_xVarsFinset.mp hp)

/-- **The enumerator**, the same four choices as `Context-2`'s with the cut of the right-hand side
replaced by the right-hand side itself. -/
def stepContext₁ (R₀ : RuleList S α) (Γ : XSystem S α ι) : List (XSystem S α ι) :=
  (zoneCuts Γ).flatMap fun c =>
    R₀.flatMap fun p =>
      (decompList (p.2.1.subst (ruleRen Γ p.2.1))).flatMap fun d =>
        (choiceList Γ d.ls).flatMap fun cs =>
          context₁At c.1 c.2 d (p.2.2.subst (ruleRen Γ p.2.1)) cs

/-- **And the enumerator's list contains the step**, at the cut, the rule, the decomposition and
the choice the step names — the reduct being the rule's own right-hand side here, so there is no cut
of *it* to choose. -/
theorem mem_stepContext₁_of_mem_context₁At {R₀ : RuleList S α}
    {Γ Γ₁ Γ₂ : XSystem S α ι} (hcut : Γ = Γ₁ ++ Γ₂)
    (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p) {p : Rule S α} (hp : p ∈ R₀)
    {d : Decomp (p.2.1.subst (ruleRen Γ p.2.1))}
    (hd : d ∈ decompList (p.2.1.subst (ruleRen Γ p.2.1)))
    {cs : List (HoleRule S α ι)} (hcs : cs ∈ choiceList Γ d.ls) {Δ : XSystem S α ι}
    (h : Δ ∈ context₁At Γ₁ Γ₂ d (p.2.2.subst (ruleRen Γ p.2.1)) cs) :
    Δ ∈ stepContext₁ R₀ Γ :=
  List.mem_flatMap.mpr ⟨(Γ₁, Γ₂), by rw [hcut]; exact mem_zoneCuts_of_eq hzone,
    List.mem_flatMap.mpr ⟨p, hp, List.mem_flatMap.mpr ⟨d, hd,
      List.mem_flatMap.mpr ⟨cs, hcs, h⟩⟩⟩⟩

/-- **The same, with the rule's renamed left-hand side named.** -/
theorem mem_stepContext₁_of_mem_context₁At' {R₀ : RuleList S α}
    {Γ Γ₁ Γ₂ : XSystem S α ι} (hcut : Γ = Γ₁ ++ Γ₂)
    (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p) {p : Rule S α} (hp : p ∈ R₀)
    {L : Term S α p.1} (hL : L = p.2.1.subst (ruleRen Γ p.2.1)) {d : Decomp L}
    (hd : d ∈ decompList L)
    {cs : List (HoleRule S α ι)} (hcs : cs ∈ choiceList Γ d.ls) {Δ : XSystem S α ι}
    (h : Δ ∈ context₁At Γ₁ Γ₂ d (p.2.2.subst (ruleRen Γ p.2.1)) cs) :
    Δ ∈ stepContext₁ R₀ Γ := by
  subst hL
  exact mem_stepContext₁_of_mem_context₁At hcut hzone hp hd hcs h

/-- **Soundness of the enumerator.** -/
theorem stepContext₁_sound [Subsingleton ι] {R₀ : RuleList S α}
    {Γ Δ : XSystem S α ι} (h : Δ ∈ stepContext₁ R₀ Γ) :
    XMainStep (renClosureInj R₀.toRules) Γ Δ := by
  rw [stepContext₁, List.mem_flatMap] at h
  obtain ⟨c, hc, h⟩ := h
  have hΓ : Γ = c.1 ++ c.2 := eq_of_mem_zoneCuts hc
  rw [List.mem_flatMap] at h
  obtain ⟨p, hp, h⟩ := h
  rw [List.mem_flatMap] at h
  obtain ⟨d, -, h⟩ := h
  rw [List.mem_flatMap] at h
  obtain ⟨cs, hcs, h⟩ := h
  rw [hΓ]
  exact context₁At_sound
    (mem_renClosureInj_subst (subset_renClosureInj hp) (isRen_ruleRen Γ p.2.1)
      (injOnVars_ruleRen Γ p.2.1))
    (by rw [← hΓ]; exact hcs) h

/-! ### The step with the data a total search reads

The search's `Context-1` phase tests the stopping condition at a **cut** of the pre-resolved system
it reaches — before the item standing where the block's rule was inserted — and reads the rule the
step added to check that the phase takes it away again (`PLAN-TOOL.md`, layer 6f). Both are the
enumerator's own data, so a second enumerator carries them along with the step: the cut's first
half, whose non-slack length is the position, and the rule as the target holds it. -/

/-- **`Context-1`'s step at a cut, with the search's data**: the cut's first half and the rule the
block adds, as the target carries it. -/
def context₁AtData (Γ₁ Γ₂ : XSystem S α ι) {τ₀ : S.Srt}
    {l : Term S α τ₀} (d : Decomp l) (r : Term S α τ₀) (cs : List (HoleRule S α ι)) :
    List (XSystem S α ι × XItem S α ι × XSystem S α ι) :=
  match unify (ctxMatch cs d.ls) [] with
  | .success σ =>
    if Context₁Ok Γ₁ Γ₂ d r cs σ then
      [(Γ₁,
        XItem.know (d.ctx.subst (rcpOf' cs (ctxYs (Γ₁ ++ Γ₂) σ d) d.zs))
          (Val.isubst (diag (Assoc.toSubst σ)) (fun _ => r)),
        xSubstFo (Assoc.toSubst σ)
          (Γ₁ ++ d.block₁ (ctxYs (Γ₁ ++ Γ₂) σ d) (rcpOf cs (ctxYs (Γ₁ ++ Γ₂) σ d))
            (rcpOf' cs (ctxYs (Γ₁ ++ Γ₂) σ d) d.zs) r ++ Γ₂) ++
        xRecordsFo (Assoc.dom σ) (Assoc.toSubst σ))]
    else []
  | _ => []

theorem context₁AtData_success {Γ₁ Γ₂ : XSystem S α ι}
    {τ₀ : S.Srt} {l : Term S α τ₀} {d : Decomp l} {r : Term S α τ₀} {cs : List (HoleRule S α ι)}
    {σ : Assoc S α} (h : unify (ctxMatch cs d.ls) [] = .success σ) :
    context₁AtData Γ₁ Γ₂ d r cs =
      (if Context₁Ok Γ₁ Γ₂ d r cs σ then
        [(Γ₁,
          XItem.know (d.ctx.subst (rcpOf' cs (ctxYs (Γ₁ ++ Γ₂) σ d) d.zs))
            (Val.isubst (diag (Assoc.toSubst σ)) (fun _ => r)),
          xSubstFo (Assoc.toSubst σ)
            (Γ₁ ++ d.block₁ (ctxYs (Γ₁ ++ Γ₂) σ d) (rcpOf cs (ctxYs (Γ₁ ++ Γ₂) σ d))
              (rcpOf' cs (ctxYs (Γ₁ ++ Γ₂) σ d) d.zs) r ++ Γ₂) ++
          xRecordsFo (Assoc.dom σ) (Assoc.toSubst σ))]
      else []) := by
  rw [context₁AtData, h]

theorem context₁AtData_fail {Γ₁ Γ₂ : XSystem S α ι}
    {τ₀ : S.Srt} {l : Term S α τ₀} {d : Decomp l} {r : Term S α τ₀} {cs : List (HoleRule S α ι)}
    (h : unify (ctxMatch cs d.ls) [] = .fail) :
    context₁AtData Γ₁ Γ₂ d r cs = [] := by
  rw [context₁AtData, h]

/-- **The step is the enumerator's**, whatever data comes with it. -/
theorem mem_context₁At_of_data {Γ₁ Γ₂ : XSystem S α ι}
    {τ₀ : S.Srt} {l : Term S α τ₀} {d : Decomp l} {r : Term S α τ₀} {cs : List (HoleRule S α ι)}
    {c₁ : XSystem S α ι} {it : XItem S α ι} {Δ : XSystem S α ι}
    (h : (c₁, it, Δ) ∈ context₁AtData Γ₁ Γ₂ d r cs) :
    Δ ∈ context₁At Γ₁ Γ₂ d r cs := by
  cases hu : unify (ctxMatch cs d.ls) [] with
  | fail => rw [context₁AtData_fail hu] at h; exact absurd h (by simp)
  | success σ =>
    rw [context₁AtData_success hu] at h
    rw [context₁At_success hu]
    split at h
    case isFalse => exact absurd h (by simp)
    case isTrue htests =>
      rw [List.mem_singleton, Prod.mk.injEq, Prod.mk.injEq] at h
      split
      case isFalse hc => exact absurd htests hc
      case isTrue => exact List.mem_singleton.mpr h.2.2

/-- **And the data read off the step**: the cut's first half, the rule, the target and the
bundle. -/
theorem context₁AtData_prem [Subsingleton ι] {R₀ : RuleList S α}
    {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀} {d : Decomp l}
    {cs : List (HoleRule S α ι)} {c₁ : XSystem S α ι} {it : XItem S α ι} {Δ : XSystem S α ι}
    (hR : (⟨τ₀, l, r⟩ : Rule S α) ∈ renClosureInj R₀.toRules)
    (hcs : cs ∈ choiceList (Γ₁ ++ Γ₂) d.ls)
    (h : (c₁, it, Δ) ∈ context₁AtData Γ₁ Γ₂ d r cs) :
    ∃ σ : Assoc S α, c₁ = Γ₁ ∧
      it = XItem.know (d.ctx.subst (rcpOf' cs (ctxYs (Γ₁ ++ Γ₂) σ d) d.zs))
        (Val.isubst (diag (Assoc.toSubst σ)) (fun _ => r)) ∧
      Δ = xSubstFo (Assoc.toSubst σ)
          (Γ₁ ++ d.block₁ (ctxYs (Γ₁ ++ Γ₂) σ d) (rcpOf cs (ctxYs (Γ₁ ++ Γ₂) σ d))
            (rcpOf' cs (ctxYs (Γ₁ ++ Γ₂) σ d) d.zs) r ++ Γ₂) ++
        xRecordsFo (Assoc.dom σ) (Assoc.toSubst σ) ∧
      XContext₁Prem (renClosureInj R₀.toRules) Γ₁ Γ₂ (r := r) d
        (rcpOf cs (ctxYs (Γ₁ ++ Γ₂) σ d)) (rcpOf' cs (ctxYs (Γ₁ ++ Γ₂) σ d) d.zs) (zcOf d.zs)
        (tvOf cs) (ctxYs (Γ₁ ++ Γ₂) σ d) (Assoc.toSubst σ) (Assoc.dom σ) := by
  cases hu : unify (ctxMatch cs d.ls) [] with
  | fail => rw [context₁AtData_fail hu] at h; exact absurd h (by simp)
  | success σ =>
    rw [context₁AtData_success hu] at h
    split at h
    case isFalse => exact absurd h (by simp)
    case isTrue htests =>
      rw [List.mem_singleton, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨σ, rfl, rfl, rfl, context₁Prem_of_ok hR hcs hu htests⟩

/-- **And the data twin lists the step at the cut it was made at.** -/
theorem exists_mem_context₁AtData_of_mem {Γ₁ Γ₂ : XSystem S α ι}
    {τ₀ : S.Srt} {l : Term S α τ₀} {d : Decomp l} {r : Term S α τ₀} {cs : List (HoleRule S α ι)}
    {Δ : XSystem S α ι} (h : Δ ∈ context₁At Γ₁ Γ₂ d r cs) :
    ∃ it : XItem S α ι, (Γ₁, it, Δ) ∈ context₁AtData Γ₁ Γ₂ d r cs := by
  cases hu : unify (ctxMatch cs d.ls) [] with
  | fail => rw [context₁At_fail hu] at h; exact absurd h (by simp)
  | success σ =>
    rw [context₁At_success hu] at h
    rw [context₁AtData_success hu]
    split at h
    case isFalse => exact absurd h (by simp)
    case isTrue htests =>
      rw [List.mem_singleton] at h
      subst h
      split
      case isTrue => exact ⟨_, List.mem_singleton_self _⟩
      case isFalse hc => exact absurd htests hc

/-- **The enumerator with the search's data**, over the same cuts, rules, decompositions and
choices as `stepContext₁`. -/
def stepContext₁Data (R₀ : RuleList S α) (Γ : XSystem S α ι) :
    List (XSystem S α ι × XItem S α ι × XSystem S α ι) :=
  let V := xVarsFinset Γ
  let introV := xIntroFinset Γ
  let solvedV := xSolvedFinset Γ
  let cuts := zoneCuts Γ
  R₀.flatMap fun p =>
    let ren := freshRenList V (Term.varList p.2.1)
    let σr := Assoc.toSubst ren
    let l' := p.2.1.subst σr
    let r' := p.2.2.subst σr
    (decompList l').flatMap fun d =>
      if isApp d.ctx &&
          decide (∃ q ∈ d.ls, (⟨p.1, r'⟩ : STerm S α) ∈ Term.subtermsFinset q.2 ∧
            (⟨p.1, r'⟩ : STerm S α) ≠ ⟨q.1, q.2⟩) &&
          decide (∀ q ∈ d.zs, Kinds.Pub (S.cst q.1)) &&
          decide (∀ q ∈ d.pars, ∀ v ∈ (q.2).varFinset, v ∉ solvedV) &&
          decide (∀ q ∈ d.pars, ∀ v ∈ (q.2).varFinset, v ∉ V) then
        (choiceListU Γ d.ls).flatMap fun cs =>
          match unify (ctxMatch cs d.ls) [] with
          | .success σ =>
            if decide (∀ v ∈ Assoc.dom σ, v ∉ introV) &&
                decide (∀ v ∈ Assoc.dom σ, ∀ w ∈ (Assoc.toSubst σ v.1 v.2).varFinset,
                  w ∉ solvedV) &&
                decide (∀ v ∈ Assoc.dom σ, v ∉ solvedV) &&
                decide (ctxMatches (ctxMatch cs d.ls) = false ∨
                  ∀ v ∈ V, Assoc.toSubst σ v.1 v.2 = Term.var v.2) then
              let yt := freshKeyTable
                (V ∪ (Assoc.dom σ).toFinset ∪
                  d.pars.foldr (fun q acc => (q.2).varFinset ∪ acc) ∅)
                (d.ys ++ d.zs)
              let ys := lookupKeyAux yt.2 yt.1
              let rcp := rcpOf cs ys
              let rcp' := rcpOf' cs ys d.zs
              let σs := Assoc.toSubst σ
              let r'' := r'.subst σs
              let it := XItem.know (d.ctx.subst rcp') fun _ => r''
              let blk := d.block₁ ys rcp rcp' r'
              let recs := xRecordsFo (Assoc.dom σ) σs
              cuts.flatMap fun (c : XSystem S α ι × XSystem S α ι) =>
                if cutOk c.1 d cs rcp then
                  [(c.1, it, xSubstFoAssoc σ (c.1 ++ blk ++ c.2) ++ recs)]
                else []
            else []
          | .fail => []
      else []

/-- **Membership characterization of `stepContext₁Data`**, equivalent to the unhoisted
enumeration. -/
theorem mem_stepContext₁Data_iff [Subsingleton ι] {R₀ : RuleList S α} {Γ c₁ : XSystem S α ι}
    {it : XItem S α ι} {Δ : XSystem S α ι} :
    (c₁, it, Δ) ∈ stepContext₁Data R₀ Γ ↔
      ∃ c ∈ zoneCuts Γ, ∃ p ∈ R₀,
        ∃ d ∈ decompList (p.2.1.subst (ruleRen Γ p.2.1)),
          ∃ cs ∈ choiceListU Γ d.ls,
            (c₁, it, Δ) ∈ context₁AtData c.1 c.2 d (p.2.2.subst (ruleRen Γ p.2.1)) cs := by
  constructor
  · intro h
    unfold stepContext₁Data at h
    rw [List.mem_flatMap] at h
    obtain ⟨p, hp, h⟩ := h
    rw [List.mem_flatMap] at h
    obtain ⟨d, hd, h⟩ := h
    split at h
    · rename_i hdok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdok
      obtain ⟨⟨⟨⟨happ, hsub⟩, hpubc⟩, hqfo⟩, hqfr⟩ := hdok
      rw [List.mem_flatMap] at h
      obtain ⟨cs, hcs, h⟩ := h
      cases hu : unify (ctxMatch cs d.ls) [] with
      | fail => rw [hu] at h; exact absurd h List.not_mem_nil
      | success σ =>
        rw [hu] at h
        dsimp only at h
        split at h
        · rename_i hσok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hσok
          obtain ⟨⟨⟨hintro, himg⟩, hdomsol⟩, hfix⟩ := hσok
          rw [List.mem_flatMap] at h
          obtain ⟨c, hc, h⟩ := h
          have hΓ : Γ = c.1 ++ c.2 := eq_of_mem_zoneCuts hc
          have hV : xVarsFinset Γ = xVarsFinset (c.1 ++ c.2) := congrArg xVarsFinset hΓ
          have hI : xIntroFinset Γ = xIntroFinset (c.1 ++ c.2) := congrArg xIntroFinset hΓ
          have hS : xSolvedFinset Γ = xSolvedFinset (c.1 ++ c.2) := congrArg xSolvedFinset hΓ
          split at h
          · rename_i hcok
            simp only [cutOk, Bool.and_eq_true, decide_eq_true_eq] at hcok
            obtain ⟨hleg, hcov⟩ := hcok
            rw [List.mem_singleton] at h
            have hys : lookupKeyAux
                (freshKeyTable (xVarsFinset Γ ∪ (Assoc.dom σ).toFinset ∪
                  d.pars.foldr (fun q acc => (q.2).varFinset ∪ acc) ∅) (d.ys ++ d.zs)).2
                (freshKeyTable (xVarsFinset Γ ∪ (Assoc.dom σ).toFinset ∪
                  d.pars.foldr (fun q acc => (q.2).varFinset ∪ acc) ∅) (d.ys ++ d.zs)).1 =
                ctxYs (c.1 ++ c.2) σ d := by
              rw [lookupKeyAux_freshKeyTable, ctxYs, ctxForbid]
              exact congrArg (fun W => freshKeyList
                (W ∪ (Assoc.dom σ).toFinset ∪
                  d.pars.foldr (fun q acc => (q.2).varFinset ∪ acc) ∅) (d.ys ++ d.zs)) hV
            dsimp only [ruleRen]
            refine ⟨c, hc, p, hp, d, hd, cs, hcs, ?_⟩
            have hok : Context₁Ok c.1 c.2 d (p.2.2.subst
                (Assoc.toSubst (freshRenList (xVarsFinset Γ) (Term.varList p.2.1)))) cs σ := by
              refine ⟨happ, hsub, hpubc, ?_, hcov, hI ▸ hintro, hS ▸ himg, hS ▸ hqfo,
                fun q hq v hv hc => hqfr q hq v hv (hV ▸ hc), fun v hv hc => ?_,
                hfix.imp_right fun hf v hv => hf v (hV ▸ hv)⟩
              · simpa only [hys] using hleg
              · rw [mem_xSolvedFinset, xSolved_middle (solvedVar_block₁ d _ _ _ _),
                  ← mem_xSolvedFinset, ← hS] at hc
                exact hdomsol v hv hc
            rw [context₁AtData_success hu]
            simp only [hok, ↓reduceIte]
            rw [hys, xSubstFoAssoc_eq] at h
            exact List.mem_singleton.mpr h
          · exact absurd h List.not_mem_nil
        · exact absurd h List.not_mem_nil
    · exact absurd h List.not_mem_nil
  · rintro ⟨c, hc, p, hp, d, hd, cs, hcs, h⟩
    dsimp only [ruleRen] at d hd hcs h
    have hΓ : Γ = c.1 ++ c.2 := eq_of_mem_zoneCuts hc
    have hV : xVarsFinset Γ = xVarsFinset (c.1 ++ c.2) := congrArg xVarsFinset hΓ
    have hI : xIntroFinset Γ = xIntroFinset (c.1 ++ c.2) := congrArg xIntroFinset hΓ
    have hS : xSolvedFinset Γ = xSolvedFinset (c.1 ++ c.2) := congrArg xSolvedFinset hΓ
    cases hu : unify (ctxMatch cs d.ls) [] with
    | fail => rw [context₁AtData_fail hu] at h; exact absurd h List.not_mem_nil
    | success σ =>
      rw [context₁AtData_success hu] at h
      split at h
      case isFalse => exact absurd h List.not_mem_nil
      case isTrue hok =>
        rw [List.mem_singleton] at h
        obtain ⟨happ, hsub, hpubc, hleg, hcov, hintro, himg, hqfo, hqfr, hfosol, hfix⟩ := hok
        have hys : lookupKeyAux
            (freshKeyTable (xVarsFinset Γ ∪ (Assoc.dom σ).toFinset ∪
              d.pars.foldr (fun q acc => (q.2).varFinset ∪ acc) ∅) (d.ys ++ d.zs)).2
            (freshKeyTable (xVarsFinset Γ ∪ (Assoc.dom σ).toFinset ∪
              d.pars.foldr (fun q acc => (q.2).varFinset ∪ acc) ∅) (d.ys ++ d.zs)).1 =
            ctxYs (c.1 ++ c.2) σ d := by
          rw [lookupKeyAux_freshKeyTable, ctxYs, ctxForbid]
          exact congrArg (fun W => freshKeyList
            (W ∪ (Assoc.dom σ).toFinset ∪
              d.pars.foldr (fun q acc => (q.2).varFinset ∪ acc) ∅) (d.ys ++ d.zs)) hV
        have hdomsol : ∀ v ∈ Assoc.dom σ, v ∉ xSolvedFinset Γ := fun v hv hc => by
          apply hfosol v hv
          rw [mem_xSolvedFinset, xSolved_middle (solvedVar_block₁ d _ _ _ _),
            ← mem_xSolvedFinset, ← hS]
          exact hc
        have hdok : (isApp d.ctx &&
            decide (∃ q ∈ d.ls, (⟨p.1, p.2.2.subst
              (Assoc.toSubst (freshRenList (xVarsFinset Γ) (Term.varList p.2.1)))⟩ : STerm S α) ∈
              Term.subtermsFinset q.2 ∧
              (⟨p.1, p.2.2.subst
                (Assoc.toSubst (freshRenList (xVarsFinset Γ) (Term.varList p.2.1)))⟩ : STerm S α) ≠
                ⟨q.1, q.2⟩) &&
            decide (∀ q ∈ d.zs, Kinds.Pub (S.cst q.1)) &&
            decide (∀ q ∈ d.pars, ∀ v ∈ (q.2).varFinset, v ∉ xSolvedFinset Γ) &&
            decide (∀ q ∈ d.pars, ∀ v ∈ (q.2).varFinset, v ∉ xVarsFinset Γ)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨⟨happ, hsub⟩, hpubc⟩, hS ▸ hqfo⟩,
            fun q hq v hv hc => hqfr q hq v hv (hV ▸ hc)⟩
        have hσok : (decide (∀ v ∈ Assoc.dom σ, v ∉ xIntroFinset Γ) &&
            decide (∀ v ∈ Assoc.dom σ, ∀ w ∈ (Assoc.toSubst σ v.1 v.2).varFinset,
              w ∉ xSolvedFinset Γ) &&
            decide (∀ v ∈ Assoc.dom σ, v ∉ xSolvedFinset Γ) &&
            decide (ctxMatches (ctxMatch cs d.ls) = false ∨
              ∀ v ∈ xVarsFinset Γ, Assoc.toSubst σ v.1 v.2 = Term.var v.2)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨hI ▸ hintro, hS ▸ himg⟩, hdomsol⟩,
            hfix.imp_right fun hf v hv => hf v (hV ▸ hv)⟩
        have hcok : cutOk c.1 d cs (rcpOf cs (ctxYs (c.1 ++ c.2) σ d)) = true := by
          simp only [cutOk, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hleg, hcov⟩
        unfold stepContext₁Data
        refine List.mem_flatMap.mpr ⟨p, hp, ?_⟩
        refine List.mem_flatMap.mpr ⟨d, hd, ?_⟩
        dsimp only
        simp only [hdok, ↓reduceIte]
        refine List.mem_flatMap.mpr ⟨cs, hcs, ?_⟩
        simp only [hu, hσok, ↓reduceIte]
        refine List.mem_flatMap.mpr ⟨c, hc, ?_⟩
        simp only [hys, hcok, ↓reduceIte, xSubstFoAssoc_eq]
        exact List.mem_singleton.mpr h

/-- **Its steps are `stepContext₁`'s.** -/
theorem mem_stepContext₁_of_data [Subsingleton ι] {R₀ : RuleList S α} {Γ c₁ : XSystem S α ι}
    {it : XItem S α ι} {Δ : XSystem S α ι} (h : (c₁, it, Δ) ∈ stepContext₁Data R₀ Γ) :
    Δ ∈ stepContext₁ R₀ Γ := by
  obtain ⟨c, hc, p, hp, d, hd, cs, hcs, h⟩ := mem_stepContext₁Data_iff.mp h
  exact List.mem_flatMap.mpr ⟨c, hc, List.mem_flatMap.mpr ⟨p, hp, List.mem_flatMap.mpr ⟨d, hd,
    List.mem_flatMap.mpr ⟨cs, mem_choiceList_of_mem_choiceListU hcs,
      mem_context₁At_of_data h⟩⟩⟩⟩

/-- **The data enumerator lists the step at the cut it was made at**: the twin of
`mem_stepContext₁_of_mem_context₁At'` that keeps the cut, which is what the covering of a
`Context-1` step carries (`MainCovered₁`). -/
theorem exists_mem_stepContext₁Data_of_mem_context₁At' [Subsingleton ι] {R₀ : RuleList S α}
    {Γ Γ₁ Γ₂ : XSystem S α ι} (hcut : Γ = Γ₁ ++ Γ₂)
    (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p) {p : Rule S α} (hp : p ∈ R₀)
    {L : Term S α p.1} (hL : L = p.2.1.subst (ruleRen Γ p.2.1)) {d : Decomp L}
    (hd : d ∈ decompList L)
    {cs : List (HoleRule S α ι)} (hcs : cs ∈ choiceListU Γ d.ls) {Δ : XSystem S α ι}
    (h : Δ ∈ context₁At Γ₁ Γ₂ d (p.2.2.subst (ruleRen Γ p.2.1)) cs) :
    ∃ it : XItem S α ι, (Γ₁, it, Δ) ∈ stepContext₁Data R₀ Γ := by
  subst hL
  obtain ⟨it, hit⟩ := exists_mem_context₁AtData_of_mem h
  exact ⟨it, mem_stepContext₁Data_iff.mpr ⟨(Γ₁, Γ₂), by rw [hcut]; exact mem_zoneCuts_of_eq hzone,
    p, hp, d, hd, cs, hcs, hit⟩⟩

end Context₁

end Compute
