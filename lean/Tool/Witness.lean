import Tool.Sig
import Compute.Rewrite
import Compute.Finsets
import Compute.Lists
import Procedure.Resolved

/-!
# The canonical solution, concretely

`prop:syst_resolus`(1) builds a resolved system's solution out of **fresh free public constants**,
one per unresolved variable, and the development packages what the construction needs as
`FreshConsts E Γ` — fifteen fields, of which `exists_freshConsts` proves the existence classically.
A tool cannot print a witness from a `Nonempty`, so this is the construction as *data*, at the
tool's signature.

Three things make it come out short.

* The constants are `pc (bound + rep x)`, where `bound` exceeds every public constant the system
  and the rules mention — so freshness, non-occurrence and freeness are all the one inequality.
* `rep` is the **pairing** of `FreshConsts.paired`: a constraint's second-order variable goes to
  the variable it deduces, and everything else to itself. Reading the pairing off the system, rather
  than choosing constants and then matching them, is what makes `paired` hold by construction.
* The two inverses are `backOf` applied to two partial maps on indices, which is where the pairing's
  one subtlety lives: `rep` collapses `X` and `x` onto one constant, so the first-order inverse
  sends it back to `x` and the second-order one to `X`.

What the construction asks of the system is that its kinds be separated — no variable both deduced
by a constraint and asked for by one — which is `XKindsOk` and which the tool checks.
-/

namespace Tool

open Preliminaires Specification Procedure Compute

/-! ## A bound above the constants in play -/

/-- The index of a public constant. -/
def pcIndex : Op → Option ℕ
  | .pc i => some i
  | _ => none

/-- A bound above every public constant a finite set of symbols mentions. -/
def pcBound (F : Finset Op) : ℕ := 1 + (F.image fun f => (pcIndex f).getD 0).sup id

theorem lt_pcBound {F : Finset Op} {f : Op} {i : ℕ} (hf : f ∈ F) (hi : pcIndex f = some i) :
    i < pcBound F := by
  have h : i ∈ F.image fun f => (pcIndex f).getD 0 :=
    Finset.mem_image.mpr ⟨f, hf, by rw [hi]; rfl⟩
  have hle := Finset.le_sup (f := id) h
  simp only [id_eq] at hle
  rw [pcBound]
  omega

/-- And the bound the construction uses: above the system's constants and the **theory**'s — the
two places `FreshConsts` asks a constant to be new in — and above a further finite set `X` of
symbols the caller may name: the second mode compares the leaf with another system and asks the
constants to be new in that system as well (`sol_csRead_of_test`'s `hoccpub` and `hocceq`). -/
def bound (Γ : XSystem sig var Unit) (E : List (Rule sig var)) (X : Finset Op := ∅) : ℕ :=
  pcBound (xOpFinset Γ ∪
    E.foldr (fun (p : Rule sig var) acc => opFinset p.lhs ∪ opFinset p.rhs ∪ acc) ∅ ∪ X)

theorem lt_bound_of_xOccursOp {Γ : XSystem sig var Unit} {E : List (Rule sig var)}
    {X : Finset Op} {f : Op} {i : ℕ} (h : xOccursOp f Γ) (hi : pcIndex f = some i) :
    i < bound Γ E X :=
  lt_pcBound (Finset.mem_union_left _ (Finset.mem_union_left _ (mem_xOpFinset_of_occursOp h))) hi

/-- A symbol of the extra set is below the bound. -/
theorem lt_bound_of_mem_extra {Γ : XSystem sig var Unit} {E : List (Rule sig var)}
    {X : Finset Op} {f : Op} {i : ℕ} (h : f ∈ X) (hi : pcIndex f = some i) : i < bound Γ E X :=
  lt_pcBound (Finset.mem_union_right _ h) hi

theorem lt_bound_of_mem_rules {Γ : XSystem sig var Unit} {E : List (Rule sig var)}
    {X : Finset Op} {f : Op} {i : ℕ} {p : Rule sig var} (hp : p ∈ E)
    (hf : Occurs f p.lhs ∨ Occurs f p.rhs) (hi : pcIndex f = some i) : i < bound Γ E X := by
  refine lt_pcBound (Finset.mem_union_left _ (Finset.mem_union_right _ ?_)) hi
  clear hi
  induction E with
  | nil => simp at hp
  | cons q rest ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · refine Finset.mem_union_left _ ?_
      rcases hf with h | h
      · exact Finset.mem_union_left _ ((mem_opFinset (S := sig) (α := var)).mpr h)
      · exact Finset.mem_union_right _ ((mem_opFinset (S := sig) (α := var)).mpr h)
    · exact Finset.mem_union_right _ (ih hp)

/-! ## The pairing, read off the system -/

/-- The variable a constraint deduces, read off one item: the item is the constraint of `z` and
asks for a variable. -/
def dedOfItem (z : ℕ) : XItem sig var Unit → Option ℕ
  | .ded X t => if X = z then (match t () with | .var y => some y | .app .. => none) else none
  | _ => none

/-- The variable a constraint deduces, if this is a constraint's own variable. -/
def dedOf (Γ : XSystem sig var Unit) (z : ℕ) : Option ℕ := Γ.findSome? (dedOfItem z)

/-- **The pairing of `FreshConsts.paired`**: a constraint's variable goes to the variable it
deduces, and everything else to itself. -/
def rep (Γ : XSystem sig var Unit) (z : ℕ) : ℕ := (dedOf Γ z).getD z

/-- The constraint asking for `z`, read off one item. -/
def soOfItem (z : ℕ) : XItem sig var Unit → Option ℕ
  | .ded X t => (match t () with | .var y => if y = z then some X else none | .app .. => none)
  | _ => none

/-- And the pairing's inverse: the constraint that asks for this variable, if there is one. -/
def soOf (Γ : XSystem sig var Unit) (z : ℕ) : ℕ := (Γ.findSome? (soOfItem z)).getD z

/-! ## The constants and the two inverses -/

/-- The constant of each variable: one above everything in play, at its pairing representative. -/
def cOf (Γ : XSystem sig var Unit) (E : List (Rule sig var)) (X : Finset Op := ∅) :
    ∀ τ : sig.Srt, var τ → sig.Op :=
  fun _ x => .pc (bound Γ E X + rep Γ x)

/-- The first-order inverse: back to the variable the index names. -/
def invFo (Γ : XSystem sig var Unit) (E : List (Rule sig var)) (X : Finset Op := ∅) :
    ∀ τ : sig.Srt, sig.Op → Option (var τ) := fun _ f =>
  (pcIndex f).bind fun i => if bound Γ E X ≤ i then some (i - bound Γ E X) else none

/-- And the second-order one, which differs exactly at a paired constant. -/
def invSo (Γ : XSystem sig var Unit) (E : List (Rule sig var)) (X : Finset Op := ∅) :
    ∀ τ : sig.Srt, sig.Op → Option (var τ) := fun _ f =>
  (pcIndex f).bind fun i => if bound Γ E X ≤ i then some (soOf Γ (i - bound Γ E X)) else none

theorem pcIndex_eq_some {f : Op} {i : ℕ} (h : pcIndex f = some i) : f = Op.pc i := by
  cases f with
  | pc j =>
    rw [pcIndex, Option.some.injEq] at h
    rw [h]
  | _ => simp [pcIndex] at h

theorem invFo_cOf (Γ : XSystem sig var Unit) (E : List (Rule sig var)) (X : Finset Op)
    (τ : sig.Srt) (x : var τ) : invFo Γ E X τ (cOf Γ E X τ x) = some (rep Γ x) := by
  simp [invFo, cOf, pcIndex]

theorem invSo_cOf (Γ : XSystem sig var Unit) (E : List (Rule sig var)) (X : Finset Op)
    (τ : sig.Srt) (x : var τ) : invSo Γ E X τ (cOf Γ E X τ x) = some (soOf Γ (rep Γ x)) := by
  simp [invSo, cOf, pcIndex]

/-- **What the inverses replace is a public constant above the bound** — which is the one
inequality freshness, non-occurrence and freeness all come from. -/
theorem exists_index_of_replaced {Γ : XSystem sig var Unit} {E : List (Rule sig var)}
    {X : Finset Op} {inv : ∀ τ : sig.Srt, sig.Op → Option (var τ)}
    (hinv : ∀ (τ : sig.Srt) (f : sig.Op), (inv τ f).isSome = true →
      ∃ i, pcIndex f = some i ∧ bound Γ E X ≤ i)
    {f : sig.Op} (h : Replaced (backOf (α := var) inv) f) :
    ∃ i, pcIndex f = some i ∧ bound Γ E X ≤ i :=
  hinv (sig.resSort f) f (replaced_backOf h)

theorem invFo_isSome {Γ : XSystem sig var Unit} {E : List (Rule sig var)} {X : Finset Op}
    (τ : sig.Srt) (f : sig.Op) (h : (invFo Γ E X τ f).isSome = true) :
    ∃ i, pcIndex f = some i ∧ bound Γ E X ≤ i := by
  cases f with
  | pc i =>
    refine ⟨i, rfl, ?_⟩
    by_cases hle : bound Γ E X ≤ i
    · exact hle
    · simp [invFo, pcIndex, hle] at h
  | _ => simp [invFo, pcIndex] at h

theorem invSo_isSome {Γ : XSystem sig var Unit} {E : List (Rule sig var)} {X : Finset Op}
    (τ : sig.Srt) (f : sig.Op) (h : (invSo Γ E X τ f).isSome = true) :
    ∃ i, pcIndex f = some i ∧ bound Γ E X ≤ i := by
  cases f with
  | pc i =>
    refine ⟨i, rfl, ?_⟩
    by_cases hle : bound Γ E X ≤ i
    · exact hle
    · simp [invSo, pcIndex, hle] at h
  | _ => simp [invSo, pcIndex] at h


/-! ## The three facts the fields share

Freshness, non-occurrence and freeness are all the one inequality: what an inverse replaces is a
public constant at or above the bound, and the bound is above every public constant the system and
the rules mention.
-/

section Shared

variable {Γ : XSystem sig var Unit} {E : List (Rule sig var)} {X : Finset Op}
  {inv : ∀ τ : sig.Srt, sig.Op → Option (var τ)}

/-- What the two inverses have in common: they replace only constants at or above the bound. -/
abbrev AboveBound (Γ : XSystem sig var Unit) (E : List (Rule sig var)) (X : Finset Op)
    (inv : ∀ τ : sig.Srt, sig.Op → Option (var τ)) : Prop :=
  ∀ (τ : sig.Srt) (f : sig.Op), (inv τ f).isSome = true →
    ∃ i, pcIndex f = some i ∧ bound Γ E X ≤ i

theorem arity_of_replaced (hinv : AboveBound Γ E X inv) {f : sig.Op}
    (h : Replaced (backOf (α := var) inv) f) :
    sig.arity f = 0 := by
  obtain ⟨i, hi, -⟩ := exists_index_of_replaced hinv h
  rw [pcIndex_eq_some hi]

theorem notIn_of_replaced (hinv : AboveBound Γ E X inv) {f : sig.Op}
    (h : Replaced (backOf (α := var) inv) f) :
    ¬ xOccursOp f Γ := by
  obtain ⟨i, hi, hle⟩ := exists_index_of_replaced hinv h
  intro hocc
  exact absurd (lt_bound_of_xOccursOp (E := E) (X := X) hocc hi) (by omega)

/-- **And none of them is in the extra set.** -/
theorem not_mem_extra_of_replaced (hinv : AboveBound Γ E X inv) {f : sig.Op}
    (h : Replaced (backOf (α := var) inv) f) : f ∉ X := by
  obtain ⟨i, hi, hle⟩ := exists_index_of_replaced hinv h
  intro hf
  exact absurd (lt_bound_of_mem_extra (Γ := Γ) (E := E) hf hi) (by omega)

theorem free_of_replaced (hinv : AboveBound Γ E X inv) {f : sig.Op}
    (h : Replaced (backOf (α := var) inv) f) :
    FreeSem (RuleList.toRules E) f := by
  obtain ⟨i, hi, hle⟩ := exists_index_of_replaced hinv h
  refine freeSem_of_freeSyn (freeSyn_of_not_occurs fun p hp => ⟨fun hocc => ?_, fun hocc => ?_⟩)
  · exact absurd (lt_bound_of_mem_rules (Γ := Γ) (X := X) (RuleList.mem_toRules.mp hp)
      (Or.inl hocc) hi) (by omega)
  · exact absurd (lt_bound_of_mem_rules (Γ := Γ) (X := X) (RuleList.mem_toRules.mp hp)
      (Or.inr hocc) hi) (by omega)

end Shared

/-- A variable a constraint asks for is one the values mention. -/
theorem mem_xValVars_of_ded {Γ : XSystem sig var Unit} {τ : sig.Srt} {X x : var τ}
    (hmem : XItem.ded X (fun _ : Unit => Term.var x) ∈ Γ) :
    (⟨τ, x⟩ : Sigma var) ∈ xValVars Γ :=
  Set.mem_biUnion hmem (by
    rw [XItem.valVars, Val.vars]
    exact Set.mem_iUnion.mpr ⟨(), by simp⟩)

/-! ## The construction

The three hypotheses are the system's kinds being **separated**, read where the construction needs
it: a variable the values mention is not a constraint's own (so its constant is its own), the
pairing inverts on the second-order side, and the scan finds the constraint it should. `XKindsOk`
is what gives them, and each is a finite condition the tool can check.
-/

/-- **`prop:syst_resolus`(1)'s fresh constants, as data** — the construction `exists_freshConsts`
proves to exist, at the tool's signature and computably, so that a witness can be printed. -/
def freshConsts (Γ : XSystem sig var Unit) (E : List (Rule sig var))
    (hval : ∀ (τ : sig.Srt) (x : var τ), (⟨τ, x⟩ : Sigma var) ∈ xValVars Γ → rep Γ x = x)
    (hso : ∀ (τ : sig.Srt) (X : var τ), (⟨τ, X⟩ : Sigma var) ∈ xSoVars Γ →
      soOf Γ (rep Γ X) = X)
    (hded : ∀ (τ : sig.Srt) (X x : var τ),
      XItem.ded X (fun _ : Unit => Term.var x) ∈ Γ → rep Γ X = x) (X : Finset Op := ∅) :
    FreshConsts (RuleList.toRules E) Γ where
  c := cOf Γ E X
  pub _ _ := trivial
  arity _ _ := rfl
  sort _ _ := rfl
  paired {τ} X' x hmem := by
    rw [cOf, cOf, hded τ X' x hmem, hval τ x (mem_xValVars_of_ded hmem)]
  back := backOf (invFo Γ E X)
  back_free f hf := free_of_replaced invFo_isSome hf
  back_arity f hf := arity_of_replaced invFo_isSome hf
  back_notIn f hf := notIn_of_replaced invFo_isSome hf
  back_inv τ x hx :=
    replaceConsts_backOf' rfl rfl (by rw [invFo_cOf, hval τ x hx])
  backSo := backOf (invSo Γ E X)
  backSo_free f hf := free_of_replaced invSo_isSome hf
  backSo_arity f hf := arity_of_replaced invSo_isSome hf
  backSo_notIn f hf := notIn_of_replaced invSo_isSome hf
  backSo_inv τ X' hX :=
    replaceConsts_backOf' rfl rfl (by rw [invSo_cOf, hso τ X' hX])

/-- **The replaced constants are new in the extra set too**, on both sides. -/
theorem freshConsts_back_not_mem_extra {Γ : XSystem sig var Unit} {E : List (Rule sig var)}
    {hval} {hso} {hded} {X : Finset Op} {f : Op}
    (h : Replaced (freshConsts Γ E hval hso hded X).back f) : f ∉ X :=
  not_mem_extra_of_replaced invFo_isSome h

theorem freshConsts_backSo_not_mem_extra {Γ : XSystem sig var Unit} {E : List (Rule sig var)}
    {hval} {hso} {hded} {X : Finset Op} {f : Op}
    (h : Replaced (freshConsts Γ E hval hso hded X).backSo f) : f ∉ X :=
  not_mem_extra_of_replaced invSo_isSome h

/-! ## The conditions, as one test

`freshConsts` asks three things of the system, and each is the **separation of the two kinds** read
where the construction needs it. All three are finite, so the tool decides them rather than
assuming them: the first two run over the finite readings of §4.1's two kinds of variable, the
third over the system's own items.
-/

/-- **The three conditions as one decision.** -/
def kindsTest (Γ : XSystem sig var Unit) : Bool :=
  decide (∀ p ∈ xValVarsFinset Γ, rep Γ p.2 = p.2) &&
    decide (∀ p ∈ xSoVarsFinset Γ, soOf Γ (rep Γ p.2) = p.2) &&
      Γ.all fun it =>
        match it with
        | .ded X t => match t () with
          | .var y => rep Γ X == y
          | .app .. => true
        | _ => true

theorem kindsTest_val {Γ : XSystem sig var Unit} (h : kindsTest Γ = true) (τ : sig.Srt)
    (x : var τ) (hx : (⟨τ, x⟩ : Sigma var) ∈ xValVars Γ) : rep Γ x = x := by
  rw [kindsTest, Bool.and_eq_true, Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.1 ⟨τ, x⟩ (mem_xValVarsFinset_iff.mpr hx)

theorem kindsTest_so {Γ : XSystem sig var Unit} (h : kindsTest Γ = true) (τ : sig.Srt)
    (X : var τ) (hX : (⟨τ, X⟩ : Sigma var) ∈ xSoVars Γ) : soOf Γ (rep Γ X) = X := by
  rw [kindsTest, Bool.and_eq_true, Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.2 ⟨τ, X⟩ (mem_xSoVarsFinset.mpr hX)

theorem kindsTest_ded {Γ : XSystem sig var Unit} (h : kindsTest Γ = true) (τ : sig.Srt)
    (X x : var τ) (hmem : XItem.ded X (fun _ : Unit => Term.var x) ∈ Γ) : rep Γ X = x := by
  rw [kindsTest, Bool.and_eq_true, Bool.and_eq_true] at h
  have := List.all_eq_true.mp h.2 _ hmem
  simpa using this

/-! ### The test holds at every well-formed, pre-resolved system with separated kinds

The three conditions are not assumptions about the input: at a system a standard derivation reaches
— well formed, pre-resolved, its kinds separated — each is a theorem, so a leaf of the search never
fails the test (`kindsTest_of_wf`). The scans `dedOf` and `soOf` find what they look for because a
well-formed system binds each variable once and a pre-resolved one asks for each variable once.
-/

section KindsOfWF

/-- Two distinct members of a list sit at two positions, in one order or the other. -/
theorem exists_dec_pair {β : Type} {l : List β} {a b : β} (ha : a ∈ l) (hb : b ∈ l)
    (hne : a ≠ b) :
    ∃ l₁ l₂ l₃ : List β, l = l₁ ++ a :: (l₂ ++ b :: l₃) ∨ l = l₁ ++ b :: (l₂ ++ a :: l₃) := by
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm hne)
      obtain ⟨l₂, l₃, hdec⟩ := List.append_of_mem hb'
      exact ⟨[], l₂, l₃, Or.inl (by rw [hdec]; rfl)⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · obtain ⟨l₂, l₃, hdec⟩ := List.append_of_mem ha'
        exact ⟨[], l₂, l₃, Or.inr (by rw [hdec]; rfl)⟩
      · obtain ⟨l₁, l₂, l₃, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l₁, l₂, l₃, Or.inl (by rw [h]; rfl)⟩
        · exact ⟨x :: l₁, l₂, l₃, Or.inr (by rw [h]; rfl)⟩

/-- **A well-formed system has one constraint per second-order variable.** -/
theorem ded_unique {Γ : XSystem sig var Unit} (hwf : XSysWF Γ) {X : ℕ}
    {t t' : Val sig var Unit ()} (h₁ : XItem.ded X t ∈ Γ) (h₂ : XItem.ded X t' ∈ Γ) : t = t' := by
  by_contra hne
  have hne' : (XItem.ded X t : XItem sig var Unit) ≠ XItem.ded X t' := fun he => by
    simp only [XItem.ded.injEq, heq_eq_eq, true_and] at he
    exact hne he
  obtain ⟨l₁, l₂, l₃, hdec | hdec⟩ := exists_dec_pair h₁ h₂ hne'
  · exact hwf.intro_ne hdec (p := ⟨(), X⟩) (by simp) (by simp)
  · exact hwf.intro_ne hdec (p := ⟨(), X⟩) (by simp) (by simp)

/-- **A pre-resolved system asks for each variable once.** -/
theorem covered_unique {Γ : XSystem sig var Unit} (hpre : XPreResolved Γ) {X X' y : ℕ}
    (h₁ : (XItem.ded X (fun _ : Unit => (Term.var y : Term sig var ())) : XItem sig var Unit) ∈ Γ)
    (h₂ : (XItem.ded X' (fun _ : Unit => (Term.var y : Term sig var ())) :
      XItem sig var Unit) ∈ Γ) :
    X = X' := by
  by_contra hne
  have hne' : (XItem.ded X (fun _ : Unit => (Term.var y : Term sig var ())) : XItem sig var Unit) ≠
      XItem.ded X' (fun _ : Unit => (Term.var y : Term sig var ())) := fun he => by
    simp only [XItem.ded.injEq, heq_eq_eq, true_and, and_true] at he
    exact hne he
  have hcov : ∀ Z : ℕ, (⟨(), y⟩ : Sigma var) ∈
      XItem.covered (XItem.ded Z (fun _ : Unit => (Term.var y : Term sig var ()))) := fun Z =>
    Set.mem_iUnion.mpr ⟨(), by simp⟩
  obtain ⟨l₁, l₂, l₃, hdec | hdec⟩ := exists_dec_pair h₁ h₂ hne'
  · exact Set.disjoint_left.mp (hpre.disj _ _ _ _ _ hdec) (hcov X) (hcov X')
  · exact Set.disjoint_left.mp (hpre.disj _ _ _ _ _ hdec) (hcov X') (hcov X)

/-- The scan finds nothing for a variable no constraint has. -/
theorem dedOf_eq_none {Γ : XSystem sig var Unit} {z : ℕ}
    (h : (⟨(), z⟩ : Sigma var) ∉ xDed Γ) : dedOf Γ z = none := by
  rw [dedOf, List.findSome?_eq_none_iff]
  intro it hit
  cases it with
  | @ded τ X t =>
    cases τ
    simp only [dedOfItem]
    split
    · rename_i hX
      exact absurd (List.mem_map.mpr ⟨_, hit, by rw [hX]; rfl⟩) h
    · rfl
  | _ => rfl

/-- And finds the variable a constraint asks for. -/
theorem dedOf_eq_some {Γ : XSystem sig var Unit} (hwf : XSysWF Γ) {X y : ℕ}
    (h : (XItem.ded X (fun _ : Unit => (Term.var y : Term sig var ())) : XItem sig var Unit) ∈ Γ) :
    dedOf Γ X = some y := by
  have hsome : (dedOf Γ X).isSome = true := by
    rw [dedOf, List.findSome?_isSome_iff]
    exact ⟨_, h, by simp [dedOfItem]⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hsome
  rw [hb]
  rw [dedOf] at hb
  obtain ⟨a, ha, hfa⟩ := List.exists_of_findSome?_eq_some hb
  cases a with
  | @ded τ X' t' =>
    cases τ
    simp only [dedOfItem] at hfa
    split at hfa
    · rename_i hX'
      subst hX'
      split at hfa
      · rename_i y' ht'
        rw [Option.some.injEq] at hfa
        subst hfa
        have ht : t' = fun _ => Term.var y' := funext fun i => by cases i; exact ht'
        subst ht
        have := congrFun (ded_unique hwf ha h) ()
        rw [Term.var.injEq] at this
        rw [this]
      · cases hfa
    · cases hfa
  | _ => cases hfa

/-- The scan back finds the constraint asking for a variable. -/
theorem soOf_eq_of_mem {Γ : XSystem sig var Unit} (hpre : XPreResolved Γ) {X y : ℕ}
    (h : (XItem.ded X (fun _ : Unit => (Term.var y : Term sig var ())) : XItem sig var Unit) ∈ Γ) :
    soOf Γ y = X := by
  rw [soOf]
  have hsome : (Γ.findSome? (soOfItem y)).isSome = true := by
    rw [List.findSome?_isSome_iff]
    exact ⟨_, h, by simp [soOfItem]⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hsome
  rw [hb, Option.getD_some]
  obtain ⟨a, ha, hfa⟩ := List.exists_of_findSome?_eq_some hb
  cases a with
  | @ded τ X' t' =>
    cases τ
    simp only [soOfItem] at hfa
    split at hfa
    · rename_i y' ht'
      split at hfa
      · rename_i hy
        subst hy
        rw [Option.some.injEq] at hfa
        subst hfa
        have ht : t' = fun _ => Term.var y' := funext fun i => by cases i; exact ht'
        subst ht
        exact covered_unique hpre ha h
      · cases hfa
    · cases hfa
  | _ => cases hfa

/-- And leaves alone a variable no constraint asks for. -/
theorem soOf_eq_self {Γ : XSystem sig var Unit} {z : ℕ}
    (h : ∀ X : ℕ, (XItem.ded X (fun _ : Unit => (Term.var z : Term sig var ())) :
      XItem sig var Unit) ∉ Γ) : soOf Γ z = z := by
  rw [soOf, List.findSome?_eq_none_iff.mpr ?_, Option.getD_none]
  intro it hit
  cases it with
  | @ded τ X t =>
    cases τ
    simp only [soOfItem]
    split
    · rename_i y hy
      split
      · rename_i hyz
        subst hyz
        have ht : t = fun _ => Term.var y := funext fun i => by cases i; exact hy
        subst ht
        exact absurd hit (h X)
      · rfl
    · rfl
  | _ => rfl

/-- **The kinds test holds at every well-formed, pre-resolved system whose kinds are separated.** -/
theorem kindsTest_of_wf {Γ : XSystem sig var Unit} (hwf : XSysWF Γ) (hpre : XPreResolved Γ)
    (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ) : kindsTest Γ = true := by
  rw [kindsTest, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨decide_eq_true fun p hp => ?_, decide_eq_true fun p hp => ?_⟩,
    List.all_eq_true.mpr fun it hit => ?_⟩
  · obtain ⟨τ, n⟩ := p
    cases τ
    have hp' := mem_xValVarsFinset_iff.mp hp
    have hnd : (⟨(), n⟩ : Sigma var) ∉ xDed Γ := fun hc =>
      hsep _ hp' (xBound_subset_xIntro _ (xDed_subset_xBound _ hc))
    change rep Γ n = n
    rw [rep, dedOf_eq_none hnd]
    rfl
  · obtain ⟨τ, n⟩ := p
    cases τ
    obtain ⟨-, hp2⟩ := mem_xSoVarsFinset.mp hp
    change soOf Γ (rep Γ n) = n
    by_cases hd : (⟨(), n⟩ : Sigma var) ∈ xDed Γ
    · obtain ⟨it, hit, hdv⟩ := List.mem_map.mp hd
      cases it with
      | @ded τ X t =>
        cases τ
        simp only [XItem.dedVar, Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hdv
        subst hdv
        obtain ⟨y, rfl⟩ := hpre.varRhs _ hit
        rw [rep, dedOf_eq_some hwf hit, Option.getD_some, soOf_eq_of_mem hpre hit]
      | _ => cases hdv
    · rw [rep, dedOf_eq_none hd, Option.getD_none]
      refine soOf_eq_self fun X hX => hp2 ?_
      exact Set.mem_biUnion hX (Set.mem_iUnion.mpr ⟨(), by simp⟩)
  · cases it with
    | @ded τ X t =>
      cases τ
      obtain ⟨y, rfl⟩ := hpre.varRhs _ hit
      change (rep Γ X == y) = true
      rw [rep, dedOf_eq_some hwf hit, Option.getD_some]
      exact beq_self_eq_true _
    | _ => rfl

end KindsOfWF

/-- **The construction, from the test alone** — which is what the tool has: a system in hand and a
decision about it, not the thesis' standing assumptions. -/
def freshConstsOf (Γ : XSystem sig var Unit) (E : List (Rule sig var))
    (h : kindsTest Γ = true) (X : Finset Op := ∅) : FreshConsts (RuleList.toRules E) Γ :=
  freshConsts Γ E (kindsTest_val h) (kindsTest_so h) (kindsTest_ded h) X

/-! ## The canonical solution

With the data in hand the assignment of §4.1.1 **computes**: `canonFrom` is a fold along the system,
and `rc₀` and `lv₀` were noncomputable only for want of a decision about being a parameter. So the
tool can print a solution and not merely assert one.
-/

/-- **The canonical solution of a resolved system, as data.** -/
def canonSol (Γ : XSystem sig var Unit) (E : List (Rule sig var)) (h : kindsTest Γ = true)
    (X : Finset Op := ∅) : Subst sig var var × (∀ τ : sig.Srt, var τ → Val sig var Unit τ) :=
  canonFrom (freshConstsOf Γ E h X).rc₀ (freshConstsOf Γ E h X).lv₀ Γ

/-- **And it is a solution** — `prop:syst_resolus`(1) at the tool's signature, with the data the
test provides. What the resolved system itself must satisfy is named: well-formedness, the records
being a substitution, and the environment's rules mentioning nothing free for the theory. -/
theorem canonSol_spec {Γ : XSystem sig var Unit} {E : List (Rule sig var)} {R : Rules sig var}
    (hRfree : ∀ p ∈ R, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs →
      ¬ FreeSem (RuleList.toRules E) f)
    (hwf : XSysWF Γ) (hσ : XSigmaOk Γ) (hres : XResolved (RuleList.toRules E) R Γ)
    (h : kindsTest Γ = true) (X : Finset Op := ∅) :
    RcOk (canonSol Γ E h X).1 Γ ∧
      XSatBy (RuleList.toRules E) R false (canonSol Γ E h X).1 (canonSol Γ E h X).2 Γ :=
  xSatBy_canonFrom hRfree hwf hσ hres (freshConstsOf Γ E h X)

/-! ## The variables to print it at

The theorem above is about the assignment, which is total; the printing has to choose where to read
it, and the system's own variables are the choice that tells the reader something. This list carries
no proof — nothing downstream depends on its being complete.
-/

/-- The variables an item mentions. -/
def itemVarList : XItem sig var Unit → List ℕ
  | .pub w => [w]
  | .ded X t => X :: (Term.varList (t ())).map (·.2)
  | .eq u v => (Term.varList (u ()) ++ Term.varList (v ())).map (·.2)
  | .neq u v => (Term.varList (u ()) ++ Term.varList (v ())).map (·.2)
  | .know M t => (Term.varList M ++ Term.varList (t ())).map (·.2)
  | .eqn Zs M N => Zs.map (·.2) ++ (Term.varList M ++ Term.varList N).map (·.2)
  | .norm t => (Term.varList (t ())).map (·.2)
  | .solFo x t => x :: (Term.varList (t ())).map (·.2)
  | .solSo X M => X :: (Term.varList M).map (·.2)

/-- And a system's, each once, in the order they are met. -/
def xVarList (Γ : XSystem sig var Unit) : List ℕ := (Γ.flatMap itemVarList).dedup

end Tool
