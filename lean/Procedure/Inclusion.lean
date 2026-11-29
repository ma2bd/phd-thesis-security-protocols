import Procedure.Criterion

/-!
# Standard systems and the inclusion criterion (`prop:syst_resolus`(2))

§4.6's second half — `prop:resume`'s clause 2, the S-equivalence one — rests entirely on
`prop:syst_resolus`(2) (procedure.tex:628–829): for `Σ` **resolved and standard** and `Σ'`
**initial, standard and positive**, the solutions of `Σ` fail to be included in those of `Σ'`
exactly when the canonical solution `prop:syst_resolus`(1) builds from `Σ` either misses `Σ'`
outright or makes one of `Σ`'s own equations fail in `Σ'`'s frame.

This file starts with what "standard" is, because it is not a side condition but a **shape**
(`def:step_inhand`, procedure.tex:536–557): the system carries a distinguished pair `X*, Y*` of
second-order variables of maximal arity, and the test `x =? y` between the values they deduce, in
one of three forms — (a) as it is written, (b) after `Constrain` has unified the two values, (c)
after `Coalesce` has merged the two constraints as well. The three are the shapes a derivation from
form (a) can reach, which is why the definition lists them.

Form (a) is **chapter 3's own `sTest`**: `sTest x y = [ded x, ded y, eq x y]`
(`Specification/Constraints.lean`), the triple `SEquivAt` appends to both sides of an
S-equivalence question. So "initial, standard and positive" is `Γ ++ sTest x y` with `Γ` positive
and the two variables fresh, and the encoding carries it over (`xStdA_ofCSystemW`).

The three forms are read **membership-wise**, with a clause saying nothing else in the system
mentions the four names. That is the thesis' reading — its systems are sets — and it is the right
one here too: the items the forms name do not keep a fixed position along a derivation, `Relate`
appending its own constraint of maximal arity *after* them and `Constrain` appending its record at
the end.

`prop:syst_standard` is here too: a step out of a standard system lands in one.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section FreeConsts

variable [∀ υ : S.Srt, Infinite (α υ)]

/-- **Closing an equation's binders off with fresh free constants keeps the two sides apart.** This
is `prop:symb_libre` read in the direction `prop:syst_resolus`(2) needs it: `=ᴱ` is stable under
*replacing* free constants by terms (`conv_replaceConsts`), so an equality between the closed terms
replaces back to one between the open ones, and the open inequality forbids it. The two hypotheses
are that the replacement undoes the closing, which is what "fresh" means. -/
theorem not_conv_subst_of_replaceConsts {E : Rules S α}
    {c : ∀ f : S.Op, Option (Term S α (S.resSort f))}
    (hfree : ∀ f, Replaced c f → FreeSem E f) {υ : S.Srt} {u v : Term S α υ}
    {μ : Subst S α α} (hu : replaceConsts c (u.subst μ) = u)
    (hv : replaceConsts c (v.subst μ) = v) (hne : ¬ Conv E u v) :
    ¬ Conv E (u.subst μ) (v.subst μ) := by
  intro hc
  refine hne ?_
  rw [← hu, ← hv]
  exact conv_replaceConsts hfree hc

end FreeConsts

section Facts

variable {lv : ∀ υ : S.Srt, α υ → Val S α ι υ}

/-- **The facts a system carries read the assignment at its own rules only**, so an update that
leaves every rule's recipe and value alone leaves `Φλ` alone. `xFacts_congr_rc` is too strong here:
form (c)'s record `Y* ↦ X*` *does* mention a name the update moves, and `xFacts` does not read
it. -/
theorem xFacts_congr_know {Γ : XSystem S α ι} {rc rc' : Subst S α α}
    {lv' : ∀ υ : S.Srt, α υ → Val S α ι υ}
    (h : ∀ (υ : S.Srt) (M : Term S α υ) (t : Val S α ι υ), XItem.know M t ∈ Γ →
      M.subst rc' = M.subst rc ∧ Val.isubst lv' t = Val.isubst lv t) :
    xFacts rc' lv' Γ = xFacts rc lv Γ := by
  have hitem : ∀ it ∈ Γ, XItem.fact rc' lv' it = XItem.fact rc lv it := by
    intro it hit
    cases it with
    | know M t =>
      obtain ⟨hM, ht⟩ := h _ M t hit
      rw [XItem.fact, XItem.fact, hM, ht]
    | _ => rfl
  ext F
  simp only [xFacts, Set.mem_ofPred_eq, List.mem_map]
  constructor
  · rintro ⟨it, hit, he⟩
    exact ⟨it, hit, by rw [← hitem it hit]; exact he⟩
  · rintro ⟨it, hit, he⟩
    exact ⟨it, hit, by rw [hitem it hit]; exact he⟩

end Facts

section Commute

variable [DecidableEq (Sigma α)]

/-- **Closing an equation's binders off commutes with evaluating in a frame.** The closing moves
only the binders, which the frame leaves alone and whose values it never mentions, so the two
orders agree — which is what lets the criterion's refutation, read at the open equation, be read at
the closed one. -/
theorem dsubst_subst_comm_of_closing {Zs : List (Sigma α)} {μ : Subst S α α}
    {ρ : ∀ υ : S.Srt, α υ → Val S α ι υ}
    (hμ : ∀ p : Sigma α, p ∉ Zs → μ p.1 p.2 = Term.var p.2)
    (hclosed : ∀ p ∈ Zs, (μ p.1 p.2).varFinset = ∅)
    (hρ : ∀ p ∈ Zs, ρ p.1 p.2 = fun _ : ι => Term.var p.2)
    (hav : ∀ (υ : S.Srt) (z : α υ), (⟨υ, z⟩ : Sigma α) ∉ Zs →
      ∀ i : ι, ∀ p ∈ (ρ υ z i).varFinset, p ∉ Zs)
    {υ₀ : S.Srt} (M : Term S α υ₀) :
    dsubst ρ (M.subst μ) = fun i => (dsubst ρ M i).subst μ := by
  funext i
  have h := subst_subst_comm (σ := μ) (ρ := fun υ z => ρ υ z i) hμ
    (fun p hp => by rw [hρ p hp]) (fun υ z hz p hp => hav υ z hz i p hp) M
  change (M.subst μ).subst (fun υ z => ρ υ z i) = (M.subst fun υ z => ρ υ z i).subst μ
  rw [h]
  refine Term.subst_congr fun q _ => ?_
  by_cases hz : q ∈ Zs
  · simp only [hz, ite_true]
    exact Term.subst_eq_self_of_eq_var_empty (hclosed q hz) _
  · simp only [hz, ite_false]
    rw [hμ q hz]

end Commute

section Spent

/-- **An item at the test that every assignment settles, or that the forms do not have to list**.
`Constrain` leaves two kinds of item behind that no reading of `def:step_inhand` lists: the equality
it fires at, substituted, when its two sides were already the same variable — which is what a
*second* copy of the test's equality becomes — and the normalisation condition it appends on the
value it keeps, when it fires at such an equality.

Tolerating them is what makes the three forms closed under the ten rules with no multiplicity
invariant beside them, and it costs little for two reasons. Both kinds are **test-shaped**
(`XItem.IsTestShape.of_isTestSpent`), so every avoidance fact the eight rules that leave the test
alone read off `XTestFresh` does not notice them. And both are about **one** name: an equality
between a variable and itself holds under every assignment, and a normalisation condition is the
obligation `prop:syst_resolus`(2)'s witness has to meet at the listed name anyway. -/
def XItem.IsTestSpent : XItem S α ι → Prop
  | .eq (τ := υ) u v => ∃ z : α υ, u = (fun _ => Term.var z) ∧ v = fun _ => Term.var z
  | .norm (τ := υ) t => ∃ z : α υ, t = fun _ => Term.var z
  | _ => False

@[simp] theorem not_isTestSpent_pub {υ : S.Srt} (w : α υ) :
    ¬ XItem.IsTestSpent (XItem.pub w : XItem S α ι) := not_false

@[simp] theorem not_isTestSpent_know {υ : S.Srt} (M : Term S α υ) (t : Val S α ι υ) :
    ¬ XItem.IsTestSpent (XItem.know M t : XItem S α ι) := not_false

@[simp] theorem not_isTestSpent_eqn {υ : S.Srt} (Zs : List (Sigma α)) (M N : Term S α υ) :
    ¬ XItem.IsTestSpent (XItem.eqn Zs M N : XItem S α ι) := not_false

@[simp] theorem not_isTestSpent_neq {υ : S.Srt} (u v : Val S α ι υ) :
    ¬ XItem.IsTestSpent (XItem.neq u v : XItem S α ι) := not_false

@[simp] theorem not_isTestSpent_ded {υ : S.Srt} (Z : α υ) (t : Val S α ι υ) :
    ¬ XItem.IsTestSpent (XItem.ded Z t : XItem S α ι) := not_false

@[simp] theorem not_isTestSpent_solFo {υ : S.Srt} (z : α υ) (t : Val S α ι υ) :
    ¬ XItem.IsTestSpent (XItem.solFo z t : XItem S α ι) := not_false

@[simp] theorem not_isTestSpent_solSo {υ : S.Srt} (Z : α υ) (M : Term S α υ) :
    ¬ XItem.IsTestSpent (XItem.solSo Z M : XItem S α ι) := not_false

end Spent

section Standard

variable [DecidableEq (Sigma α)]

/-- **Every variable an item mentions**: in a value, in a recipe, or as one it introduces. This is
`xVars` read at one item. -/
def XItem.allVars (it : XItem S α ι) : Set (Sigma α) :=
  XItem.valVars it ∪ XItem.recipeVars it ∪ XItem.intro it

theorem mem_xVars_of_mem_allVars {Γ : XSystem S α ι} {it : XItem S α ι} (hit : it ∈ Γ)
    {p : Sigma α} (hp : p ∈ XItem.allVars it) : p ∈ xVars Γ := by
  rcases hp with (hp | hp) | hp
  · exact Or.inl (Or.inl (Set.mem_biUnion hit hp))
  · exact Or.inl (Or.inr (Set.mem_biUnion hit hp))
  · exact Or.inr (Set.mem_biUnion hit hp)

theorem allVars_subset_of_mem {Γ : XSystem S α ι} {it : XItem S α ι} (hit : it ∈ Γ) :
    XItem.allVars it ⊆ xVars Γ := fun _ hp => mem_xVars_of_mem_allVars hit hp

variable {τ : S.Srt}

/-- **The four names the test pair uses**: the two recipes' variables and the two values'. -/
def xTestVars (X Y x y : α τ) : Set (Sigma α) :=
  {(⟨τ, X⟩ : Sigma α), ⟨τ, Y⟩, ⟨τ, x⟩, ⟨τ, y⟩}

/-- **Nothing but the listed items — and the ones `Constrain` spends — mentions the four names.**
The second tolerance is for the duplicate `Constrain` leaves behind: it is what makes the three
forms closed under the rules. -/
def XTestOnly (X Y x y : α τ) (Γ : XSystem S α ι) (L : List (XItem S α ι)) : Prop :=
  ∀ it ∈ Γ, it ∉ L → ¬ XItem.IsTestSpent it →
    ∀ p ∈ xTestVars X Y x y, p ∉ XItem.allVars it

/-- **`def:step_inhand`, form (a)**: the test is still written as it was — two constraints and the
equality between what they deduce. This is `sTest`, encoded. -/
def XStdA (X Y x y : α τ) (Γ : XSystem S α ι) : Prop :=
  XItem.ded X (fun _ : ι => Term.var x) ∈ Γ ∧
    XItem.ded Y (fun _ : ι => Term.var y) ∈ Γ ∧
    XItem.eq (fun _ : ι => Term.var x) (fun _ : ι => Term.var y) ∈ Γ ∧
    XTestOnly X Y x y Γ
      [XItem.ded X (fun _ : ι => Term.var x), XItem.ded Y (fun _ : ι => Term.var y),
        XItem.eq (fun _ : ι => Term.var x) (fun _ : ι => Term.var y)]

/-- **Form (b)**: `Constrain` has solved the test, so the two constraints ask for the same value
and `σ` records `y ↦ x`.

The **fourth** item is the rule's own: it also appends a normalisation condition on the value it
keeps — `XMainStep.constrain`'s target carries `XItem.norm u`, always — so what it leaves at the
test is the three items the thesis names *and* `norm (var x)`, which mentions `x`. Without listing
it `XTestOnly` fails there and the form is not reachable at all. The condition it asserts is a real
obligation on the witness `prop:syst_resolus`(2) builds, which moves `λ` at the test's first-order
variables: that is `xItemOk_retest`'s `hAnorm`, the new recipe's evaluation having to be in normal
form. -/
def XStdB (X Y x y : α τ) (Γ : XSystem S α ι) : Prop :=
  XItem.ded X (fun _ : ι => Term.var x) ∈ Γ ∧
    XItem.ded Y (fun _ : ι => Term.var x) ∈ Γ ∧
    XItem.solFo y (fun _ : ι => Term.var x) ∈ Γ ∧
    XItem.norm (fun _ : ι => Term.var x) ∈ Γ ∧
    XTestOnly X Y x y Γ
      [XItem.ded X (fun _ : ι => Term.var x), XItem.ded Y (fun _ : ι => Term.var x),
        XItem.solFo y (fun _ : ι => Term.var x), XItem.norm (fun _ : ι => Term.var x)]

/-- **Form (c)**: `Coalesce` has merged the two constraints as well, so one constraint is left and
`σ` records both `y ↦ x` and `Y* ↦ X*`. This is the form `prop:syst_resolus`(2) reads at its
resolved system. -/
def XStdC (X Y x y : α τ) (Γ : XSystem S α ι) : Prop :=
  XItem.ded X (fun _ : ι => Term.var x) ∈ Γ ∧
    XItem.solFo y (fun _ : ι => Term.var x) ∈ Γ ∧
    XItem.solSo Y (Term.var X) ∈ Γ ∧
    XItem.norm (fun _ : ι => Term.var x) ∈ Γ ∧
    XTestOnly X Y x y Γ
      [XItem.ded X (fun _ : ι => Term.var x), XItem.solFo y (fun _ : ι => Term.var x),
        XItem.solSo Y (Term.var X), XItem.norm (fun _ : ι => Term.var x)]

/-- **`def:step_inhand`'s `standard`**: one of the three forms, with the roles of `X*` and `Y*`
interchangeable at the last — "quitte à inverser les rôles de `X*` et de `Y*`".

The disjunction is read at **every** way the two pairs can be inverted, and that is forced: the two
swaps come apart, because `Constrain` takes an arbitrary mgu of `x ≟ y` and so may record `x ↦ y` as
well as `y ↦ x`, and `Coalesce` keeps whichever of the two constraints comes first, which the forms
do not fix. Reading only the two *correlated* inversions — as this definition first did — leaves a
disjunction not closed under the rules, and in particular missing the reading a derivation reaches
when `Constrain` orients the other way. So form (b) is read at both orientations and form (c) at all
four combinations.

Form (a) needs no inversion: its equality constraint is an item, `eq (var x) (var y)`, and the
reduction appends that one and no other. -/
def XStandard (X Y x y : α τ) (Γ : XSystem S α ι) : Prop :=
  XStdA X Y x y Γ ∨
    (XStdB X Y x y Γ ∨ XStdB X Y y x Γ) ∨
    (XStdC X Y x y Γ ∨ XStdC X Y y x Γ ∨ XStdC Y X x y Γ ∨ XStdC Y X y x Γ)

/-- **`def:step_inhand`'s arity condition**, which the three forms above leave out: the test's
constraints are of **maximal** arity, `ar(X*) = ar(Y*) = k₀` — every parameter of the system is
published before them (procedure.tex:541–556). It is read as a condition on a *position*, which is
how this development reads every arity (`Procedure/Arity.lean`): the number of parameters published
before the constraint is all of them.

It is kept beside the three forms rather than inside them for two reasons. It is the one clause of
`def:step_inhand` that is not about *which* items the test owns but about where they stand, so every
form reads it the same way; and form (c) has no constraint on `Y*` at all — `Coalesce` has replaced
it by the record `Y* ↦ X*` — so the condition has to be read only where a constraint is still there,
which is what `p ∈ xDed Γ` says.

The forward half spends it on the witness' recipe, which `def:solutions_sce`(i) asks to be legal
**at** the surviving constraint and not merely at the system (`xRecipe_at_of_dedLevel_eq`). -/
def XStdArity (X Y : α τ) (Γ : XSystem S α ι) : Prop :=
  ∀ p ∈ ({(⟨τ, X⟩ : Sigma α), ⟨τ, Y⟩} : Set (Sigma α)), p ∈ xDed Γ →
    dedLevel Γ p = nPars Γ

/-! ### Form (a) is chapter 3's `sTest`, encoded

`SEquivAt` asks whether appending `sTest x y` to the two systems leaves them with the same
solutions; the test's three items are exactly `def:step_inhand`'s form (a). So the S-equivalence
question chapter 3 poses is already a question about *standard* systems, and the encoding carries
that over with no work beyond the freshness the test's two variables are chosen with. -/

section OfCSystem

variable {W : ∀ υ : S.Srt, α υ → α υ}

/-- **The encoding of a system with the test appended is in form (a).** -/
theorem xStdA_ofCSystemW {Γ : CSystem S α ι} {x y : α τ}
    (hWx : (⟨τ, W τ x⟩ : Sigma α) ∉ xVars (ofCSystemW W Γ))
    (hWy : (⟨τ, W τ y⟩ : Sigma α) ∉ xVars (ofCSystemW W Γ))
    (hx : (⟨τ, x⟩ : Sigma α) ∉ xVars (ofCSystemW W Γ))
    (hy : (⟨τ, y⟩ : Sigma α) ∉ xVars (ofCSystemW W Γ)) :
    XStdA (W τ x) (W τ y) x y (ofCSystemW W (Γ ++ sTest x y)) := by
  have hdec : ofCSystemW W (Γ ++ sTest x y)
      = ofCSystemW W Γ ++ [XItem.ded (W τ x) (fun _ : ι => Term.var x),
          XItem.ded (W τ y) (fun _ : ι => Term.var y),
          XItem.eq (fun _ : ι => Term.var x) (fun _ : ι => Term.var y)] := by
    rw [ofCSystemW_append]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdec]; exact List.mem_append_right _ (by simp)
  · rw [hdec]; exact List.mem_append_right _ (by simp)
  · rw [hdec]; exact List.mem_append_right _ (by simp)
  · intro it hit hnot _ p hp
    rw [hdec] at hit
    rcases List.mem_append.mp hit with hc | hc
    · intro hmem
      have hvar : p ∈ xVars (ofCSystemW W Γ) := mem_xVars_of_mem_allVars hc hmem
      rcases hp with hp | hp | hp | hp
      · exact absurd (hp ▸ hvar) hWx
      · exact absurd (hp ▸ hvar) hWy
      · exact absurd (hp ▸ hvar) hx
      · exact absurd (hp ▸ hvar) hy
    · exact absurd hc hnot

/-- **And the arity condition holds there too**, for the reason the test is *appended*: the three
items it adds publish nothing, so every parameter of the question precedes both its constraints.
This is `XStdArity`'s base case, and the one place it is not inherited. -/
theorem xStdArity_ofCSystemW {Γ : CSystem S α ι} {x y : α τ}
    (hWx : (⟨τ, W τ x⟩ : Sigma α) ∉ xVars (ofCSystemW W Γ))
    (hWy : (⟨τ, W τ y⟩ : Sigma α) ∉ xVars (ofCSystemW W Γ))
    (hWxy : (⟨τ, W τ x⟩ : Sigma α) ≠ ⟨τ, W τ y⟩) :
    XStdArity (W τ x) (W τ y) (ofCSystemW W (Γ ++ sTest x y)) := by
  have hdec : ofCSystemW W (Γ ++ sTest x y)
      = ofCSystemW W Γ ++ [XItem.ded (W τ x) (fun _ : ι => Term.var x),
          XItem.ded (W τ y) (fun _ : ι => Term.var y),
          XItem.eq (fun _ : ι => Term.var x) (fun _ : ι => Term.var y)] := by
    rw [ofCSystemW_append]
    rfl
  have hnot : ∀ p : Sigma α, p ∉ xVars (ofCSystemW W Γ) → p ∉ xDed (ofCSystemW W Γ) :=
    fun p hp hc => hp (mem_xVars_of_mem_xIntro
      (xBound_subset_xIntro _ (xDed_subset_xBound _ hc)))
  have hpars : nPars (ofCSystemW W Γ ++ [XItem.ded (W τ x) (fun _ : ι => Term.var x),
        XItem.ded (W τ y) (fun _ : ι => Term.var y),
        XItem.eq (fun _ : ι => Term.var x) (fun _ : ι => Term.var y)])
      = nPars (ofCSystemW W Γ) := by
    rw [nPars_append]
    simp [nPars, XItem.par]
  intro p hp _
  rcases hp with rfl | hp
  · rw [hdec, hpars, dedLevel_append_ded (hnot _ hWx)]
  · rw [Set.mem_singleton_iff] at hp
    subst hp
    rw [hdec, hpars]
    have hsplit : ofCSystemW W Γ ++ [XItem.ded (W τ x) (fun _ : ι => Term.var x),
          XItem.ded (W τ y) (fun _ : ι => Term.var y),
          XItem.eq (fun _ : ι => Term.var x) (fun _ : ι => Term.var y)]
        = (ofCSystemW W Γ ++ [XItem.ded (W τ x) (fun _ : ι => Term.var x)])
          ++ XItem.ded (W τ y) (fun _ : ι => Term.var y)
            :: [XItem.eq (fun _ : ι => Term.var x) (fun _ : ι => Term.var y)] := by
      simp
    rw [hsplit, dedLevel_append_ded (A := ofCSystemW W Γ
      ++ [XItem.ded (W τ x) (fun _ : ι => Term.var x)]) ?_, nPars_append]
    · simp [nPars, XItem.par]
    · rw [xDed_append]
      refine fun hc => ?_
      rcases hc with hc | hc
      · exact hnot _ hWy hc
      · simp only [xDed, List.map_cons, List.map_nil, List.mem_singleton, XItem.dedVar,
          Option.some.injEq] at hc
        exact hWxy hc.symm

end OfCSystem

/-! ## Re-pointing the test pair

`prop:syst_resolus`(2) builds its witness by sending the test pair's two recipes somewhere new, and
form (c) is what pays for it: nothing but the one constraint `X* ▷? x` and the two records `y ↦ x`,
`Y* ↦ X*` mentions the four names, so the frame, the equations and every other item are untouched by
the move.

What the thesis' displayed witness leaves out is that the move has to carry the two **first-order**
variables along: `def:solutions_sce`(i) asks `X*λ ▷_{Φλ} xλ` *syntactically*, so putting a new
recipe at `X*` and leaving `xλ` where it was breaks the very constraint the form keeps. The repair
is below: the new value at `x` — and so at `y`, which the record ties to it — is a value `v` the
frame
**derives** the new recipe to, and in normal form. Taking `v` to be `A`'s own evaluation in the
frame is one choice, and then `xDed_xEval` supplies the derivation; but it is not the only one, and
not the useful one — a `Discard` equation's first side is derived to the value of the rule the step
retired, which is not what evaluating it in the remaining frame gives. So the value is a parameter
here, with the two conditions `def:solutions_sce`(i) and (iv) read at the one constraint form (c)
keeps.
-/

section Retest

variable {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The frame reads the assignment at the values of its own rules only.** -/
theorem xFrame_congr_lv {Γ : XSystem S α ι} {lv' : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (h : ∀ (υ : S.Srt) (w : α υ) (t : Val S α ι υ), XItem.know (Term.var w) t ∈ Γ →
      Val.isubst lv' t = Val.isubst lv t) :
    xFrame Γ lv' = xFrame Γ lv := by
  induction Γ with
  | nil => rfl
  | cons it rest ih =>
    have htl : ∀ (υ : S.Srt) (w : α υ) (t : Val S α ι υ), XItem.know (Term.var w) t ∈ rest →
        Val.isubst lv' t = Val.isubst lv t :=
      fun υ w t hmem => h υ w t (List.mem_cons_of_mem _ hmem)
    match it with
    | .know (.var w) t =>
      rw [xFrame_cons_know_var, xFrame_cons_know_var, ih htl, h _ w t (List.mem_cons_self ..)]
    | .know (.app f hf ts) t =>
      rw [xFrame_cons_of_frameVar_none rfl, xFrame_cons_of_frameVar_none rfl, ih htl]
    | .pub w => rw [xFrame_cons_of_frameVar_none rfl, xFrame_cons_of_frameVar_none rfl, ih htl]
    | .ded X t => rw [xFrame_cons_of_frameVar_none rfl, xFrame_cons_of_frameVar_none rfl, ih htl]
    | .eq u v => rw [xFrame_cons_of_frameVar_none rfl, xFrame_cons_of_frameVar_none rfl, ih htl]
    | .neq u v => rw [xFrame_cons_of_frameVar_none rfl, xFrame_cons_of_frameVar_none rfl, ih htl]
    | .eqn Zs M N =>
      rw [xFrame_cons_of_frameVar_none rfl, xFrame_cons_of_frameVar_none rfl, ih htl]
    | .norm t => rw [xFrame_cons_of_frameVar_none rfl, xFrame_cons_of_frameVar_none rfl, ih htl]
    | .solFo z t => rw [xFrame_cons_of_frameVar_none rfl, xFrame_cons_of_frameVar_none rfl, ih htl]
    | .solSo Z M => rw [xFrame_cons_of_frameVar_none rfl, xFrame_cons_of_frameVar_none rfl, ih htl]

variable {E R : Rules S α} {rc : Subst S α α}

/-- **The assignment `prop:syst_resolus`(2) re-points the test pair to**: both recipes take the new
recipe `A` — which form (c)'s record `Y* ↦ X*` demands of `λ`, `def:solutions_sce`'s `θ` being free
to differ there — and both values take a value `v` the frame derives `A` to. -/
noncomputable def retestRc (rc : Subst S α α) {τ : S.Srt} (X Y : α τ) (A : Term S α τ) :
    Subst S α α := updT (updT rc X A) Y A

/-- And the values it gives the two variables the pair deduces. -/
noncomputable def retestLv (lv : ∀ υ : S.Srt, α υ → Val S α ι υ) {τ : S.Srt} (x y : α τ)
    (v : Val S α ι τ) : ∀ υ : S.Srt, α υ → Val S α ι υ :=
  updSubst (updSubst lv x v) y v

variable {τ : S.Srt} {X Y x y : α τ} {A : Term S α τ} {Γ : XSystem S α ι}

@[simp] theorem retestRc_fst (hXY : (⟨τ, X⟩ : Sigma α) ≠ ⟨τ, Y⟩) :
    retestRc rc X Y A τ X = A := by
  rw [retestRc, updT_of_ne _ _ _ _ hXY, updT_self]

@[simp] theorem retestRc_snd : retestRc rc X Y A τ Y = A := by
  rw [retestRc, updT_self]

theorem retestRc_of_ne {υ : S.Srt} {Z : α υ} (hX : (⟨υ, Z⟩ : Sigma α) ≠ ⟨τ, X⟩)
    (hY : (⟨υ, Z⟩ : Sigma α) ≠ ⟨τ, Y⟩) : retestRc rc X Y A υ Z = rc υ Z := by
  rw [retestRc, updT_of_ne _ _ _ _ hY, updT_of_ne _ _ _ _ hX]

@[simp] theorem retestLv_fst {v : Val S α ι τ} (hxy : (⟨τ, x⟩ : Sigma α) ≠ ⟨τ, y⟩) :
    retestLv lv x y v τ x = v := by
  rw [retestLv, updSubst_of_ne _ _ _ _ hxy, updSubst_self]

@[simp] theorem retestLv_snd {v : Val S α ι τ} : retestLv lv x y v τ y = v := by
  rw [retestLv, updSubst_self]

theorem retestLv_of_ne {v : Val S α ι τ} {υ : S.Srt} {z : α υ}
    (hx : (⟨υ, z⟩ : Sigma α) ≠ ⟨τ, x⟩) (hy : (⟨υ, z⟩ : Sigma α) ≠ ⟨τ, y⟩) :
    retestLv lv x y v υ z = lv υ z := by
  rw [retestLv, updSubst_of_ne _ _ _ _ hy, updSubst_of_ne _ _ _ _ hx]

/-- **The move does not care which of the two names is read first**, both taking the same recipe. -/
theorem retestRc_comm : retestRc rc X Y A = retestRc rc Y X A := by
  funext υ z
  simp only [retestRc, updT]
  split_ifs <;> rfl

/-! ### What the move leaves alone -/

section Untouched

variable {v : Val S α ι τ}

/-- **An item form (c) does not name reads the assignment where the move does not act.** -/
theorem retest_agree_rc (hstd : XStdC X Y x y Γ) {it : XItem S α ι} (hit : it ∈ Γ)
    (hnot : it ∉ [XItem.ded X (fun _ : ι => Term.var x),
      XItem.solFo y (fun _ : ι => Term.var x), XItem.solSo Y (Term.var X),
      XItem.norm (fun _ : ι => Term.var x)])
    (hspent : ¬ XItem.IsTestSpent it)
    {p : Sigma α} (hp : p ∈ XItem.allVars it) :
    retestRc rc X Y A p.1 p.2 = rc p.1 p.2 := by
  refine retestRc_of_ne (fun hc => ?_) (fun hc => ?_)
  · exact hstd.2.2.2.2 it hit hnot hspent ⟨τ, X⟩ (by simp [xTestVars]) (hc ▸ hp)
  · exact hstd.2.2.2.2 it hit hnot hspent ⟨τ, Y⟩ (by simp [xTestVars]) (hc ▸ hp)

/-- **And the values likewise.** -/
theorem retest_agree_lv (hstd : XStdC X Y x y Γ) {it : XItem S α ι} (hit : it ∈ Γ)
    (hnot : it ∉ [XItem.ded X (fun _ : ι => Term.var x),
      XItem.solFo y (fun _ : ι => Term.var x), XItem.solSo Y (Term.var X),
      XItem.norm (fun _ : ι => Term.var x)])
    (hspent : ¬ XItem.IsTestSpent it)
    {p : Sigma α} (hp : p ∈ XItem.allVars it) :
    retestLv lv x y v p.1 p.2 = lv p.1 p.2 := by
  refine retestLv_of_ne (fun hc => ?_) (fun hc => ?_)
  · exact hstd.2.2.2.2 it hit hnot hspent ⟨τ, x⟩ (by simp [xTestVars]) (hc ▸ hp)
  · exact hstd.2.2.2.2 it hit hnot hspent ⟨τ, y⟩ (by simp [xTestVars]) (hc ▸ hp)

/-- **The frame is unmoved**: form (c) names no rule of `Φ`. -/
theorem xFrame_retest (hstd : XStdC X Y x y Γ) :
    xFrame Γ (retestLv lv x y v) = xFrame Γ lv := by
  refine xFrame_congr_lv fun υ w t hmem => isubst_congr_of_vars fun q hq => ?_
  refine retest_agree_lv (lv := lv) (v := v) hstd hmem (by simp) (by simp) ?_
  exact Or.inl (Or.inl hq)

/-- **And so are the facts.** -/
theorem xFacts_retest (hstd : XStdC X Y x y Γ) :
    xFacts (retestRc rc X Y A) (retestLv lv x y v) Γ = xFacts rc lv Γ := by
  refine xFacts_congr_know fun υ M t hmem => ⟨?_, ?_⟩
  · refine Term.subst_congr fun q hq => ?_
    exact retest_agree_rc (rc := rc) (A := A) hstd hmem (by simp) (by simp)
      (Or.inl (Or.inr (Finset.mem_coe.mpr hq)))
  · refine isubst_congr_of_vars fun q hq => ?_
    exact retest_agree_lv (lv := lv) (v := v) hstd hmem (by simp) (by simp)
      (Or.inl (Or.inl hq))

end Untouched

/-! ### And the move keeps the system satisfied -/

/-- **And it leaves the parameters alone**, the test pair's two names being constraints and not
parameters. -/
theorem rcOk_retest (hX : (⟨τ, X⟩ : Sigma α) ∉ xPars Γ) (hY : (⟨τ, Y⟩ : Sigma α) ∉ xPars Γ)
    (hrc : RcOk rc Γ) : RcOk (retestRc rc X Y A) Γ := by
  intro p hp
  rw [retestRc_of_ne (fun hc => hX (hc ▸ hp)) (fun hc => hY (hc ▸ hp))]
  exact hrc p hp

/-! ### `def:solutions_sce`(vi), where the two names part company

`λ` must send `X*` and `Y*` to the same recipe — form (c)'s record says so — while `θ` may send them
to any two recipes the equations of `Ψ` relate. That is the whole point of condition (vi), and it is
what `prop:syst_resolus`(2)'s witness turns on: `X*θ₁ = Mμθ₀` and `Y*θ₁ = Nμθ₀` for an
equation `∀β. M ⋈ N` of `Ψ`. -/

/-- The recipes `θ₁` the witness gives the test pair, which need not agree. -/
noncomputable def retestTh (θ : Subst S α α) {τ : S.Srt} (X Y : α τ) (A B : Term S α τ) :
    Subst S α α := updT (updT θ X A) Y B

variable {θ : Subst S α α} {B : Term S α τ}

@[simp] theorem retestTh_fst (hXY : (⟨τ, X⟩ : Sigma α) ≠ ⟨τ, Y⟩) :
    retestTh θ X Y A B τ X = A := by
  rw [retestTh, updT_of_ne _ _ _ _ hXY, updT_self]

@[simp] theorem retestTh_snd : retestTh θ X Y A B τ Y = B := by
  rw [retestTh, updT_self]

theorem retestTh_of_ne {υ : S.Srt} {Z : α υ} (hX : (⟨υ, Z⟩ : Sigma α) ≠ ⟨τ, X⟩)
    (hY : (⟨υ, Z⟩ : Sigma α) ≠ ⟨τ, Y⟩) : retestTh θ X Y A B υ Z = θ υ Z := by
  rw [retestTh, updT_of_ne _ _ _ _ hY, updT_of_ne _ _ _ _ hX]

/-- **The equations are unmoved**, form (c) naming none of them. -/
theorem xSubstSo_retest_eqn (hstd : XStdC X Y x y Γ) :
    ∀ it ∈ xSubstSo rc Γ, XItem.IsEqn it → it ∈ xSubstSo (retestRc rc X Y A) Γ := by
  intro it hit hEqn
  obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
  have hnot : jt ∉ [XItem.ded X (fun _ : ι => Term.var x),
      XItem.solFo y (fun _ : ι => Term.var x), XItem.solSo Y (Term.var X),
      XItem.norm (fun _ : ι => Term.var x)] := by
    cases jt <;> simp_all [XItem.substSo, XItem.IsEqn]
  have hspent : ¬ XItem.IsTestSpent jt := by
    cases jt <;> simp_all [XItem.substSo, XItem.IsEqn]
  have heq : XItem.substSo rc jt = XItem.substSo (retestRc rc X Y A) jt := by
    cases jt with
    | know M t =>
      rw [XItem.substSo, XItem.substSo, Term.subst_congr (σ := rc)
        (θ := retestRc rc X Y A) fun q hq =>
          (retest_agree_rc (rc := rc) (A := A) hstd hjt hnot hspent
            (Or.inl (Or.inr (Finset.mem_coe.mpr hq)))).symm]
    | eqn Zs M N =>
      rw [XItem.substSo, XItem.substSo,
        Term.subst_congr (σ := rc) (θ := retestRc rc X Y A) (t := M) fun q hq =>
          (retest_agree_rc (rc := rc) (A := A) hstd hjt hnot hspent
            (Or.inl (Or.inr (Or.inl (Finset.mem_coe.mpr hq))))).symm,
        Term.subst_congr (σ := rc) (θ := retestRc rc X Y A) (t := N) fun q hq =>
          (retest_agree_rc (rc := rc) (A := A) hstd hjt hnot hspent
            (Or.inl (Or.inr (Or.inr (Finset.mem_coe.mpr hq))))).symm]
    | solSo Z M =>
      rw [XItem.substSo, XItem.substSo, Term.subst_congr (σ := rc)
        (θ := retestRc rc X Y A) fun q hq =>
          (retest_agree_rc (rc := rc) (A := A) hstd hjt hnot hspent
            (Or.inl (Or.inr (Finset.mem_coe.mpr hq)))).symm]
    | _ => rfl
  rw [heq]
  exact List.mem_map_of_mem hjt

/-- **Condition (vi) survives the move**: at the test pair it is the equation the witness is built
from, and everywhere else it is the old link read through the unmoved equations. -/
theorem xLinked_retest (hstd : XStdC X Y x y Γ) (hXY : (⟨τ, X⟩ : Sigma α) ≠ ⟨τ, Y⟩)
    {V : Set (Sigma α)} (hlink : XLinked V θ rc Γ) {A₁ A₂ : Term S α τ}
    (hA₁ : XEqv (xSubstSo (retestRc rc X Y A) Γ) A₁ A)
    (hA₂ : XEqv (xSubstSo (retestRc rc X Y A) Γ) A₂ A) :
    XLinked V (retestTh θ X Y A₁ A₂) (retestRc rc X Y A) Γ := by
  intro p hp
  by_cases hX : p = (⟨τ, X⟩ : Sigma α)
  · subst hX
    rw [retestTh_fst hXY, retestRc_fst hXY]
    exact hA₁
  by_cases hY : p = (⟨τ, Y⟩ : Sigma α)
  · subst hY
    rw [retestTh_snd, retestRc_snd]
    exact hA₂
  · rw [retestTh_of_ne hX hY, retestRc_of_ne hX hY]
    exact (hlink p hp).mono_eqn (xSubstSo_retest_eqn hstd)

/-- **The witness' two recipes come from an equation of `Ψ`, closed off.** `XEqv.step` is exactly
the thesis' `Mμθ₀ ⋈_{Ψθ₀} Nμθ₀`: an equation may be instantiated at its own bound variables and
nowhere else, so closing `β` off with fresh public constants leaves the two sides related. -/
theorem xEqv_close_of_eqn (hstd : XStdC X Y x y Γ) {Zs : List (Sigma α)}
    {M N : Term S α τ} (hit : XItem.eqn Zs M N ∈ Γ) (μ : Subst S α α)
    (hμ : ∀ (ν : S.Srt) (z : α ν), (⟨ν, z⟩ : Sigma α) ∉ Zs → μ ν z = Term.var z)
    (A' : Term S α τ) :
    XEqv (xSubstSo (retestRc rc X Y A') Γ) ((N.subst rc).subst μ) ((M.subst rc).subst μ) := by
  have hnot : (XItem.eqn Zs M N : XItem S α ι) ∉
      [XItem.ded X (fun _ : ι => Term.var x), XItem.solFo y (fun _ : ι => Term.var x),
        XItem.solSo Y (Term.var X), XItem.norm (fun _ : ι => Term.var x)] := by simp
  have hM : M.subst (retestRc rc X Y A') = M.subst rc :=
    Term.subst_congr fun q hq => retest_agree_rc (rc := rc) (A := A') hstd hit hnot (by simp)
      (Or.inl (Or.inr (Or.inl (Finset.mem_coe.mpr hq))))
  have hN : N.subst (retestRc rc X Y A') = N.subst rc :=
    Term.subst_congr fun q hq => retest_agree_rc (rc := rc) (A := A') hstd hit hnot (by simp)
      (Or.inl (Or.inr (Or.inr (Finset.mem_coe.mpr hq))))
  rw [← hM, ← hN]
  exact (XEqv.step (List.mem_map_of_mem (f := XItem.substSo (retestRc rc X Y A')) hit)
    μ hμ).symm

section Keep

variable [Kinds S] {v : Val S α ι τ}

/-- **One item survives the move.** The four form (c) names are the only ones that need an argument:
the constraint `X* ▷? x` because its recipe and its value both change — and they change together,
the new value being the new recipe's evaluation, which is what `xDed_xEval` deduces and what the
thesis' witness omits — the two records because they tie the moved names to each other, and the
normalisation condition `Constrain` left behind because the new value has to meet it, which is
`hAnorm` and the one hypothesis on `A` that is not about deducing it. -/
theorem xItemOk_retest (hstd : XStdC X Y x y Γ)
    (hXY : (⟨τ, X⟩ : Sigma α) ≠ ⟨τ, Y⟩) (hxy : (⟨τ, x⟩ : Sigma α) ≠ ⟨τ, y⟩)
    (hAded : XDed (xFacts rc lv Γ) A v) (hAnorm : ∀ i : ι, Normal R (v i))
    {pre : XSystem S α ι} {it : XItem S α ι} (hit : it ∈ Γ)
    (hA : it = XItem.ded X (fun _ : ι => Term.var x) → XRecipe pre A)
    (h : XItemOk E R false rc lv Γ pre it) :
    XItemOk E R false (retestRc rc X Y A) (retestLv lv x y v) Γ pre it := by
  classical
  by_cases hnot : it ∈ [XItem.ded X (fun _ : ι => Term.var x),
      XItem.solFo y (fun _ : ι => Term.var x), XItem.solSo Y (Term.var X),
      XItem.norm (fun _ : ι => Term.var x)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hnot
    rcases hnot with rfl | rfl | rfl | rfl
    · refine ⟨?_, ?_⟩
      · rw [retestRc_fst hXY]
        exact hA rfl
      · rw [retestRc_fst hXY, xFacts_retest hstd, isubst_var, retestLv_fst hxy]
        exact hAded
    · change retestLv lv x y v τ y = Val.isubst (retestLv lv x y v) (fun _ : ι => Term.var x)
      rw [isubst_var, retestLv_fst hxy, retestLv_snd]
    · change retestRc rc X Y A τ Y = (Term.var X).subst (retestRc rc X Y A)
      rw [retestRc_snd, Term.subst_var, retestRc_fst hXY]
    · change ∀ i, Normal R (Val.isubst (retestLv lv x y v) (fun _ : ι => Term.var x) i)
      rw [isubst_var, retestLv_fst hxy]
      exact hAnorm
  by_cases hspent : XItem.IsTestSpent it
  · -- an item `Constrain` spent: an equality between a variable and itself, which
    -- every assignment settles, or a normalisation condition, which is `hAnorm`'s business
    cases it with
    | @eq υ u w =>
      obtain ⟨z, rfl, rfl⟩ := hspent
      exact Val.Eqv.refl _
    | @norm υ t =>
      obtain ⟨z, rfl⟩ := hspent
      change ∀ i, Normal R (Val.isubst (retestLv lv x y v) (fun _ : ι => Term.var z) i)
      rw [isubst_var]
      by_cases hzx : (⟨υ, z⟩ : Sigma α) = ⟨τ, x⟩
      · obtain rfl : υ = τ := congrArg Sigma.fst hzx
        obtain rfl : z = x := by simpa using hzx
        rw [retestLv_fst hxy]
        exact hAnorm
      · by_cases hzy : (⟨υ, z⟩ : Sigma α) = ⟨τ, y⟩
        · obtain rfl : υ = τ := congrArg Sigma.fst hzy
          obtain rfl : z = y := by simpa using hzy
          rw [retestLv_snd]
          exact hAnorm
        · rw [retestLv_of_ne hzx hzy]
          exact h
    | _ => exact absurd hspent (by simp)
  · have hlv : ∀ q ∈ XItem.allVars it, retestLv lv x y v q.1 q.2 = lv q.1 q.2 :=
      fun q hq => retest_agree_lv hstd hit hnot hspent hq
    have hrc : ∀ q ∈ XItem.allVars it, retestRc rc X Y A q.1 q.2 = rc q.1 q.2 :=
      fun q hq => retest_agree_rc hstd hit hnot hspent hq
    have hval : ∀ {υ : S.Srt} (t : Val S α ι υ), Val.vars t ⊆ XItem.valVars it →
        Val.isubst (retestLv lv x y v) t = Val.isubst lv t := fun t ht =>
      isubst_congr_of_vars fun q hq => hlv q (Or.inl (Or.inl (ht hq)))
    cases it with
    | pub w => exact trivial
    | know M t => exact trivial
    | eqn Zs M N => exact trivial
    | @ded υ Z t =>
      obtain ⟨hrecipe, hded⟩ := h
      refine ⟨?_, ?_⟩
      · rw [hrc ⟨υ, Z⟩ (Or.inr (rfl : XItem.bound (XItem.ded Z t) = some ⟨υ, Z⟩))]
        exact hrecipe
      · rw [hrc ⟨υ, Z⟩ (Or.inr (rfl : XItem.bound (XItem.ded Z t) = some ⟨υ, Z⟩)),
          xFacts_retest hstd, hval t (fun _ hq => hq)]
        exact hded
    | @eq υ u w =>
      change Val.Eqv E (Val.isubst (retestLv lv x y v) u) (Val.isubst (retestLv lv x y v) w)
      rw [hval u (fun _ hq => Or.inl hq), hval w (fun _ hq => Or.inr hq)]
      exact h
    | @neq υ u w =>
      change Val.Neqv E (Val.isubst (retestLv lv x y v) u) (Val.isubst (retestLv lv x y v) w)
      rw [hval u (fun _ hq => Or.inl hq), hval w (fun _ hq => Or.inr hq)]
      exact h
    | @norm υ t =>
      change ∀ i, Normal R (Val.isubst (retestLv lv x y v) t i)
      rw [hval t (fun _ hq => hq)]
      exact h
    | @solFo υ z t =>
      change retestLv lv x y v υ z = Val.isubst (retestLv lv x y v) t
      rw [hlv ⟨υ, z⟩ (Or.inr (rfl : XItem.bound (XItem.solFo z t) = some ⟨υ, z⟩)),
        hval t (fun _ hq => hq)]
      exact h
    | @solSo υ Z M =>
      change retestRc rc X Y A υ Z = M.subst (retestRc rc X Y A)
      rw [hrc ⟨υ, Z⟩ (Or.inr (rfl : XItem.bound (XItem.solSo Z M) = some ⟨υ, Z⟩)),
        Term.subst_congr (σ := retestRc rc X Y A) (θ := rc)
          fun q hq => hrc q (Or.inl (Or.inr (Finset.mem_coe.mpr hq)))]
      exact h

/-- **And so does the whole system** (the re-pointing, proved): at a system in form (c), an
assignment may send the test pair's two recipes to any legal recipe `A` and the two variables they
deduce to any normal value the frame derives `A` to, and it still satisfies every condition of
`def:solutions_sce`(i)–(v). This is the half of `prop:syst_resolus`(2)'s witness that is about `Σ`;
what makes it `θ₁`'s rather than `λ₁`'s is `XLinked`, `def:solutions_sce`(vi), which may send `Y*`
elsewhere. -/
theorem xSatBy_retest (hstd : XStdC X Y x y Γ)
    (hXY : (⟨τ, X⟩ : Sigma α) ≠ ⟨τ, Y⟩) (hxy : (⟨τ, x⟩ : Sigma α) ≠ ⟨τ, y⟩)
    (hAded : XDed (xFacts rc lv Γ) A v) (hAnorm : ∀ i : ι, Normal R (v i))
    (hA : ∀ Γ₁ Γ₂ : XSystem S α ι,
      Γ = Γ₁ ++ XItem.ded X (fun _ : ι => Term.var x) :: Γ₂ → XRecipe Γ₁ A)
    (hsat : XSatBy E R false rc lv Γ) :
    XSatBy E R false (retestRc rc X Y A) (retestLv lv x y v) Γ := by
  have key : ∀ Δ pre : XSystem S α ι, pre ++ Δ = Γ →
      XRunsFrom E R false rc lv Γ pre Δ →
      XRunsFrom E R false (retestRc rc X Y A) (retestLv lv x y v) Γ pre Δ := by
    intro Δ
    induction Δ with
    | nil => intro _ _ _; exact trivial
    | cons it rest ih =>
      intro pre hpre hrun
      have hit : it ∈ Γ := by
        rw [← hpre]
        exact List.mem_append_right _ (List.mem_cons_self ..)
      refine ⟨xItemOk_retest hstd hXY hxy hAded hAnorm hit (fun he => ?_) hrun.1,
        ih (pre ++ [it]) (by rw [List.append_assoc]; exact hpre) hrun.2⟩
      exact hA pre rest (by rw [← hpre, he])
  exact key Γ [] (List.nil_append Γ) hsat

/-- **`prop:syst_resolus`(2)'s witness, the half that concerns `Σ`** (the re-pointing, proved). At a
system in form (c) a solution may be re-pointed: its `λ` sends both names of the test pair to any
legal recipe `A` and both variables they deduce to any normal value the frame derives `A` to, and
its `θ` sends `X*` to `A` and `Y*` to any recipe the equations of `Ψ` relate to `A`. The thesis'
displayed witness moves the recipes and not the variables, which breaks 4.3(i) at the constraint
form (c) keeps; this is the corrected statement, and nothing but the three items form (c) names has
to be looked at to prove it. -/
theorem xSol_retest (hstd : XStdC X Y x y Γ)
    (hXY : (⟨τ, X⟩ : Sigma α) ≠ ⟨τ, Y⟩) (hxy : (⟨τ, x⟩ : Sigma α) ≠ ⟨τ, y⟩)
    (hXp : (⟨τ, X⟩ : Sigma α) ∉ xPars Γ) (hYp : (⟨τ, Y⟩ : Sigma α) ∉ xPars Γ)
    (hAded : XDed (xFacts rc lv Γ) A v) (hAnorm : ∀ i : ι, Normal R (v i))
    (hA : ∀ Γ₁ Γ₂ : XSystem S α ι,
      Γ = Γ₁ ++ XItem.ded X (fun _ : ι => Term.var x) :: Γ₂ → XRecipe Γ₁ A)
    (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    {V : Set (Sigma α)} (hlink : XLinked V θ rc Γ) {A₁ A₂ : Term S α τ}
    (hA₁ : XEqv (xSubstSo (retestRc rc X Y A) Γ) A₁ A)
    (hA₂ : XEqv (xSubstSo (retestRc rc X Y A) Γ) A₂ A) :
    XSol E R false V (retestTh θ X Y A₁ A₂) Γ :=
  ⟨retestRc rc X Y A, retestLv lv x y v, rcOk_retest hXp hYp hrc,
    xSatBy_retest hstd hXY hxy hAded hAnorm hA hsat, xLinked_retest hstd hXY hlink hA₁ hA₂⟩

/-- **`prop:syst_resolus`(2)'s witness, assembled**: from an equation of `Ψ` whose two sides the
witness is to separate, a solution of `Σ` whose `θ` sends the test pair to those two sides, closed
off.

The recipe the witness puts on the **`λ`** side is a parameter `A` of the statement and not the
equation's first side, because condition (vi) lets it be any recipe the equations relate to them and
the first side will not always do: `examples/handshake.txt` reports an equation whose first side has
a reducible value, and `Discard` can retire the rule of a parameter that side mentions. So what the
witness asks of `A` is one thing read three ways — the frame derives it **to some value**, that
value is normal, and `A` is legal where the surviving constraint stands — and `hAeq` is what ties it
to the equation. The value is a parameter too: the derivation a `Discard` step hands over ends at
the value of the rule it retired, not at what evaluating the recipe in the remaining frame gives.

What is left of the (2) ⇒ (1) half is the other system — that the inequality the criterion hands
over survives the closing (stability of `E` under replacement of free constants) and that `Σ'`'s own
test constraint then fails. -/
theorem xSol_retest_of_eqn (hstd : XStdC X Y x y Γ)
    (hXY : (⟨τ, X⟩ : Sigma α) ≠ ⟨τ, Y⟩) (hxy : (⟨τ, x⟩ : Sigma α) ≠ ⟨τ, y⟩)
    (hXp : (⟨τ, X⟩ : Sigma α) ∉ xPars Γ) (hYp : (⟨τ, Y⟩ : Sigma α) ∉ xPars Γ)
    (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    {V : Set (Sigma α)} (hlink : XLinked V θ rc Γ)
    {Zs : List (Sigma α)} {M N : Term S α τ} (hit : XItem.eqn Zs M N ∈ Γ)
    (μ : Subst S α α)
    (hμ : ∀ (ν : S.Srt) (z : α ν), (⟨ν, z⟩ : Sigma α) ∉ Zs → μ ν z = Term.var z)
    (hAded : XDed (xFacts rc lv Γ) A v) (hAnorm : ∀ i : ι, Normal R (v i))
    (hA : ∀ Γ₁ Γ₂ : XSystem S α ι,
      Γ = Γ₁ ++ XItem.ded X (fun _ : ι => Term.var x) :: Γ₂ → XRecipe Γ₁ A)
    (hAeq : XEqv (xSubstSo (retestRc rc X Y A) Γ) ((M.subst rc).subst μ) A) :
    XSol E R false V
      (retestTh θ X Y ((M.subst rc).subst μ) ((N.subst rc).subst μ)) Γ :=
  xSol_retest hstd hXY hxy hXp hYp hAded hAnorm hA hrc hsat hlink hAeq
    ((xEqv_close_of_eqn hstd hit μ hμ A).trans hAeq)

end Keep

/-! ### And the test fails at the other system

The thesis closes (2) ⇒ (1) by an argument that the values of `λ₁'` on `var¹(Σ') − {x',y'}` are
determined by `θ₁` outside the test pair, so that `Φ'λ₁' = Φ'λ₀'` and the test constraint reads the
same frame. In this encoding that step is **definitional**: chapter 3 *defines* the first-order
solution as a function of `θ` and the system (`Specification.fo`), and `Sol_append_sTest` already
states the appended test's condition over the frame of `Σ'` alone, which does not mention the
test's own variables. So what is left of the step is one application of that equivalence. -/

section Other

variable [Kinds S] {E : Rules S α} {τ : S.Srt}

/-- **A system with the test appended has no solution whose two recipes disagree in its frame.**
This is `prop:syst_resolus`(2)'s last step, and the thesis' determinacy argument for it is free
here. -/
theorem not_sol_sTest_of_neqv {Γ : CSystem S α ι} {x y : α τ} {θ : Subst S α α}
    (hxy : (⟨τ, x⟩ : Sigma α) ≠ ⟨τ, y⟩) (hx : (⟨τ, x⟩ : Sigma α) ∉ csBound Γ)
    (hne : ¬ Val.Eqv E (dsubst (fo θ Γ) (θ τ x)) (dsubst (fo θ Γ) (θ τ y))) :
    ¬ Sol E (Γ ++ sTest x y) θ :=
  fun hsol => hne ((Sol_append_sTest hxy hx).mp hsol).2.2.2


end Other

end Retest

end Standard

/-! ### Reading an extended assignment as chapter 3's

The criterion compares an extended system `Σ` with an *initial* one `Σ'`, and both must be read at
the same `θ`. The encoding names a constraint's second-order variable `W τ z` where chapter 3 names
it by the variable `z` the constraint deduces, so the translation is a renaming — together with
`def:solutions_sce`'s demand that the parameters keep themselves, which chapter 3 does not make
(`Procedure/Initial.lean`). This is the substitution `exists_xSatBy_small` already uses, named. -/

section Read

variable [DecidableEq (Sigma α)] {W : ∀ υ : S.Srt, α υ → α υ}

/-- **The chapter-3 reading of an extended assignment.** It **computes**: membership in `csPars` is
decidable (`decidableMemCsPars`), so a tool can evaluate an equation under the solution the
criterion compares it under rather than under the identity. -/
def csRead (W : ∀ υ : S.Srt, α υ → α υ) (Γ : CSystem S α ι)
    (rc : Subst S α α) : Subst S α α := fun υ z =>
  if (⟨υ, z⟩ : Sigma α) ∈ csPars Γ then Term.var z else rc υ (W υ z)

theorem csRead_of_not_mem {Γ : CSystem S α ι} {rc : Subst S α α} {υ : S.Srt} {z : α υ}
    (h : (⟨υ, z⟩ : Sigma α) ∉ csPars Γ) : csRead W Γ rc υ z = rc υ (W υ z) := by
  simp [csRead, h]

theorem csRead_of_mem {Γ : CSystem S α ι} {rc : Subst S α α} {υ : S.Srt} {z : α υ}
    (h : (⟨υ, z⟩ : Sigma α) ∈ csPars Γ) : csRead W Γ rc υ z = Term.var z := by
  simp [csRead, h]

/-- **The frame of the other system does not see the move.** The test pair's two names are the only
ones the witness changes, and the system `Σ'` the test is appended to asks a recipe for neither — so
its first-order solution, which is a function of the recipes it *does* ask for, is unmoved. This is
the thesis' determinacy step at `Σ'`, and `fo_congr` is all of it. -/
theorem fo_csRead_congr {Γ : CSystem S α ι} {rc rc' : Subst S α α}
    {τ : S.Srt} {x y : α τ}
    (hx : (⟨τ, x⟩ : Sigma α) ∉ csDed Γ) (hy : (⟨τ, y⟩ : Sigma α) ∉ csDed Γ)
    (h : ∀ (υ : S.Srt) (z : α υ), (⟨υ, z⟩ : Sigma α) ≠ ⟨τ, x⟩ →
      (⟨υ, z⟩ : Sigma α) ≠ ⟨τ, y⟩ → rc' υ (W υ z) = rc υ (W υ z)) :
    fo (ι := ι) (csRead W Γ rc') Γ = fo (csRead W Γ rc) Γ := by
  classical
  refine fo_congr fun υ z hz => ?_
  by_cases hpar : (⟨υ, z⟩ : Sigma α) ∈ csPars Γ
  · rw [csRead_of_mem hpar, csRead_of_mem hpar]
  · rw [csRead_of_not_mem hpar, csRead_of_not_mem hpar]
    exact h υ z (fun hc => hx (hc ▸ hz)) (fun hc => hy (hc ▸ hz))

/-- **And the witness' two recipes are what the test reads.** -/
theorem csRead_retestTh_fst {Γ : CSystem S α ι} {τ : S.Srt}
    {X Y x : α τ}
    {θ : Subst S α α} {A B : Term S α τ} (hW : W τ x = X)
    (hXY : (⟨τ, X⟩ : Sigma α) ≠ ⟨τ, Y⟩) (hx : (⟨τ, x⟩ : Sigma α) ∉ csPars Γ) :
    csRead W Γ (retestTh θ X Y A B) τ x = A := by
  rw [csRead_of_not_mem hx, hW, retestTh_fst hXY]

theorem csRead_retestTh_snd {Γ : CSystem S α ι} {τ : S.Srt}
    {X Y y : α τ}
    {θ : Subst S α α} {A B : Term S α τ} (hW : W τ y = Y)
    (hy : (⟨τ, y⟩ : Sigma α) ∉ csPars Γ) :
    csRead W Γ (retestTh θ X Y A B) τ y = B := by
  rw [csRead_of_not_mem hy, hW, retestTh_snd]

/-- **The witness moves the test pair and nothing else the frame of `Σ'` reads.** This is the
determinacy step of the thesis' proof, which the encoding makes a congruence: `fo` is a function of
`θ` and the system, so what has to be said is only that `θ₁` and `θ₀` agree away from the pair. -/
theorem retestTh_agree {τ : S.Srt} {X Y x y : α τ} {θ : Subst S α α}
    {A B : Term S α τ} (hWx : W τ x = X) (hWy : W τ y = Y)
    (hWinj : ∀ (υ : S.Srt) (z z' : α υ), W υ z = W υ z' → z = z') :
    ∀ (υ : S.Srt) (z : α υ), (⟨υ, z⟩ : Sigma α) ≠ ⟨τ, x⟩ → (⟨υ, z⟩ : Sigma α) ≠ ⟨τ, y⟩ →
      retestTh θ X Y A B υ (W υ z) = θ υ (W υ z) := by
  intro υ z hzx hzy
  refine retestTh_of_ne (fun hc => hzx ?_) (fun hc => hzy ?_)
  · obtain ⟨rfl, hz⟩ := Sigma.mk.injEq .. ▸ hc
    rw [Sigma.mk.injEq]
    exact ⟨rfl, heq_of_eq (hWinj _ _ _ (by rw [eq_of_heq hz, hWx]))⟩
  · obtain ⟨rfl, hz⟩ := Sigma.mk.injEq .. ▸ hc
    rw [Sigma.mk.injEq]
    exact ⟨rfl, heq_of_eq (hWinj _ _ _ (by rw [eq_of_heq hz, hWy]))⟩

end Read

/-! ## `prop:syst_resolus`(2)'s forward half

(2) ⇒ (1): a refuting equation of `Ψ` yields a solution of `Σ` that misses `Σ'`. Everything the
thesis' proof does is here — the witness at `Σ` (`xSol_retest_of_eqn`, with the test pair
re-pointed), the frame of `Σ'` not seeing the move (`fo_csRead_congr`, the determinacy step made
definitional) and the test constraint failing (`not_sol_sTest_of_neqv`) — and what is left outside
is the refutation's own passage from the open equation to the closed one, which is
`dsubst_subst_comm_of_closing` composed with `not_conv_subst_of_replaceConsts`, and a coercion when
the equation is of another sort. -/

section Closing

variable [DecidableEq (Sigma α)] {E : Rules S α}

/-- **The criterion's refutation passes from the open equation to the closed one.** The closing
commutes with the frame (`dsubst_subst_comm_of_closing`) and `=ᴱ` is stable under replacing the
constants it introduces (`conv_replaceConsts`), so an equality after closing replaces back to one
before it. The two `hback` hypotheses say that the replacement undoes the closing on the two values,
which is what the constants being *fresh* means. -/
theorem not_eqv_subst_of_closing [∀ υ : S.Srt, Infinite (α υ)]
    {c : ∀ f : S.Op, Option (Term S α (S.resSort f))}
    (hfree : ∀ f, Replaced c f → FreeSem E f) {Zs : List (Sigma α)} {μ : Subst S α α}
    (hμ : ∀ p : Sigma α, p ∉ Zs → μ p.1 p.2 = Term.var p.2)
    (hclosed : ∀ p ∈ Zs, (μ p.1 p.2).varFinset = ∅)
    {ρ : ∀ υ : S.Srt, α υ → Val S α ι υ}
    (hρ : ∀ p ∈ Zs, ρ p.1 p.2 = fun _ : ι => Term.var p.2)
    (hav : ∀ (υ : S.Srt) (z : α υ), (⟨υ, z⟩ : Sigma α) ∉ Zs →
      ∀ i : ι, ∀ p ∈ (ρ υ z i).varFinset, p ∉ Zs)
    {υ₀ : S.Srt} {M₀ N₀ : Term S α υ₀}
    (hback : ∀ i : ι, replaceConsts c ((dsubst ρ M₀ i).subst μ) = dsubst ρ M₀ i)
    (hback' : ∀ i : ι, replaceConsts c ((dsubst ρ N₀ i).subst μ) = dsubst ρ N₀ i)
    (hne : ¬ Val.Eqv E (dsubst ρ M₀) (dsubst ρ N₀)) :
    ¬ Val.Eqv E (dsubst ρ (M₀.subst μ)) (dsubst ρ (N₀.subst μ)) := by
  rw [dsubst_subst_comm_of_closing hμ hclosed hρ hav,
    dsubst_subst_comm_of_closing hμ hclosed hρ hav]
  intro hc
  refine hne fun i => ?_
  have h := conv_replaceConsts hfree (hc i)
  rwa [hback i, hback' i] at h

/-- **A normal value stays normal when the equation's binders are closed off.** The closing replaces
variables by public constants no rule mentions, and that keeps a term normal (`normal_subst`); it
commutes with the frame (`dsubst_subst_comm_of_closing`). So the obligation on the witness — the
recipe it re-points the test pair to has its evaluation in `R`-normal form — can be read at the
**open** equation, which is where it is decidable. -/
theorem norm_dsubst_subst_of_closing {R : Rules S α}
    {g : ∀ f : S.Op, Option (Term S α (S.resSort f))}
    (harity : ∀ f, Replaced g f → S.arity f = 0)
    (hR : ∀ p ∈ R, ¬ OccursAny (Replaced g) p.lhs ∧ ¬ OccursAny (Replaced g) p.rhs)
    {Zs : List (Sigma α)} {μ : Subst S α α}
    (hμ : ∀ p : Sigma α, p ∉ Zs → μ p.1 p.2 = Term.var p.2)
    (hclosed : ∀ p ∈ Zs, (μ p.1 p.2).varFinset = ∅)
    {ρ : ∀ υ : S.Srt, α υ → Val S α ι υ}
    (hρ : ∀ p ∈ Zs, ρ p.1 p.2 = fun _ : ι => Term.var p.2)
    (hav : ∀ (υ : S.Srt) (z : α υ), (⟨υ, z⟩ : Sigma α) ∉ Zs →
      ∀ i : ι, ∀ p ∈ (ρ υ z i).varFinset, p ∉ Zs)
    {υ₀ : S.Srt} {M₀ : Term S α υ₀}
    (hback : ∀ i : ι, replaceConsts g ((dsubst ρ M₀ i).subst μ) = dsubst ρ M₀ i)
    (hnorm : ∀ i : ι, Normal R (dsubst ρ M₀ i)) :
    ∀ i : ι, Normal R (dsubst ρ (M₀.subst μ) i) := by
  intro i
  rw [dsubst_subst_comm_of_closing hμ hclosed hρ hav]
  exact normal_subst harity hR (hnorm i) (hback i)

end Closing

section Legality

variable [Kinds S] [DecidableEq (Sigma α)]

/-! ### And the recipe's legality

`hA` asks the witness' recipe to be legal **where the test's surviving constraint stands**: a public
term over the parameters published *before* that constraint, which is the thesis' maximal-arity
condition `ar(X*) = ar(Y*) = k₀` read positionally. It splits into two, and the second is the whole
of what is positional.

`XRecipe` is `PubTerm` plus "the variables are parameters of the prefix", and that is the thesis'
`maxpar(A) ≤ ar(X*)` — `subset_xPars_iff_maxpar_le` says the two readings agree. So a recipe of the
*whole* system is a recipe at the position as soon as the constraint's arity is **maximal**, which
is `XStdArity`, `def:step_inhand`'s own clause. That is `xRecipe_at_of_dedLevel_eq`, and it is all
that is needed from the arity reading.

And `XStdArity` is an invariant: it holds at the system the question is asked of, the test being
appended **last** (`xStdArity_ofCSystemW`), and it travels along a standard derivation
(`XStdArity.stdStar`, `xStdArity_of_stdStar_ofCSystemW`) — no rule changes the number of parameters
and none moves a surviving constraint. So the forward half asks for `XRecipe Γ A` and nothing
positional.
-/

/-- **The arity reading of the same condition**, which is the one §4.3's machinery computes: the
constraint has **maximal** arity, `ar(X*) = k₀`. `subset_xPars_iff_maxpar_le` says that being
covered by a prefix *is* `maxpar(A) ≤ nPars(prefix)`, `dedLevel_append_ded` says that number is the
constraint's own arity, and `parLevel_le_nPars` bounds `maxpar Γ A` by `nPars Γ` for nothing — so a
recipe of the whole system is a recipe at the constraint as soon as the arity is maximal. That is
the form the invariant is proved in, `nPars` and `dedLevel` being what §4.3 computes rule by
rule. -/
theorem xRecipe_at_of_dedLevel_eq {Γ : XSystem S α ι} {τ : S.Srt} {Z : α τ}
    {t : Val S α ι τ} (hwf : XSysWF Γ) (hmax : dedLevel Γ (⟨τ, Z⟩ : Sigma α) = nPars Γ)
    {υ : S.Srt} {A : Term S α υ} (hA : XRecipe Γ A) :
    ∀ Γ₁ Γ₂ : XSystem S α ι, Γ = Γ₁ ++ XItem.ded Z t :: Γ₂ → XRecipe Γ₁ A := by
  intro Γ₁ Γ₂ hsplit
  subst hsplit
  obtain ⟨hZ, -⟩ := not_mem_xDed_of_dedVar (it := XItem.ded Z t) hwf rfl
  rw [dedLevel_append_ded hZ] at hmax
  refine ⟨hA.1, (subset_xPars_iff_maxpar_le (Γ₂ := XItem.ded Z t :: Γ₂) hA.2).mpr ?_⟩
  rw [hmax, maxpar]
  exact Finset.sup_le fun q _ => parLevel_le_nPars _ q

end Legality

section Forward

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {W : ∀ υ : S.Srt, α υ → α υ}

/-- **The test constraint then fails at `Σ'`.** The two recipes the witness gives the test pair are
what `Σ'` reads at `x` and `y`, the move not touching the frame it reads them in
(`retestTh_agree`), and the refuting equation says they differ there. -/
theorem not_sol_sTest_retest {Γ₂ : CSystem S α ι} {τ : S.Srt} {X Y x y : α τ}
    {θ : Subst S α α} {A B : Term S α τ}
    (hXY : (⟨τ, X⟩ : Sigma α) ≠ ⟨τ, Y⟩) (hxy : (⟨τ, x⟩ : Sigma α) ≠ ⟨τ, y⟩)
    (hWx : W τ x = X) (hWy : W τ y = Y)
    (hWinj : ∀ (υ : S.Srt) (z z' : α υ), W υ z = W υ z' → z = z')
    (hxpar : (⟨τ, x⟩ : Sigma α) ∉ csPars Γ₂) (hypar : (⟨τ, y⟩ : Sigma α) ∉ csPars Γ₂)
    (hxded : (⟨τ, x⟩ : Sigma α) ∉ csDed Γ₂) (hyded : (⟨τ, y⟩ : Sigma α) ∉ csDed Γ₂)
    (hxb : (⟨τ, x⟩ : Sigma α) ∉ csBound Γ₂)
    (hne : ¬ Val.Eqv E (dsubst (fo (csRead W Γ₂ θ) Γ₂) A)
      (dsubst (fo (csRead W Γ₂ θ) Γ₂) B)) :
    ¬ Sol E (Γ₂ ++ sTest x y) (csRead W Γ₂ (retestTh θ X Y A B)) := by
  refine not_sol_sTest_of_neqv hxy hxb ?_
  rw [csRead_retestTh_fst hWx hXY hxpar, csRead_retestTh_snd hWy hypar,
    fo_csRead_congr (W := W) hxded hyded (retestTh_agree hWx hWy hWinj)]
  exact hne

/-- **The same, with the pair read the other way round.** The two readings of form (c) that invert
`X*` and `Y*` give the witness the other way round, so the name `W` sends `x` to is where the
*second* recipe lands, and the refutation is read at the same two sides. -/
theorem not_sol_sTest_retest' {Γ₂ : CSystem S α ι} {τ : S.Srt} {X Y x y : α τ}
    {θ : Subst S α α} {A B : Term S α τ}
    (hXY : (⟨τ, X⟩ : Sigma α) ≠ ⟨τ, Y⟩) (hxy : (⟨τ, x⟩ : Sigma α) ≠ ⟨τ, y⟩)
    (hWx : W τ x = X) (hWy : W τ y = Y)
    (hWinj : ∀ (υ : S.Srt) (z z' : α υ), W υ z = W υ z' → z = z')
    (hxpar : (⟨τ, x⟩ : Sigma α) ∉ csPars Γ₂) (hypar : (⟨τ, y⟩ : Sigma α) ∉ csPars Γ₂)
    (hxded : (⟨τ, x⟩ : Sigma α) ∉ csDed Γ₂) (hyded : (⟨τ, y⟩ : Sigma α) ∉ csDed Γ₂)
    (hxb : (⟨τ, x⟩ : Sigma α) ∉ csBound Γ₂)
    (hne : ¬ Val.Eqv E (dsubst (fo (csRead W Γ₂ θ) Γ₂) A)
      (dsubst (fo (csRead W Γ₂ θ) Γ₂) B)) :
    ¬ Sol E (Γ₂ ++ sTest x y) (csRead W Γ₂ (retestTh θ Y X B A)) := by
  refine not_sol_sTest_of_neqv hxy hxb ?_
  rw [csRead_retestTh_snd (X := Y) (Y := X) hWx hxpar,
    csRead_retestTh_fst (X := Y) (Y := X) hWy hXY.symm hypar,
    fo_csRead_congr (W := W) hxded hyded
      fun υ z hzx hzy => retestTh_agree (X := Y) (Y := X) (x := y) (y := x) hWy hWx hWinj
        υ z hzy hzx]
  exact hne

/-- **The witness is still a solution of the system the test pair is fresh for.** The move touches
only the two names of the pair, and no constraint of `Σ₀` asks a recipe for either, so `Sol_congr`
carries a solution across it. -/
theorem sol_csRead_retestTh {Γ : CSystem S α ι} {τ : S.Srt} {X Y x y : α τ}
    {θ : Subst S α α} {A B : Term S α τ} (hWx : W τ x = X) (hWy : W τ y = Y)
    (hWinj : ∀ (υ : S.Srt) (z z' : α υ), W υ z = W υ z' → z = z')
    (hxded : (⟨τ, x⟩ : Sigma α) ∉ csDed Γ) (hyded : (⟨τ, y⟩ : Sigma α) ∉ csDed Γ) :
    Sol E Γ (csRead W Γ (retestTh θ X Y A B)) ↔ Sol E Γ (csRead W Γ θ) := by
  classical
  refine Sol_congr fun υ z hz => ?_
  by_cases hpar : (⟨υ, z⟩ : Sigma α) ∈ csPars Γ
  · rw [csRead_of_mem hpar, csRead_of_mem hpar]
  · rw [csRead_of_not_mem hpar, csRead_of_not_mem hpar]
    exact retestTh_agree hWx hWy hWinj υ z (fun hc => hxded (hc ▸ hz)) (fun hc => hyded (hc ▸ hz))

/-- **`prop:syst_resolus`(2)'s witness, at the *initial* system.** The thesis builds `θ₁` as a
solution of `Σ₀` and not of `Σ` — its remark after the proposition says why no witness exists at `Σ`
in general — and at an initial system the three things the test pair asks are all the witness owes:
the system minus the pair is unmoved (`sol_csRead_retestTh`), the two recipes are legal, and their
values in `Φ₀λ⁰` agree, which is hypothesis (b), the `Φ₀`-correctness of the equations of `Ψ`
(`XPhiOk`). No normalisation condition stands at an initial system — `𝒩` is empty — so nothing is
asked of the value a recipe computes beyond that equality. -/
theorem sol_sTest_retest {Γ₁ : CSystem S α ι} {τ : S.Srt} {X Y x y : α τ}
    {θ : Subst S α α} {A B : Term S α τ}
    (hXY : (⟨τ, X⟩ : Sigma α) ≠ ⟨τ, Y⟩) (hxy : (⟨τ, x⟩ : Sigma α) ≠ ⟨τ, y⟩)
    (hWx : W τ x = X) (hWy : W τ y = Y)
    (hWinj : ∀ (υ : S.Srt) (z z' : α υ), W υ z = W υ z' → z = z')
    (hxpar : (⟨τ, x⟩ : Sigma α) ∉ csPars Γ₁) (hypar : (⟨τ, y⟩ : Sigma α) ∉ csPars Γ₁)
    (hxded : (⟨τ, x⟩ : Sigma α) ∉ csDed Γ₁) (hyded : (⟨τ, y⟩ : Sigma α) ∉ csDed Γ₁)
    (hxb : (⟨τ, x⟩ : Sigma α) ∉ csBound Γ₁)
    (hsol : Sol E Γ₁ (csRead W Γ₁ θ)) (hA : Recipe Γ₁ A) (hB : Recipe Γ₁ B)
    (heq : Val.Eqv E (dsubst (fo (csRead W Γ₁ θ) Γ₁) A)
      (dsubst (fo (csRead W Γ₁ θ) Γ₁) B)) :
    Sol E (Γ₁ ++ sTest x y) (csRead W Γ₁ (retestTh θ X Y A B)) := by
  refine (Sol_append_sTest hxy hxb).mpr
    ⟨(sol_csRead_retestTh hWx hWy hWinj hxded hyded).mpr hsol, ?_, ?_, ?_⟩
  · rw [csRead_retestTh_fst hWx hXY hxpar]; exact hA
  · rw [csRead_retestTh_snd hWy hypar]; exact hB
  · rw [csRead_retestTh_fst hWx hXY hxpar, csRead_retestTh_snd hWy hypar,
      fo_csRead_congr (W := W) hxded hyded (retestTh_agree hWx hWy hWinj)]
    exact heq

omit [Kinds S] in
/-- Chapter 3's reading of an assignment depends on the system only through its parameters. -/
theorem csRead_congr {Γ Γ' : CSystem S α ι} {rc : Subst S α α} (h : csPars Γ = csPars Γ') :
    csRead W Γ rc = csRead W Γ' rc := by
  classical
  funext υ z
  by_cases hpar : (⟨υ, z⟩ : Sigma α) ∈ csPars Γ
  · rw [csRead_of_mem hpar, csRead_of_mem (h ▸ hpar)]
  · rw [csRead_of_not_mem hpar, csRead_of_not_mem (h ▸ hpar)]

/-- **`prop:syst_resolus`(2)'s forward half, as the chapter states it.** The witness is a solution
of the **initial** system `Σ₀` and not, in general, of the resolved `Σ` the equation was read at —
the thesis' remark after the proposition gives the `dec(w₁,w₂) ⋈ w₃` example of an equation whose
sides compute a reducible value, which no solution of `Σ` may take at a test pair that `𝒩` asks to
be normal. So the two systems the statement compares are `Σ₀` and `Σ'`, and what it asks of the
equation's two closed sides is only what the thesis' hypotheses give: they are legal recipes of
`Σ₀`, they agree in `Φ₀λ⁰` — hypothesis (b), the `Φ₀`-correctness of `Ψ` (`XPhiOk`) — and they
differ in `Φ'λ₀'`, which is the criterion. Nothing is asked of the value either side computes. -/
theorem exists_sol_not_sol_of_eqn {Γ₁ Γ₂ : CSystem S α ι} {τ : S.Srt} {X Y x y : α τ}
    {θ : Subst S α α} {A B : Term S α τ}
    (hXY : (⟨τ, X⟩ : Sigma α) ≠ ⟨τ, Y⟩) (hxy : (⟨τ, x⟩ : Sigma α) ≠ ⟨τ, y⟩)
    (hWx : W τ x = X) (hWy : W τ y = Y)
    (hWinj : ∀ (υ : S.Srt) (z z' : α υ), W υ z = W υ z' → z = z')
    (hpars : csPars Γ₁ = csPars Γ₂)
    (hxpar : (⟨τ, x⟩ : Sigma α) ∉ csPars Γ₁) (hypar : (⟨τ, y⟩ : Sigma α) ∉ csPars Γ₁)
    (hxded : (⟨τ, x⟩ : Sigma α) ∉ csDed Γ₁) (hyded : (⟨τ, y⟩ : Sigma α) ∉ csDed Γ₁)
    (hxb : (⟨τ, x⟩ : Sigma α) ∉ csBound Γ₁)
    (hxded₂ : (⟨τ, x⟩ : Sigma α) ∉ csDed Γ₂) (hyded₂ : (⟨τ, y⟩ : Sigma α) ∉ csDed Γ₂)
    (hxb₂ : (⟨τ, x⟩ : Sigma α) ∉ csBound Γ₂)
    (hsol : Sol E Γ₁ (csRead W Γ₁ θ)) (hA : Recipe Γ₁ A) (hB : Recipe Γ₁ B)
    (heq : Val.Eqv E (dsubst (fo (csRead W Γ₁ θ) Γ₁) A)
      (dsubst (fo (csRead W Γ₁ θ) Γ₁) B))
    (hne : ¬ Val.Eqv E (dsubst (fo (csRead W Γ₂ θ) Γ₂) A)
      (dsubst (fo (csRead W Γ₂ θ) Γ₂) B)) :
    ∃ θ' : Subst S α α, Sol E (Γ₁ ++ sTest x y) θ' ∧ ¬ Sol E (Γ₂ ++ sTest x y) θ' := by
  refine ⟨csRead W Γ₁ (retestTh θ X Y A B),
    sol_sTest_retest hXY hxy hWx hWy hWinj hxpar hypar hxded hyded hxb hsol hA hB heq, ?_⟩
  rw [csRead_congr (W := W) hpars]
  exact not_sol_sTest_retest hXY hxy hWx hWy hWinj (hpars ▸ hxpar) (hpars ▸ hypar)
    hxded₂ hyded₂ hxb₂ hne

/-- **And at an equation of another sort, which is the one place condition `(*)` is spent.** The
test pair has a single sort and `Ψ`'s equations are sorted, so an equation of another sort has to be
carried over: §4.6's convention provides a free public `h_υ : υ → τ*₀` for every other sort and
remarks that these symbols "play no part in the procedure but only in the proof" — this is that
place. The congruence takes the equality in `Φ₀λ⁰` across (`conv_congr`) and the symbol's
**freeness** brings the inequality back (`conv_args_of_conv_app`, `cor:symb_libre1`), the pair's
sort not being degenerate. Stated at the symbol's whole argument tuple, the unary `h_υ`
being the case where the tuple is the equation's two sides alone. -/
theorem exists_sol_not_sol_of_eqn_app [∀ υ : S.Srt, Infinite (α υ)]
    {Γ₁ Γ₂ : CSystem S α ι} {τ : S.Srt} {X Y x y : α τ}
    {θ : Subst S α α} {h : S.Op} (hres : S.resSort h = τ) (hpub : Kinds.Pub h)
    (hfree : FreeSem E h) (hnd : ¬ Degenerate E τ)
    {ts us : (i : Fin (S.arity h)) → Term S α (S.argSort h i)} (i₀ : Fin (S.arity h))
    (hXY : (⟨τ, X⟩ : Sigma α) ≠ ⟨τ, Y⟩) (hxy : (⟨τ, x⟩ : Sigma α) ≠ ⟨τ, y⟩)
    (hWx : W τ x = X) (hWy : W τ y = Y)
    (hWinj : ∀ (υ : S.Srt) (z z' : α υ), W υ z = W υ z' → z = z')
    (hpars : csPars Γ₁ = csPars Γ₂)
    (hxpar : (⟨τ, x⟩ : Sigma α) ∉ csPars Γ₁) (hypar : (⟨τ, y⟩ : Sigma α) ∉ csPars Γ₁)
    (hxded : (⟨τ, x⟩ : Sigma α) ∉ csDed Γ₁) (hyded : (⟨τ, y⟩ : Sigma α) ∉ csDed Γ₁)
    (hxb : (⟨τ, x⟩ : Sigma α) ∉ csBound Γ₁)
    (hxded₂ : (⟨τ, x⟩ : Sigma α) ∉ csDed Γ₂) (hyded₂ : (⟨τ, y⟩ : Sigma α) ∉ csDed Γ₂)
    (hxb₂ : (⟨τ, x⟩ : Sigma α) ∉ csBound Γ₂)
    (hsol : Sol E Γ₁ (csRead W Γ₁ θ))
    (hts : ∀ i, Recipe Γ₁ (ts i)) (hus : ∀ i, Recipe Γ₁ (us i))
    (heq : ∀ i, Val.Eqv E (dsubst (fo (csRead W Γ₁ θ) Γ₁) (ts i))
      (dsubst (fo (csRead W Γ₁ θ) Γ₁) (us i)))
    (hne : ¬ Val.Eqv E (dsubst (fo (csRead W Γ₂ θ) Γ₂) (ts i₀))
      (dsubst (fo (csRead W Γ₂ θ) Γ₂) (us i₀))) :
    ∃ θ' : Subst S α α, Sol E (Γ₁ ++ sTest x y) θ' ∧ ¬ Sol E (Γ₂ ++ sTest x y) θ' := by
  subst hres
  have hrec : ∀ vs : (i : Fin (S.arity h)) → Term S α (S.argSort h i),
      (∀ i, Recipe Γ₁ (vs i)) → Recipe Γ₁ (Term.app h rfl vs) := by
    refine fun vs hvs => ⟨fun f hf => ?_, fun p hp => ?_⟩
    · rcases hf.app_inv with rfl | ⟨i, hi⟩
      · exact hpub
      · exact (hvs i).1 f hi
    · rw [Finset.mem_coe, Term.varFinset_app, Finset.mem_biUnion] at hp
      obtain ⟨i, -, hi⟩ := hp
      exact (hvs i).2 (Finset.mem_coe.mpr hi)
  refine exists_sol_not_sol_of_eqn (A := Term.app h rfl ts) (B := Term.app h rfl us)
    hXY hxy hWx hWy hWinj hpars hxpar hypar hxded hyded hxb hxded₂ hyded₂ hxb₂ hsol
    (hrec ts hts) (hrec us hus) (fun j => ?_) (fun hc => hne fun j => ?_)
  · rw [dsubst_app, dsubst_app]; exact conv_congr fun i => heq i j
  · have hcj := hc j
    rw [dsubst_app, dsubst_app] at hcj
    exact conv_args_of_conv_app hfree hnd hcj i₀

/-! ### The same witness at the *initial* system, in the extended reading

`prop:resume`(2) asks the non-inclusion witness to be a **weak** solution of `Σ₁`, and the witness
is the canonical solution re-pointed at the test pair. At an initial system that move is cheaper
than at a resolved one in three ways: the pair is two separate constraints and the encoding names
each by its own variable (`ofItem (ded x) = [ded x (var x)]`), so two names move and not four; `𝒩`
is empty, so nothing is asked of the values the two recipes take (finding 169); and every parameter
has a rule (`xFrameDom_ofCSystem`), so the frame derives the recipes by `xDed_xEval` rather than by
hypothesis (finding 151).
-/

section InitialRetest

variable {weak : Bool} {rc : Subst S α α} {lv : ∀ υ : S.Srt, α υ → Val S α ι υ}

/-- **The witness' values at the test pair**, which at an initial system are two and not one: the
test constraint is still `x =? y`, so the two sides may take different values. -/
noncomputable def retestLvPair (lv : ∀ υ : S.Srt, α υ → Val S α ι υ) {τ : S.Srt} (x y : α τ)
    (u v : Val S α ι τ) : ∀ υ : S.Srt, α υ → Val S α ι υ :=
  updSubst (updSubst lv x u) y v

variable {τ : S.Srt} {x y : α τ} {u v : Val S α ι τ} {A B : Term S α τ}

omit [Kinds S] in
@[simp] theorem retestLvPair_fst (hxy : (⟨τ, x⟩ : Sigma α) ≠ ⟨τ, y⟩) :
    retestLvPair lv x y u v τ x = u := by
  rw [retestLvPair, updSubst_of_ne _ _ _ _ hxy, updSubst_self]

omit [Kinds S] in
@[simp] theorem retestLvPair_snd : retestLvPair lv x y u v τ y = v := by
  rw [retestLvPair, updSubst_self]

omit [Kinds S] in
theorem retestLvPair_of_ne {υ : S.Srt} {z : α υ} (hx : (⟨υ, z⟩ : Sigma α) ≠ ⟨τ, x⟩)
    (hy : (⟨υ, z⟩ : Sigma α) ≠ ⟨τ, y⟩) : retestLvPair lv x y u v υ z = lv υ z := by
  rw [retestLvPair, updSubst_of_ne _ _ _ _ hy, updSubst_of_ne _ _ _ _ hx]

omit [Kinds S] in
/-- Away from the pair the witness assigns what the solution it came from assigns. -/
theorem isubst_retestLvPair {υ : S.Srt} {t : Val S α ι υ} (hx : (⟨τ, x⟩ : Sigma α) ∉ Val.vars t)
    (hy : (⟨τ, y⟩ : Sigma α) ∉ Val.vars t) :
    Val.isubst (retestLvPair lv x y u v) t = Val.isubst lv t :=
  isubst_congr_of_vars fun _ hq =>
    retestLvPair_of_ne (fun hc => hx (hc ▸ hq)) (fun hc => hy (hc ▸ hq))

omit [Kinds S] in
/-- And its recipes are the old ones away from the pair's two names. -/
theorem subst_retestTh {υ : S.Srt} {M : Term S α υ}
    (hx : (⟨τ, x⟩ : Sigma α) ∉ M.varFinset) (hy : (⟨τ, y⟩ : Sigma α) ∉ M.varFinset) :
    M.subst (retestTh rc x y A B) = M.subst rc :=
  Term.subst_congr fun _ hq =>
    retestTh_of_ne (fun hc => hx (hc ▸ Finset.mem_coe.mp hq))
      (fun hc => hy (hc ▸ Finset.mem_coe.mp hq))

omit [Kinds S] in
/-- **The frame does not see the move**: its rules mention neither name of the pair. The condition
is read at the `know` items alone, because those are the only ones a fact comes from — which is what
lets the test block itself mention the pair. -/
theorem xFacts_retest_pair {Γ : XSystem S α ι}
    (hknow : ∀ (υ : S.Srt) (M : Term S α υ) (t : Val S α ι υ), XItem.know M t ∈ Γ →
      ((⟨τ, x⟩ : Sigma α) ∉ ↑M.varFinset ∧ (⟨τ, x⟩ : Sigma α) ∉ Val.vars t) ∧
      ((⟨τ, y⟩ : Sigma α) ∉ ↑M.varFinset ∧ (⟨τ, y⟩ : Sigma α) ∉ Val.vars t)) :
    xFacts (retestTh rc x y A B) (retestLvPair lv x y u v) Γ = xFacts rc lv Γ := by
  refine xFacts_congr_know fun υ M t hmem => ?_
  obtain ⟨⟨hxM, hxt⟩, hyM, hyt⟩ := hknow υ M t hmem
  exact ⟨subst_retestTh hxM hyM, isubst_retestLvPair hxt hyt⟩

/-- **An item of an encoded system does not see the move either**: a publication and a frame rule
ask nothing of the assignment, a constraint asks for a variable the move does not touch, and an
equality or disequality is read at values neither name occurs in. -/
theorem xItemOk_retest_pair [Nonempty ι] {Γ pre : XSystem S α ι} {jt : Item S α ι}
    {it : XItem S α ι} (hit : it ∈ ofItem jt)
    (hfacts : xFacts (retestTh rc x y A B) (retestLvPair lv x y u v) Γ = xFacts rc lv Γ)
    (hx : (⟨τ, x⟩ : Sigma α) ∉ XItem.valVars it) (hy : (⟨τ, y⟩ : Sigma α) ∉ XItem.valVars it)
    (h : XItemOk E R weak rc lv Γ pre it) :
    XItemOk E R weak (retestTh rc x y A B) (retestLvPair lv x y u v) Γ pre it := by
  have hval : ∀ (υ : S.Srt) (t : Val S α ι υ), Val.vars t ⊆ XItem.valVars it →
      Val.isubst (retestLvPair lv x y u v) t = Val.isubst lv t :=
    fun υ t hsub => isubst_retestLvPair (fun hc => hx (hsub hc)) (fun hc => hy (hsub hc))
  cases jt with
  | pub w t =>
    rw [ofItem] at hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl <;> exact h
  | ded z =>
    rw [ofItem, List.mem_singleton] at hit
    subst hit
    have hmem : (⟨_, z⟩ : Sigma α) ∈ XItem.valVars
        (XItem.ded z (fun _ : ι => (Term.var z : Term S α _))) :=
      Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, by simp⟩
    have hrcz : retestTh rc x y A B _ z = rc _ z :=
      retestTh_of_ne (fun hc => hx (hc ▸ hmem)) (fun hc => hy (hc ▸ hmem))
    have hlvz : Val.isubst (retestLvPair lv x y u v) (fun _ : ι => (Term.var z : Term S α _))
        = Val.isubst lv (fun _ : ι => Term.var z) := hval _ _ subset_rfl
    refine ⟨by rw [hrcz]; exact h.1, ?_⟩
    cases weak with
    | true =>
      obtain ⟨t', hded, heqv⟩ := h.2
      exact ⟨t', by rw [hrcz, hfacts]; exact hded, by rw [hlvz]; exact heqv⟩
    | false =>
      have h2 := h.2
      rw [hrcz, hfacts, hlvz]
      exact h2
  | eq u₀ v₀ =>
    rw [ofItem, List.mem_singleton] at hit
    subst hit
    change Val.Eqv E (Val.isubst (retestLvPair lv x y u v) u₀)
      (Val.isubst (retestLvPair lv x y u v) v₀)
    rw [hval _ _ Set.subset_union_left, hval _ _ Set.subset_union_right]
    exact h
  | neq u₀ v₀ =>
    rw [ofItem, List.mem_singleton] at hit
    subst hit
    change Val.Neqv E (Val.isubst (retestLvPair lv x y u v) u₀)
      (Val.isubst (retestLvPair lv x y u v) v₀)
    rw [hval _ _ Set.subset_union_left, hval _ _ Set.subset_union_right]
    exact h

/-- **So the whole encoded system survives the move.** -/
theorem xRunsFrom_retest_pair [Nonempty ι] {Γ : XSystem S α ι}
    (hfacts : xFacts (retestTh rc x y A B) (retestLvPair lv x y u v) Γ = xFacts rc lv Γ) :
    ∀ (Δ : CSystem S α ι) (pre : XSystem S α ι),
      (∀ it ∈ ofCSystem Δ, (⟨τ, x⟩ : Sigma α) ∉ XItem.valVars it) →
      (∀ it ∈ ofCSystem Δ, (⟨τ, y⟩ : Sigma α) ∉ XItem.valVars it) →
      XRunsFrom E R weak rc lv Γ pre (ofCSystem Δ) →
      XRunsFrom E R weak (retestTh rc x y A B) (retestLvPair lv x y u v) Γ pre (ofCSystem Δ) := by
  intro Δ
  induction Δ with
  | nil => exact fun _ _ _ _ => trivial
  | cons jt Δ' ih =>
    intro pre hx hy h
    rw [ofCSystem_cons, XRunsFrom_append] at h ⊢
    refine ⟨?_, ih (pre ++ ofItem jt)
      (fun it hit => hx it (by rw [ofCSystem_cons]; exact List.mem_append_right _ hit))
      (fun it hit => hy it (by rw [ofCSystem_cons]; exact List.mem_append_right _ hit)) h.2⟩
    have hmemb : ∀ it ∈ ofItem jt, it ∈ ofCSystem (jt :: Δ') := fun it hit => by
      rw [ofCSystem_cons]; exact List.mem_append_left _ hit
    have h1 := h.1
    have hone : ∀ it : XItem S α ι, it ∈ ofItem jt →
        XItemOk E R weak rc lv Γ pre it →
        XItemOk E R weak (retestTh rc x y A B) (retestLvPair lv x y u v) Γ pre it :=
      fun it hit hok => xItemOk_retest_pair hit hfacts (hx it (hmemb it hit))
        (hy it (hmemb it hit)) hok
    cases jt with
    | pub w t =>
      have hofi : ofItem (Item.pub w t) = [XItem.pub w, XItem.know (Term.var w) t] := rfl
      rw [hofi, XRunsFrom_cons, XRunsFrom_cons] at h1 ⊢
      exact ⟨trivial, trivial, trivial⟩
    | ded z =>
      have hofi : ofItem (Item.ded z) = [XItem.ded z (fun _ : ι => Term.var z)] := rfl
      rw [hofi, XRunsFrom_cons] at h1 ⊢
      exact ⟨hone _ (by rw [hofi]; exact List.mem_singleton_self _) h1.1, trivial⟩
    | eq u₀ v₀ =>
      have hofi : ofItem (Item.eq u₀ v₀) = [XItem.eq u₀ v₀] := rfl
      rw [hofi, XRunsFrom_cons] at h1 ⊢
      exact ⟨hone _ (by rw [hofi]; exact List.mem_singleton_self _) h1.1, trivial⟩
    | neq u₀ v₀ =>
      have hofi : ofItem (Item.neq u₀ v₀) = [XItem.neq u₀ v₀] := rfl
      rw [hofi, XRunsFrom_cons] at h1 ⊢
      exact ⟨hone _ (by rw [hofi]; exact List.mem_singleton_self _) h1.1, trivial⟩

omit [Kinds S] [DecidableEq (Sigma α)] in
/-- The encoding of the appended test, as the three items it is. -/
theorem ofCSystem_sTest : ofCSystem (sTest x y : CSystem S α ι) =
    [XItem.ded x (fun _ : ι => Term.var x), XItem.ded y (fun _ : ι => Term.var y),
      XItem.eq (fun _ : ι => Term.var x) (fun _ : ι => Term.var y)] := rfl

omit [Kinds S] [DecidableEq (Sigma α)] in
/-- **The appended test contributes no fact**, so the frame of the system with it is the frame
without. -/
theorem xFacts_ofCSystem_append_sTest {Γ₁ : CSystem S α ι} :
    xFacts rc lv (ofCSystem (Γ₁ ++ sTest x y)) = xFacts rc lv (ofCSystem Γ₁) := by
  ext F
  rw [ofCSystem_append, ofCSystem_sTest]
  simp [xFacts, XItem.fact]

omit [Kinds S] [DecidableEq (Sigma α)] in
/-- And a `know` item of the system with the test is one of the system without. -/
theorem mem_ofCSystem_of_know_append_sTest {Γ₁ : CSystem S α ι} {υ : S.Srt} {M : Term S α υ}
    {t : Val S α ι υ} (h : XItem.know M t ∈ ofCSystem (Γ₁ ++ sTest x y)) :
    XItem.know M t ∈ ofCSystem Γ₁ := by
  rw [ofCSystem_append, ofCSystem_sTest, List.mem_append] at h
  rcases h with h | h
  · exact h
  · exact absurd h (by simp)

/-- **`prop:resume`(2)'s witness is a weak solution of the initial system.** The system minus the
test block does not see the move (`xRunsFrom_retest_pair`); the block's two constraints are met by
the two recipes — legal where the block stands, and derived by the frame because every parameter of
an initial system has a rule (`xDed_xEval`, `xFrameDom_ofCSystem`); and the test constraint itself
is the equality the criterion's hypothesis (b) provides. Nothing else is asked of the two values: an
initial system carries no normalisation condition. -/
theorem xSatBy_retest_sTest [Nonempty ι] {Γ₁ : CSystem S α ι}
    (hxy : (⟨τ, x⟩ : Sigma α) ≠ ⟨τ, y⟩)
    (hxval : ∀ it ∈ ofCSystem Γ₁, (⟨τ, x⟩ : Sigma α) ∉ XItem.valVars it)
    (hyval : ∀ it ∈ ofCSystem Γ₁, (⟨τ, y⟩ : Sigma α) ∉ XItem.valVars it)
    (hxpar : (⟨τ, x⟩ : Sigma α) ∉ csPars Γ₁) (hypar : (⟨τ, y⟩ : Sigma α) ∉ csPars Γ₁)
    (hrc : RcOk rc (ofCSystem Γ₁))
    (hA : XRecipe (ofCSystem Γ₁) A) (hB : XRecipe (ofCSystem Γ₁) B)
    (heq : Val.Eqv E (xEval (ofCSystem Γ₁) lv A) (xEval (ofCSystem Γ₁) lv B))
    (hsat : XSatBy E R weak rc lv (ofCSystem (Γ₁ ++ sTest x y))) :
    XSatBy E R weak (retestTh rc x y A B)
      (retestLvPair lv x y (xEval (ofCSystem Γ₁) lv A) (xEval (ofCSystem Γ₁) lv B))
      (ofCSystem (Γ₁ ++ sTest x y)) := by
  classical
  set vA := xEval (ofCSystem Γ₁) lv A with hvA
  set vB := xEval (ofCSystem Γ₁) lv B with hvB
  -- the frame is unmoved
  have hknow : ∀ (υ : S.Srt) (M : Term S α υ) (t : Val S α ι υ),
      XItem.know M t ∈ ofCSystem (Γ₁ ++ sTest x y) →
      ((⟨τ, x⟩ : Sigma α) ∉ ↑M.varFinset ∧ (⟨τ, x⟩ : Sigma α) ∉ Val.vars t) ∧
      ((⟨τ, y⟩ : Sigma α) ∉ ↑M.varFinset ∧ (⟨τ, y⟩ : Sigma α) ∉ Val.vars t) := by
    intro υ M t hmem
    have hmem₁ := mem_ofCSystem_of_know_append_sTest hmem
    obtain ⟨w, rfl⟩ := xIsFrame_ofCSystem Γ₁ _ M t hmem₁
    have hw : (⟨υ, w⟩ : Sigma α) ∈ csPars Γ₁ :=
      mem_csPars_iff.mpr ⟨t, mem_ofCSystem_know hmem₁⟩
    refine ⟨⟨fun hc => ?_, fun hc => hxval _ hmem₁ (by simpa [XItem.valVars] using hc)⟩,
      fun hc => ?_, fun hc => hyval _ hmem₁ (by simpa [XItem.valVars] using hc)⟩
    · have hc' : (⟨τ, x⟩ : Sigma α) = ⟨υ, w⟩ := by simpa using hc
      exact hxpar (by rw [hc']; exact hw)
    · have hc' : (⟨τ, y⟩ : Sigma α) = ⟨υ, w⟩ := by simpa using hc
      exact hypar (by rw [hc']; exact hw)
  have hfacts : xFacts (retestTh rc x y A B) (retestLvPair lv x y vA vB)
      (ofCSystem (Γ₁ ++ sTest x y)) = xFacts rc lv (ofCSystem (Γ₁ ++ sTest x y)) :=
    xFacts_retest_pair hknow
  -- the frame derives the two recipes
  have hfr : ∀ p ∈ xPars (ofCSystem Γ₁), p ∈ xFrameDom (ofCSystem Γ₁) := by
    rw [xFrameDom_ofCSystem]; exact fun _ h => h
  have hdedA : XDed (xFacts rc lv (ofCSystem (Γ₁ ++ sTest x y))) A vA := by
    rw [xFacts_ofCSystem_append_sTest]
    exact xDed_xEval hrc hfr hA
  have hdedB : XDed (xFacts rc lv (ofCSystem (Γ₁ ++ sTest x y))) B vB := by
    rw [xFacts_ofCSystem_append_sTest]
    exact xDed_xEval hrc hfr hB
  -- and the three items of the block hold
  rw [ofCSystem_append, ofCSystem_sTest] at hfacts hdedA hdedB
  rw [XSatBy, ofCSystem_append, XRunsFrom_append] at hsat ⊢
  refine ⟨xRunsFrom_retest_pair hfacts Γ₁ [] hxval hyval hsat.1, ?_⟩
  rw [ofCSystem_sTest, XRunsFrom_cons, XRunsFrom_cons, XRunsFrom_cons]
  have hparsA : XRecipe ([] ++ ofCSystem Γ₁) A := by rwa [List.nil_append]
  have hparsB : XRecipe (([] ++ ofCSystem Γ₁) ++ [XItem.ded x (fun _ : ι => Term.var x)]) B := by
    refine RecipeIn.mono ?_ hB
    rw [List.nil_append, xPars_append]
    exact Set.subset_union_left
  refine ⟨⟨by rw [retestTh_fst hxy]; exact hparsA, ?_⟩,
    ⟨by rw [retestTh_snd]; exact hparsB, ?_⟩, ?_, trivial⟩
  · rw [retestTh_fst hxy, hfacts, isubst_var, retestLvPair_fst hxy]
    cases weak with
    | true => exact ⟨vA, hdedA, fun i => Relation.EqvGen.refl _⟩
    | false => exact hdedA
  · rw [retestTh_snd, hfacts, isubst_var, retestLvPair_snd]
    cases weak with
    | true => exact ⟨vB, hdedB, fun i => Relation.EqvGen.refl _⟩
    | false => exact hdedB
  · change Val.Eqv E (Val.isubst (retestLvPair lv x y vA vB) (fun _ : ι => Term.var x))
      (Val.isubst (retestLvPair lv x y vA vB) (fun _ : ι => Term.var y))
    rw [isubst_var, isubst_var, retestLvPair_fst hxy, retestLvPair_snd]
    exact heq

/-! ### And what the move costs the witness' dag

`prop:resume`(2) asks the witness' dag to be bounded, and the move adds two values to it. What they
cost is read off `ncard_subterms_subst` — with sharing, substitution does not multiply — so the
witness' dag is the canonical solution's plus the two recipes' own, each read in the frame.
-/

omit [Kinds S] in
/-- **The move costs the dag the two values it puts at the pair.** -/
theorem ncard_xLvSt_retestLvPair_le [Nonempty ι] (hxy : (⟨τ, x⟩ : Sigma α) ≠ ⟨τ, y⟩)
    {V : Set (Sigma α)} (hV : V.Finite) (i : ι) :
    (xLvSt (retestLvPair lv x y u v) V i).ncard
      ≤ (xLvSt lv V i).ncard + (u i).subterms.ncard + (v i).subterms.ncard := by
  classical
  have hfin : ∀ (ρ : ∀ υ : S.Srt, α υ → Val S α ι υ), (xLvSt ρ V i).Finite :=
    fun ρ => hV.biUnion fun _ _ => Term.subterms_finite _
  have hsub : xLvSt (retestLvPair lv x y u v) V i
      ⊆ (xLvSt lv V i ∪ (u i).subterms) ∪ (v i).subterms := by
    intro q hq
    obtain ⟨p, hp, hqp⟩ := Set.mem_iUnion₂.mp hq
    by_cases hpy : p = ⟨τ, y⟩
    · subst hpy
      rw [retestLvPair_snd] at hqp
      exact Or.inr hqp
    · by_cases hpx : p = ⟨τ, x⟩
      · subst hpx
        rw [retestLvPair_fst hxy] at hqp
        exact Or.inl (Or.inr hqp)
      · rw [retestLvPair_of_ne hpx hpy] at hqp
        exact Or.inl (Or.inl (Set.mem_biUnion hp hqp))
  refine le_trans (Set.ncard_le_ncard hsub
    (((hfin lv).union (Term.subterms_finite _)).union (Term.subterms_finite _))) ?_
  exact le_trans (Set.ncard_union_le _ _)
    (Nat.add_le_add_right (Set.ncard_union_le _ _) _)

omit [Kinds S] in
/-- **And what a recipe read in the frame costs**: its own dag plus one frame value per parameter
it mentions (`ncard_subterms_subst`). The bound on those values is the caller's — at an initial
system they are the input's published values under the solution. -/
theorem ncard_subterms_xEval_le {Γ : XSystem S α ι} {υ : S.Srt} (M : Term S α υ) (i : ι) {N : ℕ}
    (hN : ∀ p ∈ M.varFinset, (xFrame Γ lv p.1 p.2 i).subterms.ncard ≤ N) :
    (xEval Γ lv M i).subterms.ncard ≤ M.subterms.ncard + M.varFinset.card * N := by
  classical
  refine le_trans (Term.ncard_subterms_subst M (fun υ' y' => xFrame Γ lv υ' y' i)) ?_
  refine Nat.add_le_add_left ?_ _
  rw [← smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ hN

end InitialRetest

/-- **The witness' recipe derives its own evaluation**, which is `xDed_xEval` read at the position
the test's surviving constraint stands: a recipe legal there is legal for the whole system, and
`xDed_xEval` then deduces its value. It is *not* how the forward half gets its `hAded`, because
`hfr` — every parameter of the system has a rule — is false exactly where it matters: `Discard`
retires a parameter's rule along with the constraint it closes. What this records is therefore where
the burden sits, namely on finding a representative of the equation's `⋈`-class the frame still
derives; what a resolved system provides is the open part. -/
theorem xDed_xEval_of_recipe_at {Γ : XSystem S α ι} {rc : Subst S α α}
    {lv : ∀ υ : S.Srt, α υ → Val S α ι υ} {τ : S.Srt} {X x : α τ}
    (hmem : XItem.ded X (fun _ : ι => Term.var x) ∈ Γ)
    (hrc : RcOk rc Γ) (hfr : ∀ p ∈ xPars Γ, p ∈ xFrameDom Γ)
    {υ : S.Srt} {A : Term S α υ}
    (hA : ∀ Γ₁ Γ₃ : XSystem S α ι, Γ = Γ₁ ++ XItem.ded X (fun _ : ι => Term.var x) :: Γ₃ →
      XRecipe Γ₁ A) :
    XDed (xFacts rc lv Γ) A (xEval Γ lv A) := by
  obtain ⟨Γ₁, Γ₃, rfl⟩ := List.append_of_mem hmem
  refine xDed_xEval hrc hfr (xRecipe_mono ?_ (hA Γ₁ Γ₃ rfl))
  rw [xPars_append]
  exact Set.subset_union_left

/-- **(2) ⇒ (1)**, with the refutation given at the closed equation. The recipe the witness puts on
the `λ` side is the parameter `A`, carrying the **one** condition the witness owes — the frame
derives it, with a normal value, and it is legal where the test's surviving constraint stands —
together with `hAeq`, which says it is in the equation's `⋈`-class. Taking `A` to be the equation's
own first side, and `v` its evaluation, makes `hAeq` reflexivity and lets `xDed_xEval_of_recipe_at`
derive `hAded` from `hA`; what the general form buys is the freedom conditions (vi) and (iv) grant,
which `examples/handshake.txt` needs. -/
theorem exists_xSol_not_sol_of_eqn {Γ : XSystem S α ι} {Γ₂ : CSystem S α ι} {τ : S.Srt}
    {X Y x y : α τ} {rc : Subst S α α} {lv : ∀ υ : S.Srt, α υ → Val S α ι υ}
    {θ : Subst S α α} {V : Set (Sigma α)}
    (hstd : XStdC X Y x y Γ) (hXY : (⟨τ, X⟩ : Sigma α) ≠ ⟨τ, Y⟩)
    (hxy : (⟨τ, x⟩ : Sigma α) ≠ ⟨τ, y⟩)
    (hXp : (⟨τ, X⟩ : Sigma α) ∉ xPars Γ) (hYp : (⟨τ, Y⟩ : Sigma α) ∉ xPars Γ)
    (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ) (hlink : XLinked V θ rc Γ)
    (hWx : W τ x = X) (hWy : W τ y = Y)
    (hWinj : ∀ (υ : S.Srt) (z z' : α υ), W υ z = W υ z' → z = z')
    (hxpar : (⟨τ, x⟩ : Sigma α) ∉ csPars Γ₂) (hypar : (⟨τ, y⟩ : Sigma α) ∉ csPars Γ₂)
    (hxded : (⟨τ, x⟩ : Sigma α) ∉ csDed Γ₂) (hyded : (⟨τ, y⟩ : Sigma α) ∉ csDed Γ₂)
    (hxb : (⟨τ, x⟩ : Sigma α) ∉ csBound Γ₂)
    {Zs : List (Sigma α)} {M N : Term S α τ} (hit : XItem.eqn Zs M N ∈ Γ)
    {μ : Subst S α α}
    (hμ : ∀ (ν : S.Srt) (z : α ν), (⟨ν, z⟩ : Sigma α) ∉ Zs → μ ν z = Term.var z)
    (hwfΓ : XSysWF Γ) (harity : XStdArity X Y Γ)
    {A : Term S α τ} {v : Val S α ι τ} (hAded : XDed (xFacts rc lv Γ) A v)
    (hAnorm : ∀ i : ι, Normal R (v i)) (hA : XRecipe Γ A)
    (hAeq : XEqv (xSubstSo (retestRc rc X Y A) Γ) ((M.subst rc).subst μ) A)
    (hne : ¬ Val.Eqv E (dsubst (fo (csRead W Γ₂ θ) Γ₂) ((M.subst rc).subst μ))
      (dsubst (fo (csRead W Γ₂ θ) Γ₂) ((N.subst rc).subst μ))) :
    ∃ θ' : Subst S α α, XSol E R false V θ' Γ ∧
      ¬ Sol E (Γ₂ ++ sTest x y) (csRead W Γ₂ θ') := by
  classical
  refine ⟨retestTh θ X Y ((M.subst rc).subst μ) ((N.subst rc).subst μ),
    xSol_retest_of_eqn hstd hXY hxy hXp hYp hrc hsat hlink hit μ hμ hAded hAnorm
      (fun Γ₁ Γ₃ hd => xRecipe_at_of_dedLevel_eq hwfΓ
        (harity ⟨τ, X⟩ (by simp) (hd ▸ mem_xDed_of_mem
          (List.mem_append_right _ (List.mem_cons_self ..)))) hA Γ₁ Γ₃ hd) hAeq,
    not_sol_sTest_retest hXY hxy hWx hWy hWinj hxpar hypar hxded hyded hxb hne⟩

/-- **(2) ⇒ (1), at whichever of the four readings of form (c) the derivation left** — what the
widening of `XStandard` bills, and the last link of the forward half. The two readings that invert
`x` and `y` give the **same** witness, `retestLv` moving both variables of the test; the two that
invert `X*` and `Y*` give it the other way round, and then the test at `Σ'` reads the equation's two
sides exchanged and the refutation is read symmetrically. The one hypothesis that has to be stated
for all four is the recipe's legality, which is about *where* the surviving constraint stands — so
`hA` quantifies over the two names either reading can put the constraint on, and `retestRc_comm` is
what lets the inverted readings reuse the same `hAeq`. -/
theorem exists_xSol_not_sol_of_eqn_cases {Γ : XSystem S α ι} {Γ₂ : CSystem S α ι} {τ : S.Srt}
    {X Y x y : α τ} {rc : Subst S α α} {lv : ∀ υ : S.Srt, α υ → Val S α ι υ}
    {θ : Subst S α α} {V : Set (Sigma α)}
    (hstd : XStdC X Y x y Γ ∨ XStdC X Y y x Γ ∨ XStdC Y X x y Γ ∨ XStdC Y X y x Γ)
    (hXY : (⟨τ, X⟩ : Sigma α) ≠ ⟨τ, Y⟩) (hxy : (⟨τ, x⟩ : Sigma α) ≠ ⟨τ, y⟩)
    (hXp : (⟨τ, X⟩ : Sigma α) ∉ xPars Γ) (hYp : (⟨τ, Y⟩ : Sigma α) ∉ xPars Γ)
    (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ) (hlink : XLinked V θ rc Γ)
    (hWx : W τ x = X) (hWy : W τ y = Y)
    (hWinj : ∀ (υ : S.Srt) (z z' : α υ), W υ z = W υ z' → z = z')
    (hxpar : (⟨τ, x⟩ : Sigma α) ∉ csPars Γ₂) (hypar : (⟨τ, y⟩ : Sigma α) ∉ csPars Γ₂)
    (hxded : (⟨τ, x⟩ : Sigma α) ∉ csDed Γ₂) (hyded : (⟨τ, y⟩ : Sigma α) ∉ csDed Γ₂)
    (hxb : (⟨τ, x⟩ : Sigma α) ∉ csBound Γ₂)
    {Zs : List (Sigma α)} {M N : Term S α τ} (hit : XItem.eqn Zs M N ∈ Γ)
    {μ : Subst S α α}
    (hμ : ∀ (ν : S.Srt) (z : α ν), (⟨ν, z⟩ : Sigma α) ∉ Zs → μ ν z = Term.var z)
    (hwfΓ : XSysWF Γ) (harity : XStdArity X Y Γ)
    {A : Term S α τ} {v : Val S α ι τ} (hAded : XDed (xFacts rc lv Γ) A v)
    (hAnorm : ∀ i : ι, Normal R (v i)) (hA : XRecipe Γ A)
    (hAeq : XEqv (xSubstSo (retestRc rc X Y A) Γ) ((M.subst rc).subst μ) A)
    (hne : ¬ Val.Eqv E (dsubst (fo (csRead W Γ₂ θ) Γ₂) ((M.subst rc).subst μ))
      (dsubst (fo (csRead W Γ₂ θ) Γ₂) ((N.subst rc).subst μ))) :
    ∃ θ' : Subst S α α, XSol E R false V θ' Γ ∧
      ¬ Sol E (Γ₂ ++ sTest x y) (csRead W Γ₂ θ') := by
  classical
  have hneS : ¬ Val.Eqv E (dsubst (fo (csRead W Γ₂ θ) Γ₂) ((N.subst rc).subst μ))
      (dsubst (fo (csRead W Γ₂ θ) Γ₂) ((M.subst rc).subst μ)) := fun hc => hne (Val.Eqv.symm hc)
  have hAeq' : XEqv (xSubstSo (retestRc rc Y X A) Γ) ((M.subst rc).subst μ) A := by
    rw [retestRc_comm (X := Y) (Y := X)]; exact hAeq
  have hpos : ∀ (Z z : α τ), (⟨τ, Z⟩ : Sigma α) ∈ ({⟨τ, X⟩, ⟨τ, Y⟩} : Set (Sigma α)) →
      ∀ Γ₁ Γ₃ : XSystem S α ι,
        Γ = Γ₁ ++ XItem.ded Z (fun _ : ι => Term.var z) :: Γ₃ → XRecipe Γ₁ A := by
    intro Z z hZ Γ₁ Γ₃ hd
    exact xRecipe_at_of_dedLevel_eq hwfΓ
      (harity ⟨τ, Z⟩ hZ (hd ▸ mem_xDed_of_mem
        (List.mem_append_right _ (List.mem_cons_self ..)))) hA Γ₁ Γ₃ hd
  rcases hstd with h | h | h | h
  · exact ⟨_, xSol_retest_of_eqn h hXY hxy hXp hYp hrc hsat hlink hit μ hμ hAded hAnorm
      (hpos X x (by simp)) hAeq,
      not_sol_sTest_retest hXY hxy hWx hWy hWinj hxpar hypar hxded hyded hxb hne⟩
  · exact ⟨_, xSol_retest_of_eqn h hXY hxy.symm hXp hYp hrc hsat hlink hit μ hμ hAded hAnorm
      (hpos X y (by simp)) hAeq,
      not_sol_sTest_retest hXY hxy hWx hWy hWinj hxpar hypar hxded hyded hxb hne⟩
  · exact ⟨_, xSol_retest_of_eqn h hXY.symm hxy hYp hXp hrc hsat hlink hit μ hμ hAded hAnorm
      (hpos Y x (by simp)) hAeq',
      not_sol_sTest_retest' hXY hxy hWx hWy hWinj hxpar hypar hxded hyded hxb hneS⟩
  · exact ⟨_, xSol_retest_of_eqn h hXY.symm hxy.symm hYp hXp hrc hsat hlink hit μ hμ hAded hAnorm
      (hpos Y y (by simp)) hAeq',
      not_sol_sTest_retest' hXY hxy hWx hWy hWinj hxpar hypar hxded hyded hxb hneS⟩

end Forward

/-! ## Where the one remaining condition comes from

The forward half asks one thing of the equation it reads: a representative of its `⋈`-class the
frame derives to a normal value. The chapter's own name for that is `Ψ`'s **visibility**, and it is
not part of `def:solutions_sce` — `XItemOk` makes an `eqn` item vacuous, condition (vi) being the
only place `Ψ` is used — so it is an invariant of the *procedure*, and this section separates the
two pieces of it.

The first piece is a change of level and it is a corollary of what is already here: a derivation
read on the system **as written** gives one read **under the assignment**
(`XDed.inst_of_syn_of_cons`), each use of a constraint replaced by the derivation the solution
supplies for it (`xDed_of_xSatBy`). That is `xDed_inst_of_xFactsSyn` — `xDed_inst_of_syn` is the
same step for a derivation that uses the rules alone — and with it `Discard`'s own premise becomes a
statement in the currency the witness spends: `xDed_inst_of_discard`.

The second piece is the invariant, and it is **not** proved here. Two things about it are already
visible. `Discard` is where it is born — the step's premise is precisely that the rule it retires
has its recipe derivable from the frame that survives — and `Discard` is also the one rule that can
*destroy* such a derivation, by retiring a rule an earlier equation's derivation used. What saves it
there is that the step records an equation between the two recipes, so what travels is the `⋈`-class
and not the representative; that is why the witness' condition is stated about the class. For the
normality half the route is §4.3's own `Φ^𝒩`, and it is taken here (`normal_isubst_of_normBased`): a
value `Φ^𝒩` keeps is normal under any assignment satisfying the system's normalisation constraints,
so what is owed there is that the rule `Discard` retires is a rule of `Φ^𝒩`. `xDed_norm_of_discard`
puts the three together and says what the step gives.
-/

section Visible

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ υ : S.Srt, α υ → Val S α ι υ}

/-- **A derivation on the system as written reads under the assignment** — the change of level.
`▷_{Φ,𝒞}` becomes `▷_{Φλ}`: a use of an environment rule is the same rule instantiated, and a use of
a constraint is replaced by the derivation `θ,λ ⊨ Σ` supplies for that constraint. -/
theorem xDed_inst_of_xFactsSyn {Γ : XSystem S α ι} (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}
    (h : XDed (xFactsSyn Γ) M t) :
    XDed (xFacts rc lv Γ) (M.subst rc) (Val.isubst lv t) :=
  XDed.inst_of_syn_of_cons (V := Set.univ) hrc
    (fun _ _ _ _ hit => xDed_of_xSatBy hsat hit) h fun _ _ => Set.mem_univ _

/-- **And `Discard` hands the forward half its derivation**, at the system the step produces: the
equation it records has its first side derived by the frame — read under any solution of that system
— to the value the rule it retired carried. This is `hAded` at the one place the procedure creates
an equation; what is still owed is that a standard derivation carries it from there to the system
the search stops on (`PLAN-CH4.md`'s finding 154). -/
theorem xDed_inst_of_discard {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M N : Term S α τ}
    {t : Val S α ι τ} (hded : XDed (xFactsSyn (Γ₁ ++ Γ₂)) N t)
    (hrc : RcOk rc (Γ₁ ++ XItem.eqn (ι := ι) [] N M :: Γ₂))
    (hsat : XSatBy E R false rc lv (Γ₁ ++ XItem.eqn (ι := ι) [] N M :: Γ₂)) :
    XDed (xFacts rc lv (Γ₁ ++ XItem.eqn (ι := ι) [] N M :: Γ₂)) (N.subst rc)
      (Val.isubst lv t) :=
  xDed_inst_of_xFactsSyn hrc hsat (hded.mono (xFactsSyn_subset_discard M N))

/-- **A value `Φ^𝒩` keeps is normal under the assignment** — the invariant's third piece. Either the
value is closed and already in normal form, and the assignment does not touch it, or it is a subterm
of one of the system's own normalised values, and a subterm of a normal term is normal
(`normal_of_mem_norm`, `normal_of_mem_subterms`). The index bookkeeping is `normal_of_mem_solFo`'s:
`𝒩` is a set of *terms*, so the invariant relates a component of one value to a component of
another, and `hdiag` — the normalised values a procedure system carries are diagonal — brings the
two to the same index. -/
theorem normal_isubst_of_normBased {Γ : XSystem S α ι} (hsat : XSatBy E R false rc lv Γ)
    (hdiag : ∀ {υ : S.Srt} (u : Val S α ι υ), XItem.norm u ∈ Γ → ∀ i j : ι, u i = u j)
    {τ : S.Srt} {t : Val S α ι τ} (h : XNormBased R Γ t) (i : ι) :
    Normal R (Val.isubst lv t i) := by
  rcases h with hsub | ⟨hclosed, hnorm⟩
  · obtain ⟨u, hu, i', hsub'⟩ := hsub ⟨τ, t⟩ rfl i
    rw [hdiag u.2 hu i' i] at hsub'
    exact normal_of_mem_subterms (normal_of_mem_norm hsat hu i)
      (Term.mem_subterms_subst (fun υ z => lv υ z i) hsub')
  · rw [Val.isubst, subst_eq_self_of_varFinset_empty (hclosed i)]
    exact hnorm i

/-- **`Discard`'s premise, in the currency the witness spends.** At the system the step produces,
the equation it records has its first side derived by the frame — read under any solution of that
system — to the value the rule it retired carried, and that value is normal as soon as the rule was
a rule of `Φ^𝒩`. So `hAded` and `hAnorm` are both discharged at the one place the procedure creates
an equation; what remains owed is their travel to the system the search stops on, and that the
retired rule is a rule of `Φ^𝒩`. -/
theorem xDed_norm_of_discard {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M N : Term S α τ}
    {t : Val S α ι τ} (hded : XDed (xFactsSyn (Γ₁ ++ Γ₂)) N t)
    (hrc : RcOk rc (Γ₁ ++ XItem.eqn (ι := ι) [] N M :: Γ₂))
    (hsat : XSatBy E R false rc lv (Γ₁ ++ XItem.eqn (ι := ι) [] N M :: Γ₂))
    (hdiag : ∀ {υ : S.Srt} (u : Val S α ι υ),
      XItem.norm u ∈ Γ₁ ++ XItem.eqn (ι := ι) [] N M :: Γ₂ → ∀ i j : ι, u i = u j)
    (hnb : XNormBased R (Γ₁ ++ XItem.eqn (ι := ι) [] N M :: Γ₂) t) :
    XDed (xFacts rc lv (Γ₁ ++ XItem.eqn (ι := ι) [] N M :: Γ₂)) (N.subst rc) (Val.isubst lv t) ∧
      ∀ i : ι, Normal R (Val.isubst lv t i) :=
  ⟨xDed_inst_of_discard hded hrc hsat, fun i => normal_isubst_of_normBased hsat hdiag hnb i⟩

end Visible

/-! ### What `Discard` does to a derivation

`Discard` is the one rule that **removes** a fact, so it is the one rule a derivation need not
survive. What saves the invariant is that the step records an equation between the recipe it retires
and the one that replaces it: a derivation that used the retired rule can use the replacement
instead, and the recipe it computes by changes to one the equations relate to it. So what travels is
the `⋈`-**class**, not the representative — which is why the witness' condition is stated about the
class in the first place.

The first lemma is the general form of that argument, and it is the general form of
`XDed.substSo_of_facts`: there the recipe changed by a substitution, here only up to `⋈`.
-/

section Travel

/-- **The facts a system offers grow with it.** -/
theorem xFactsSyn_mono {Γ Δ : XSystem S α ι} (h : Γ ⊆ Δ) : xFactsSyn Γ ⊆ xFactsSyn Δ := by
  intro F hF
  obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hF
  exact List.mem_map.mpr ⟨it, h hit, hfact⟩

/-- **A syntactic fact of a system with one environment rule in it is that rule or one of the
rest.** -/
theorem mem_xFactsSyn_know_cases {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {M₀ : Term S α τ₀}
    {t₀ : Val S α ι τ₀} {F : XFact S α ι}
    (hF : F ∈ xFactsSyn (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂)) :
    F ∈ xFactsSyn (Γ₁ ++ Γ₂) ∨ F = ⟨τ₀, M₀, t₀⟩ := by
  obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hF
  rcases List.mem_append.mp hit with hit' | hit'
  · exact Or.inl (List.mem_map.mpr ⟨it, List.mem_append_left _ hit', hfact⟩)
  · rcases List.mem_cons.mp hit' with rfl | hit''
    · refine Or.inr ?_
      simp only [XItem.factC, XItem.fact, Option.some.injEq] at hfact
      rw [← hfact, Term.subst_id, Val.isubst_dsubstVars]
    · exact Or.inl (List.mem_map.mpr ⟨it, List.mem_append_right _ hit'', hfact⟩)

variable [Kinds S]

/-- **A derivation survives a change of facts up to `⋈`.** If every fact the derivation may use has
its value derivable from the new facts by a recipe the equations relate to the old one, then so has
everything the derivation computes. -/
theorem XDed.eqv_of_facts {Γ : XSystem S α ι} {F F' : Set (XFact S α ι)}
    (hmap : ∀ (υ : S.Srt) (M : Term S α υ) (t : Val S α ι υ), (⟨υ, M, t⟩ : XFact S α ι) ∈ F →
      ∃ M' : Term S α υ, XDed F' M' t ∧ XEqv Γ M' M) :
    ∀ {τ : S.Srt} {A : Term S α τ} {v : Val S α ι τ}, XDed F A v →
      ∃ A' : Term S α τ, XDed F' A' v ∧ XEqv Γ A' A := by
  intro τ A v h
  induction h with
  | @fact υ M t hk => exact hmap υ M t hk
  | @app υ f hf hpub Ms ts hded ih =>
    choose As hAs heq using ih
    exact ⟨Term.app f hf As, XDed.app hf hpub _ _ hAs, XEqv.app hf _ _ heq⟩

/-- **And so a derivation survives `Discard`**, with its recipe moved inside its own `⋈`-class: the
rule it retires has its value derivable from the frame that survives (the step's own premise), and
the equation the step records is what relates the two recipes. -/
theorem XDed.discard {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {M₀ N₀ : Term S α τ₀}
    {t₀ : Val S α ι τ₀} (hded : XDed (xFactsSyn (Γ₁ ++ Γ₂)) N₀ t₀)
    {τ : S.Srt} {A : Term S α τ} {v : Val S α ι τ}
    (h : XDed (xFactsSyn (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂)) A v) :
    ∃ A' : Term S α τ, XDed (xFactsSyn (Γ₁ ++ XItem.eqn [] N₀ M₀ :: Γ₂)) A' v ∧
      XEqv (Γ₁ ++ XItem.eqn (ι := ι) [] N₀ M₀ :: Γ₂) A' A := by
  refine XDed.eqv_of_facts (fun υ M t hF => ?_) h
  rcases mem_xFactsSyn_know_cases hF with hc | hc
  · exact ⟨M, XDed.fact (xFactsSyn_subset_discard M₀ N₀ hc), XEqv.refl M⟩
  · obtain ⟨rfl, hMt⟩ := Sigma.mk.injEq .. ▸ hc
    have heq : (M, t) = (M₀, t₀) := eq_of_heq hMt
    rw [show M = M₀ from (Prod.mk.injEq .. ▸ heq).1,
      show t = t₀ from (Prod.mk.injEq .. ▸ heq).2]
    refine ⟨N₀, hded.mono (xFactsSyn_subset_discard M₀ N₀), ?_⟩
    have hstep := XEqv.step (Γ := Γ₁ ++ XItem.eqn (ι := ι) [] N₀ M₀ :: Γ₂) (Zs := [])
      (List.mem_append_right _ (List.mem_cons_self ..)) Term.idSubst (fun _ _ _ => rfl)
    rwa [Term.subst_id, Term.subst_id] at hstep

/-! ### The invariant itself

With the `Discard` case in hand the invariant can be stated. `Ψ`'s **visibility** is what the
chapter means by collecting *visible* equations, and it is what the one condition on the witness'
recipe comes from: every equation the system carries has a member of its first side's `⋈`-class that
the frame derives, to a value `Φ^𝒩` keeps.

The three parts are the three the witness spends, each at its own level: `XEqv` is `hAeq` read
syntactically, `XDed (xFactsSyn Γ)` becomes `hAded` under the assignment
(`xDed_inst_of_xFactsSyn`), and `XNormBased` becomes `hAnorm` (`normal_isubst_of_normBased`).
-/

variable [DecidableEq (Sigma α)]

/-- **A closing of an equation's binders**: a substitution that moves nothing but the binders and
puts a closed public recipe at each. The dual of `SoAvoids`, and what the tool's `closeOf` builds.
-/
def SoCloses (σ : Subst S α α) (Zs : List (Sigma α)) : Prop :=
  (∀ p : Sigma α, p ∉ Zs → σ p.1 p.2 = Term.var p.2) ∧
    ∀ p ∈ Zs, PubTerm (σ p.1 p.2) ∧ (σ p.1 p.2).varFinset = ∅

/-- **A substitution that avoids an equation's binders commutes with one that closes them.** The
two move disjoint sets of variables, and the closing's images are closed, so neither can see what
the other put down. -/
theorem subst_comm_of_soAvoids {ρ σ : Subst S α α} {Zs : List (Sigma α)}
    (hav : SoAvoids ρ Zs) (hcl : SoCloses σ Zs) {τ : S.Srt} (M : Term S α τ) :
    (M.subst ρ).subst σ = (M.subst σ).subst ρ := by
  rw [Term.subst_subst, Term.subst_subst]
  refine Term.subst_congr fun p _ => ?_
  by_cases hp : p ∈ Zs
  · have h1 : (ρ p.1 p.2).subst σ = σ p.1 p.2 := by rw [hav.1 p hp, Term.subst_var]
    have h2 : (σ p.1 p.2).subst ρ = σ p.1 p.2 :=
      Term.subst_eq_self_of_eq_var fun q hq => absurd hq (by rw [(hcl.2 p hp).2]; simp)
    rw [h1, h2]
  · have h1 : (σ p.1 p.2).subst ρ = ρ p.1 p.2 := by rw [hcl.1 p hp, Term.subst_var]
    have h2 : (ρ p.1 p.2).subst σ = ρ p.1 p.2 :=
      Term.subst_eq_self_of_eq_var fun q hq => hcl.1 q (hav.2 p.1 p.2 hp q hq)
    rw [h1, h2]

/-- **A closing of an empty binder list changes nothing**: the rules that record an equation with
no binders — `Discard` and `Relate` — therefore answer at the equation as written. -/
theorem SoCloses.subst_eq_self {σ : Subst S α α} (h : SoCloses σ ([] : List (Sigma α)))
    {τ : S.Srt} (M : Term S α τ) : M.subst σ = M :=
  Term.subst_eq_self_of_eq_var fun p _ => h.1 p (by simp)

/-- **`Ψ`'s visibility.** `def:solutions_sce` does not ask for it — `XItemOk` makes an `eqn` item
vacuous — so it is an invariant of the *procedure*, and this is the statement of it.

It is read at the equation with its binders **closed**, which is where the criterion spends it: the
tool closes them before evaluating (`closeOf`), and at a `Context` step every side of the equation
is written over them, so there is nothing to ask of the open equation. -/
def XEqnsVis (R : Rules S α) (Γ : XSystem S α ι) : Prop :=
  ∀ (τ : S.Srt) (Zs : List (Sigma α)) (M N : Term S α τ), XItem.eqn Zs M N ∈ Γ →
    ∀ σ : Subst S α α, SoCloses σ Zs →
      ∃ (A : Term S α τ) (t : Val S α ι τ),
        XEqv Γ A (M.subst σ) ∧ XDed (xFactsSyn Γ) A t ∧ XNormBased R Γ t

/-- **`Discard` both establishes it at the equation it records and keeps it at the others.** The new
equation's witness is the step's own premise: the rule it retires has its recipe derivable from the
frame that survives. An old equation's witness survives by `XDed.discard`, its recipe moving inside
its class, and the two `⋈`-steps compose. The one thing the step does not supply is that the value
it retires is one `Φ^𝒩` keeps, and that is the side condition. -/
theorem XEqnsVis.discard {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {M₀ N₀ : Term S α τ₀}
    {t₀ : Val S α ι τ₀} (hded : XDed (xFactsSyn (Γ₁ ++ Γ₂)) N₀ t₀)
    (hnb : XNormBased R (Γ₁ ++ XItem.eqn (ι := ι) [] N₀ M₀ :: Γ₂) t₀)
    (h : XEqnsVis R (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂)) :
    XEqnsVis R (Γ₁ ++ XItem.eqn (ι := ι) [] N₀ M₀ :: Γ₂) := by
  have hnorms : xNormVals (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂)
      = xNormVals (Γ₁ ++ XItem.eqn (ι := ι) [] N₀ M₀ :: Γ₂) := by
    rw [xNormVals_insert_of_ne (fun q => by simp), xNormVals_insert_of_ne (fun q => by simp)]
  have heqn : ∀ it ∈ Γ₁ ++ XItem.know M₀ t₀ :: Γ₂, XItem.IsEqn it →
      it ∈ Γ₁ ++ XItem.eqn (ι := ι) [] N₀ M₀ :: Γ₂ := by
    intro it hit his
    rcases List.mem_append.mp hit with hc | hc
    · exact List.mem_append_left _ hc
    · rcases List.mem_cons.mp hc with rfl | hc'
      · exact absurd his (by simp [XItem.IsEqn])
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hc')
  have transfer : ∀ {τ : S.Srt} {M : Term S α τ},
      (∃ (A : Term S α τ) (t : Val S α ι τ),
        XEqv (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) A M ∧
          XDed (xFactsSyn (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂)) A t ∧
          XNormBased R (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) t) →
      ∃ (A : Term S α τ) (t : Val S α ι τ),
        XEqv (Γ₁ ++ XItem.eqn (ι := ι) [] N₀ M₀ :: Γ₂) A M ∧
          XDed (xFactsSyn (Γ₁ ++ XItem.eqn (ι := ι) [] N₀ M₀ :: Γ₂)) A t ∧
          XNormBased R (Γ₁ ++ XItem.eqn (ι := ι) [] N₀ M₀ :: Γ₂) t := by
    intro τ M hex
    obtain ⟨A, t, heq, hA, hnbA⟩ := hex
    obtain ⟨A', hA', heq'⟩ := XDed.discard hded hA
    exact ⟨A', t, heq'.trans (heq.mono_eqn heqn), hA', hnbA.mono hnorms.subset⟩
  intro τ Zs M N hit σ hσ
  rcases List.mem_append.mp hit with hc | hc
  · exact transfer (h τ Zs M N (List.mem_append_left _ hc) σ hσ)
  · rcases List.mem_cons.mp hc with hc' | hc'
    · cases hc'
      rw [hσ.subst_eq_self]
      exact ⟨N₀, t₀, XEqv.refl N₀, hded.mono (xFactsSyn_subset_discard M₀ N₀), hnb⟩
    · exact transfer (h τ Zs M N (List.mem_append_right _ (List.mem_cons_of_mem _ hc')) σ hσ)

/-- **So a rule that only inserts items keeps the invariant**, and all it has to answer for is the
equations it inserts: the three parts of an old equation's witness are each monotone in the system
(`XEqv.mono`, `XDed.mono`, `XNormBased.mono`). Five of the ten rules are of this shape. -/
theorem XEqnsVis.insert {Γ Δ : XSystem S α ι} (hsub : Γ ⊆ Δ)
    (hnew : ∀ (τ : S.Srt) (Zs : List (Sigma α)) (M N : Term S α τ),
      XItem.eqn Zs M N ∈ Δ → XItem.eqn Zs M N ∉ Γ → ∀ σ : Subst S α α, SoCloses σ Zs →
        ∃ (A : Term S α τ) (t : Val S α ι τ),
          XEqv Δ A (M.subst σ) ∧ XDed (xFactsSyn Δ) A t ∧ XNormBased R Δ t)
    (h : XEqnsVis R Γ) : XEqnsVis R Δ := by
  intro τ Zs M N hit σ hσ
  by_cases hold : XItem.eqn Zs M N ∈ Γ
  · obtain ⟨A, t, heq, hA, hnbA⟩ := h τ Zs M N hold σ hσ
    exact ⟨A, t, heq.mono hsub, hA.mono (xFactsSyn_mono hsub), hnbA.mono (xNormVals_mono hsub)⟩
  · exact hnew τ Zs M N hit hold σ hσ

/-- **`Relate` keeps it, and needs nothing.** The step appends a constraint for a fresh `X₀` asking
for an environment rule's value, the equation between the two recipes, and the normalisation
condition on that value. So the new equation's first side is `X₀` itself, the constraint is the fact
that derives it, and the normalisation condition the step appends is what puts the value in `Φ^𝒩` —
which is why this is the one rule that records an equation and asks for no side condition. -/
theorem XEqnsVis.relate {Γ : XSystem S α ι} {τ₀ : S.Srt} {X₀ : α τ₀} {M₀ : Term S α τ₀}
    {t₀ : Val S α ι τ₀} (h : XEqnsVis R Γ) :
    XEqnsVis R (Γ ++ [XItem.ded X₀ t₀, XItem.eqn (ι := ι) [] (Term.var X₀) M₀,
      XItem.norm t₀]) := by
  refine h.insert (List.subset_append_left _ _) ?_
  intro τ Zs M N hit hold σ hσ
  rcases List.mem_append.mp hit with hc | hc
  · exact absurd hc hold
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with hc | hc | hc
    · exact absurd hc (by simp)
    · cases hc
      rw [hσ.subst_eq_self]
      refine ⟨Term.var X₀, t₀, XEqv.refl _, XDed.fact ?_, Or.inl ?_⟩
      · exact mem_xFactsSyn_iff.mpr (Or.inr ⟨X₀, rfl, List.mem_append_right _ (by simp)⟩)
      · exact fun q hq i => mem_termSubs_self (t := q)
          (by rw [Set.mem_singleton_iff] at hq
              rw [hq]
              exact List.mem_append_right _ (by simp)) i
    · exact absurd hc (by simp)

/-- **And a rule that both operates on the items and substitutes the recipes keeps it.** This is
the shape of `Coalesce`, `Imitate` and `Project`: each turns a constraint into a record — which
**removes a fact** — and substitutes the recipe it recorded, so neither the monotone shape nor the
pure substitution one covers it. What it asks is exactly what the rule has to pay: the recipe of
every fact of the old system, substituted, still derives that fact's value. For the constraint the
rule retires that is the recipe it recorded, and that the rule guarantees. -/
theorem XEqnsVis.of_change_substSo {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (hav : ∀ Zs ∈ xBinders Γ, SoAvoids ρ Zs)
    (heqn : ∀ it ∈ Γ, XItem.IsEqn it → XItem.substSo ρ it ∈ Δ)
    (hback : ∀ (τ : S.Srt) (Zs : List (Sigma α)) (M N : Term S α τ),
      XItem.eqn Zs M N ∈ Δ → ∃ M₀ N₀ : Term S α τ,
        XItem.eqn Zs M₀ N₀ ∈ Γ ∧ M = M₀.subst ρ ∧ N = N₀.subst ρ)
    (hmap : ∀ (υ : S.Srt) (M : Term S α υ) (t : Val S α ι υ),
      (⟨υ, M, t⟩ : XFact S α ι) ∈ xFactsSyn Γ → XDed (xFactsSyn Δ) (M.subst ρ) t)
    (hnorms : xNormVals Γ ⊆ xNormVals Δ)
    (h : XEqnsVis R Γ) : XEqnsVis R Δ := by
  have hsub : ∀ it ∈ xSubstSo ρ Γ, XItem.IsEqn it → it ∈ Δ := by
    intro it hit his
    obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
    refine heqn jt hjt ?_
    cases jt <;> simp_all [XItem.substSo, XItem.IsEqn]
  intro τ Zs M N hit σ hσ
  obtain ⟨M₀, N₀, hΓ, rfl, -⟩ := hback τ Zs M N hit
  obtain ⟨A, t, hAeq, hA, hnbA⟩ := h τ Zs M₀ N₀ hΓ σ hσ
  rw [subst_comm_of_soAvoids (hav Zs ⟨τ, M₀, N₀, hΓ⟩) hσ]
  exact ⟨A.subst ρ, t, (hAeq.substSo hav).mono_eqn hsub, XDed.substSo_of_facts hmap hA,
    hnbA.mono hnorms⟩

/-- **And a rule that substitutes the recipes keeps it**, given the one thing such a rule has to
answer for: every fact of the old system has its recipe, substituted, still deriving the same value.
That is `XDed.substSo_of_facts`' hypothesis, and it is where each of `Coalesce`, `Imitate` and
`Project` pays for the constraint it turns into a record — the recipe it records is derivable where
the constraint was.

The equation's two sides move by the substitution (`XItem.substSo` on an `eqn` substitutes the
recipes and leaves the binders alone), so the witness moves with them; the value does not move at
all, and neither do the normalisation conditions. -/
theorem XEqnsVis.substSo {Γ : XSystem S α ι} {ρ : Subst S α α}
    (hav : ∀ Zs ∈ xBinders Γ, SoAvoids ρ Zs)
    (hmap : ∀ (υ : S.Srt) (M : Term S α υ) (t : Val S α ι υ), (⟨υ, M, t⟩ : XFact S α ι) ∈
      xFactsSyn Γ → XDed (xFactsSyn (xSubstSo ρ Γ)) (M.subst ρ) t)
    (h : XEqnsVis R Γ) : XEqnsVis R (xSubstSo ρ Γ) := by
  intro τ Zs M N hit σ hσ
  obtain ⟨it, hit', heq⟩ := List.mem_map.mp hit
  cases it with
  | eqn Zs₀ M₀ N₀ =>
    rw [XItem.substSo] at heq
    cases heq
    obtain ⟨A, t, hAeq, hA, hnbA⟩ := h _ _ _ _ hit' σ hσ
    rw [subst_comm_of_soAvoids (hav _ ⟨τ, _, _, hit'⟩) hσ]
    exact ⟨A.subst ρ, t, hAeq.substSo hav, XDed.substSo_of_facts hmap hA,
      hnbA.mono xNormVals_xSubstSo⟩
  | _ => exact absurd heq (by simp [XItem.substSo])

/-- **`Coalesce` keeps it.** The step merges two constraints on the same value, keeping the one that
comes first and recording `X₂ ↦ X₁`. The fact it removes is the second constraint's, and the recipe
it records derives that very value — the *first* constraint does, and the two ask for the same
value, which is the rule's premise. So the one thing `of_change_substSo` asks is immediate here. -/
theorem XEqnsVis.coalesce {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ₀ : S.Srt} {X₁ X₂ : α τ₀}
    {t : Val S α ι τ₀} (hne : (⟨τ₀, X₁⟩ : Sigma α) ≠ ⟨τ₀, X₂⟩)
    (hwf : XSysWF (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)))
    (h : XEqnsVis R (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))) :
    XEqnsVis R (xSubstSo (oneSubst X₂ (Term.var X₁))
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) := by
  have hX₁ : XItem.ded X₁ t ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) :=
    List.mem_append_right _ (List.mem_cons_self ..)
  have hX₂ : XItem.ded X₂ t ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) :=
    List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_cons_self ..)))
  -- every item but the second constraint survives, and `substSo` is the map
  have hkeep : ∀ it ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃),
      it ≠ XItem.ded X₂ t →
      it ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃) := by
    intro it hit hne
    rcases List.mem_append.mp hit with hc | hc
    · exact List.mem_append_left _ hc
    · rcases List.mem_cons.mp hc with rfl | hc'
      · exact List.mem_append_right _ (List.mem_cons_self ..)
      · rcases List.mem_append.mp hc' with hd | hd
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hd))
        · rcases List.mem_cons.mp hd with rfl | hd'
          · exact absurd rfl hne
          · exact List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (List.mem_cons_of_mem _ hd')))
  refine h.of_change_substSo (ρ := oneSubst X₂ (Term.var X₁)) (fun Zs hZs => ?_)
    (fun it hit his => ?_) (fun υ Zs M N hit => ?_) (fun υ M u hF => ?_) (fun q hq => ?_)
  · refine soAvoids_oneSubst hwf (mem_xDed_of_mem hX₂) hZs fun p hp => ?_
    rw [Term.varFinset_var, Finset.mem_singleton] at hp
    subst hp
    exact fun hc => not_mem_xDed_of_binder hwf hZs hc (mem_xDed_of_mem hX₁)
  · exact List.mem_map.mpr ⟨it, hkeep it hit (by cases it <;> simp_all [XItem.IsEqn]), rfl⟩
  · obtain ⟨jt, hjt, heq⟩ := List.mem_map.mp hit
    cases jt with
    | eqn Zs₀ M₀ N₀ =>
      rw [XItem.substSo] at heq
      cases heq
      refine ⟨M₀, N₀, ?_, rfl, rfl⟩
      rcases List.mem_append.mp hjt with hc | hc
      · exact List.mem_append_left _ hc
      · rcases List.mem_cons.mp hc with hc' | hc'
        · exact absurd hc' (by simp)
        · rcases List.mem_append.mp hc' with hd | hd
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hd))
          · rcases List.mem_cons.mp hd with hd' | hd'
            · exact absurd hd' (by simp)
            · exact List.mem_append_right _ (List.mem_cons_of_mem _
                (List.mem_append_right _ (List.mem_cons_of_mem _ hd')))
    | _ => exact absurd heq (by simp [XItem.substSo])
  · rcases mem_xFactsSyn_iff.mp hF with hit | ⟨X, rfl, hit⟩
    · refine XDed.fact (mem_xFactsSyn_iff.mpr (Or.inl ?_))
      exact List.mem_map.mpr ⟨XItem.know M u, hkeep _ hit (by simp), rfl⟩
    · by_cases hXX₂ : (⟨υ, X⟩ : Sigma α) = ⟨τ₀, X₂⟩
      · obtain ⟨rfl, hX'⟩ := Sigma.mk.injEq .. ▸ hXX₂
        have hXeq : X = X₂ := eq_of_heq hX'
        subst hXeq
        have hut : u = t := ded_val_eq hwf hit hX₂
        subst hut
        rw [Term.subst_var, oneSubst_self]
        exact XDed.fact (mem_xFactsSyn_iff.mpr
          (Or.inr ⟨X₁, rfl, List.mem_map.mpr ⟨XItem.ded X₁ u, hkeep _ hX₁
            (fun hc => hne (by cases hc; rfl)), rfl⟩⟩))
      · rw [Term.subst_var, oneSubst_of_ne _ _ _ fun hc => hXX₂ (by rw [hc])]
        exact XDed.fact (mem_xFactsSyn_iff.mpr (Or.inr ⟨X, rfl,
          List.mem_map.mpr ⟨XItem.ded X u, hkeep _ hit (by
            intro hc
            exact hXX₂ (by cases hc; rfl)), rfl⟩⟩))
  · exact List.mem_map.mpr ⟨XItem.norm q.2, hkeep _ hq (by simp), rfl⟩

/-- **And a rule that substitutes the *values* keeps it.** This is the mirror of `substSo`, and the
pieces move the other way round: a first-order substitution leaves an `eqn` item alone
(`XItem.substFo`), so the equation and its witness' recipe do not move at all, while the value the
witness derives moves by `μ` and the normalisation conditions move with it. What such a rule has to
answer for is `XDed.substFo_of_facts`' hypothesis — every fact of the old system still derives its
*substituted* value — and that the normalisation conditions are substituted too, which is what
`XNormBased.map` reads.

`Narrowing` is **not** of this shape: it replaces a redex throughout rather than substituting, and
it leaves the normalisation conditions untouched on purpose. -/
theorem XEqnsVis.substFo {Γ Δ : XSystem S α ι} {μ : Subst S α α}
    (heqn : ∀ (τ : S.Srt) (Zs : List (Sigma α)) (M N : Term S α τ),
      XItem.eqn Zs M N ∈ Δ → XItem.eqn Zs M N ∈ Γ ∨
        ∀ σ : Subst S α α, SoCloses σ Zs → ∃ (A : Term S α τ) (t : Val S α ι τ),
          XEqv Δ A (M.subst σ) ∧ XDed (xFactsSyn Δ) A t ∧ XNormBased R Δ t)
    (hmono : ∀ it ∈ Γ, XItem.IsEqn it → it ∈ Δ)
    (hmap : ∀ (υ : S.Srt) (M : Term S α υ) (t : Val S α ι υ),
      (⟨υ, M, t⟩ : XFact S α ι) ∈ xFactsSyn Γ → XDed (xFactsSyn Δ) M (Val.isubst (diag μ) t))
    (hnorms : valImg μ (xNormVals Γ) ⊆ xNormVals Δ)
    (h : XEqnsVis R Γ) : XEqnsVis R Δ := by
  intro τ Zs M N hit σ hσ
  rcases heqn τ Zs M N hit with hold | hnew
  · obtain ⟨A, t, hAeq, hA, hnbA⟩ := h τ Zs M N hold σ hσ
    exact ⟨A, Val.isubst (diag μ) t, hAeq.mono_eqn hmono, XDed.substFo_of_facts hmap hA,
      hnbA.map hnorms⟩
  · exact hnew σ hσ

/-- **`Constrain` keeps it, and needs nothing.** The step solves an equality constraint by its
unifier and applies it to the whole system, appending the normalisation condition on the value it
keeps and the records of the unifier's support. Every one of `substFo`'s four conditions is then a
membership fact: the equality item is the only one the step removes and it is no equation, the
records are `solFo` items, and a `know`, a `ded` or a `norm` item of the old system has its
substituted self in the new one. -/
theorem XEqnsVis.constrain {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {u v : Val S α ι τ₀}
    {μ : Subst S α α} {xs : List (Sigma α)}
    (h : XEqnsVis R (Γ₁ ++ XItem.eq u v :: Γ₂)) :
    XEqnsVis R (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) := by
  -- every item but the equality survives, and `substFo` is the map
  have hkeep : ∀ it ∈ Γ₁ ++ XItem.eq u v :: Γ₂, it ≠ XItem.eq u v →
      XItem.substFo μ it ∈ xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ := by
    intro it hit hne
    refine List.mem_append_left _ (List.mem_map.mpr ⟨it, ?_, rfl⟩)
    rcases List.mem_append.mp hit with hc | hc
    · exact List.mem_append_left _ (List.mem_append_left _ hc)
    · rcases List.mem_cons.mp hc with rfl | hc'
      · exact absurd rfl hne
      · exact List.mem_append_left _ (List.mem_append_right _ hc')
  refine h.substFo (μ := μ) (fun τ Zs M N hit => Or.inl ?_) (fun it hit his => ?_)
    (fun υ M t hF => ?_) (fun q hq => ?_)
  · rcases List.mem_append.mp hit with hc | hc
    · obtain ⟨jt, hjt, heq⟩ := List.mem_map.mp hc
      cases jt with
      | eqn Zs₀ M₀ N₀ =>
        rw [XItem.substFo] at heq
        cases heq
        rcases List.mem_append.mp hjt with hd | hd
        · rcases List.mem_append.mp hd with he | he
          · exact List.mem_append_left _ he
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ he)
        · exact absurd hd (by simp)
      | _ => exact absurd heq (by simp [XItem.substFo])
    · obtain ⟨q, -, heq⟩ := List.mem_map.mp hc
      exact absurd heq (by simp)
  · have hsf : XItem.substFo μ it = it := by cases it <;> simp_all [XItem.substFo, XItem.IsEqn]
    exact hsf ▸ hkeep it hit (by cases it <;> simp_all [XItem.IsEqn])
  · rcases mem_xFactsSyn_iff.mp hF with hit | ⟨X, rfl, hit⟩
    · exact XDed.fact (mem_xFactsSyn_iff.mpr (Or.inl (hkeep _ hit (by simp))))
    · exact XDed.fact (mem_xFactsSyn_iff.mpr (Or.inr ⟨X, rfl, hkeep _ hit (by simp)⟩))
  · obtain ⟨p, hp, rfl⟩ := hq
    exact hkeep _ hp (by simp)

/-- **`Imitate` keeps it.** The step replaces a constraint asking for an applied value by the block
of constraints asking for its arguments, and records the public application of their fresh
variables. The fact it removes is the retired constraint's, and the recipe it records derives that
constraint's value by `XDed.app`: the symbol is public — which is the rule's own premise — and each
argument is one of the block's new constraints. So the one thing `of_change_substSo` asks is paid
by the block the step inserts. -/
theorem XEqnsVis.imitate {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {X : α τ₀} {f : S.Op}
    (hf : S.resSort f = τ₀) (hpub : Kinds.Pub f)
    {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hXs : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉
      xVars (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hwf : XSysWF (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (h : XEqnsVis R (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)) :
    XEqnsVis R (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
      (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)) := by
  set t : Val S α ι τ₀ := fun j => Term.app f hf fun i => ts i j with ht
  set M₀ : Term S α τ₀ := Term.app f hf fun i => Term.var (Xs i) with hM₀
  have hXt : XItem.ded X t ∈ Γ₁ ++ XItem.ded X t :: Γ₂ :=
    List.mem_append_right _ (List.mem_cons_self ..)
  -- every item but the retired constraint survives, and `substSo` is the map
  have hkeep : ∀ it ∈ Γ₁ ++ XItem.ded X t :: Γ₂, it ≠ XItem.ded X t →
      XItem.substSo (oneSubst X M₀) it ∈ xSubstSo (oneSubst X M₀)
        (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++ XItem.solSo X M₀ :: Γ₂) := by
    intro it hit hne
    refine List.mem_map.mpr ⟨it, ?_, rfl⟩
    rcases List.mem_append.mp hit with hc | hc
    · exact List.mem_append_left _ (List.mem_append_left _ hc)
    · rcases List.mem_cons.mp hc with rfl | hc'
      · exact absurd rfl hne
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hc')
  -- and each of the block's own constraints is a fact of the new system
  have hblock : ∀ i, XItem.ded (Xs i) (ts i) ∈ xSubstSo (oneSubst X M₀)
      (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++ XItem.solSo X M₀ :: Γ₂) := by
    intro i
    exact List.mem_map.mpr ⟨XItem.ded (Xs i) (ts i),
      List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩)), rfl⟩
  refine h.of_change_substSo (ρ := oneSubst X M₀) (fun Zs hZs => ?_)
    (fun it hit his => ?_) (fun υ Zs M N hit => ?_) (fun υ M u hF => ?_) (fun q hq => ?_)
  · refine soAvoids_oneSubst hwf (mem_xDed_of_mem hXt) hZs fun p hp => ?_
    rw [hM₀, Term.varFinset_app, Finset.mem_biUnion] at hp
    obtain ⟨i, -, hp⟩ := hp
    rw [Term.varFinset_var, Finset.mem_singleton] at hp
    subst hp
    exact fun hc => hXs i (mem_xVars_of_mem_xIntro (mem_xIntro_of_binder hZs hc))
  · exact hkeep it hit (by cases it <;> simp_all [XItem.IsEqn])
  · obtain ⟨jt, hjt, heq⟩ := List.mem_map.mp hit
    cases jt with
    | eqn Zs₀ M₀' N₀ =>
      rw [XItem.substSo] at heq
      cases heq
      refine ⟨M₀', N₀, ?_, rfl, rfl⟩
      rcases List.mem_append.mp hjt with hc | hc
      · rcases List.mem_append.mp hc with hd | hd
        · exact List.mem_append_left _ hd
        · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hd
          exact absurd hi (by simp)
      · rcases List.mem_cons.mp hc with hd | hd
        · exact absurd hd (by simp)
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hd)
    | _ => exact absurd heq (by simp [XItem.substSo])
  · rcases mem_xFactsSyn_iff.mp hF with hit | ⟨Y, rfl, hit⟩
    · refine XDed.fact (mem_xFactsSyn_iff.mpr (Or.inl ?_))
      exact hkeep _ hit (by simp)
    · by_cases hYX : (⟨υ, Y⟩ : Sigma α) = ⟨τ₀, X⟩
      · obtain ⟨rfl, hY'⟩ := Sigma.mk.injEq .. ▸ hYX
        obtain rfl : Y = X := eq_of_heq hY'
        obtain rfl : u = t := ded_val_eq hwf hit hXt
        rw [Term.subst_var, oneSubst_self, hM₀, ht]
        exact XDed.app hf hpub _ _ fun i => xDed_of_ded (hblock i)
      · rw [Term.subst_var, oneSubst_of_ne _ _ _ fun hc => hYX (by rw [hc])]
        exact xDed_of_ded (hkeep _ hit fun hc => hYX (by cases hc; rfl))
  · exact hkeep _ hq (by simp)

/-- **And a rule that resolves a recipe *and* unifies keeps it.** This is `of_change_substSo` and
`substFo` at once, and it is `Project`'s shape: the step records the rule's recipe at the constraint
it retires and applies the unifier that made the two values agree, so neither half on its own can
state what the retired fact pays for. What it asks is `XDed.subst_of_facts`' hypothesis — every fact
of the old system has its recipe, substituted, deriving its value, substituted. -/
theorem XEqnsVis.of_change_subst {Γ Δ : XSystem S α ι} {ρ μ : Subst S α α}
    (hav : ∀ Zs ∈ xBinders Γ, SoAvoids ρ Zs)
    (heqn : ∀ it ∈ Γ, XItem.IsEqn it → XItem.substSo ρ it ∈ Δ)
    (hback : ∀ (τ : S.Srt) (Zs : List (Sigma α)) (M N : Term S α τ),
      XItem.eqn Zs M N ∈ Δ → ∃ M₀ N₀ : Term S α τ,
        XItem.eqn Zs M₀ N₀ ∈ Γ ∧ M = M₀.subst ρ ∧ N = N₀.subst ρ)
    (hmap : ∀ (υ : S.Srt) (M : Term S α υ) (t : Val S α ι υ),
      (⟨υ, M, t⟩ : XFact S α ι) ∈ xFactsSyn Γ →
        XDed (xFactsSyn Δ) (M.subst ρ) (Val.isubst (diag μ) t))
    (hnorms : valImg μ (xNormVals Γ) ⊆ xNormVals Δ)
    (h : XEqnsVis R Γ) : XEqnsVis R Δ := by
  have hsub : ∀ it ∈ xSubstSo ρ Γ, XItem.IsEqn it → it ∈ Δ := by
    intro it hit his
    obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
    refine heqn jt hjt ?_
    cases jt <;> simp_all [XItem.substSo, XItem.IsEqn]
  intro τ Zs M N hit σ hσ
  obtain ⟨M₀, N₀, hΓ, rfl, -⟩ := hback τ Zs M N hit
  obtain ⟨A, t, hAeq, hA, hnbA⟩ := h τ Zs M₀ N₀ hΓ σ hσ
  rw [subst_comm_of_soAvoids (hav Zs ⟨τ, M₀, N₀, hΓ⟩) hσ]
  exact ⟨A.subst ρ, Val.isubst (diag μ) t, (hAeq.substSo hav).mono_eqn hsub,
    XDed.subst_of_facts hmap hA, hnbA.map hnorms⟩

/-- **`Project` keeps it.** The step meets a constraint with an environment rule of the system,
records that rule's recipe at the constraint and applies the unifier that made the two values agree.
The fact it removes is the constraint's, and what pays for it is the rule itself: the recipe
recorded derives the rule's value, and under the unifier that value *is* the constraint's — which is
the rule's own premise `hunif`. The recipe does not move, the constraint's variable not occurring in
it (`hX`), and that is also what makes the avoidance of the equations' binders readable off the
recipe's legality. -/
theorem XEqnsVis.project {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {X : α τ₀} {t : Val S α ι τ₀}
    {M : Term S α τ₀} {f : S.Op} (hf : S.resSort f = τ₀)
    (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)) {μ : Subst S α α}
    {xs : List (Sigma α)}
    (hrule : XRule (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) M t)
    (hleg : XRecipeOpen Γ₁ M) (hX : (⟨τ₀, X⟩ : Sigma α) ∉ M.varFinset)
    (hunif : Val.isubst (diag μ) t = Val.isubst (diag μ) (fun j => Term.app f hf fun i => ts i j))
    (hwf : XSysWF (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (h : XEqnsVis R (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)) :
    XEqnsVis R (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
      ++ xRecordsFo xs μ) := by
  set tt : Val S α ι τ₀ := fun j => Term.app f hf fun i => ts i j with htt
  have hXt : XItem.ded X tt ∈ Γ₁ ++ XItem.ded X tt :: Γ₂ :=
    List.mem_append_right _ (List.mem_cons_self ..)
  -- the recipe the step records does not move
  have hMfix : M.subst (oneSubst X M) = M :=
    Term.subst_eq_self_of_eq_var fun p hp =>
      oneSubst_of_ne X M p.2 fun hc => hX (by rw [← hc]; exact hp)
  -- every item but the retired constraint survives, carrying both substitutions
  have hkeep : ∀ it ∈ Γ₁ ++ XItem.ded X tt :: Γ₂, it ≠ XItem.ded X tt →
      XItem.substFo μ (XItem.substSo (oneSubst X M) it) ∈
        xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++ xRecordsFo xs μ := by
    intro it hit hne
    refine List.mem_append_left _ (List.mem_map.mpr ⟨XItem.substSo (oneSubst X M) it,
      List.mem_map.mpr ⟨it, ?_, rfl⟩, rfl⟩)
    rcases List.mem_append.mp hit with hc | hc
    · exact List.mem_append_left _ hc
    · rcases List.mem_cons.mp hc with rfl | hc'
      · exact absurd rfl hne
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hc')
  refine h.of_change_subst (ρ := oneSubst X M) (μ := μ) (fun Zs hZs => ?_)
    (fun it hit his => ?_) (fun υ Zs N₁ N₂ hit => ?_) (fun υ N u hF => ?_) (fun q hq => ?_)
  · refine soAvoids_oneSubst hwf (mem_xDed_of_mem hXt) hZs fun p hp => ?_
    rcases hleg.2 hp with hpar | hded
    · refine fun hc => not_mem_xPars_of_binder hwf hZs hc ?_
      rw [show Γ₁ ++ XItem.ded X tt :: Γ₂ = Γ₁ ++ [XItem.ded X tt] ++ Γ₂ by simp,
        xPars_append, xPars_append]
      exact Or.inl (Or.inl hpar)
    · refine fun hc => not_mem_xDed_of_binder hwf hZs hc ?_
      rw [show Γ₁ ++ XItem.ded X tt :: Γ₂ = Γ₁ ++ [XItem.ded X tt] ++ Γ₂ by simp,
        xDed_append, xDed_append]
      exact Or.inl (Or.inl hded)
  · have hsf : XItem.substFo μ (XItem.substSo (oneSubst X M) it)
        = XItem.substSo (oneSubst X M) it := by
      cases it <;> simp_all [XItem.substSo, XItem.substFo, XItem.IsEqn]
    exact hsf ▸ hkeep it hit (by cases it <;> simp_all [XItem.IsEqn])
  · rcases List.mem_append.mp hit with hc | hc
    · obtain ⟨jt, hjt, heq⟩ := List.mem_map.mp hc
      obtain ⟨kt, hkt, rfl⟩ := List.mem_map.mp hjt
      cases kt with
      | eqn Zs₀ M₀ N₀ =>
        rw [XItem.substSo, XItem.substFo] at heq
        cases heq
        refine ⟨M₀, N₀, ?_, rfl, rfl⟩
        rcases List.mem_append.mp hkt with hd | hd
        · exact List.mem_append_left _ hd
        · rcases List.mem_cons.mp hd with hd' | hd'
          · exact absurd hd' (by simp)
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hd')
      | _ => exact absurd heq (by simp [XItem.substSo, XItem.substFo])
    · obtain ⟨q, -, heq⟩ := List.mem_map.mp hc
      exact absurd heq (by simp)
  · rcases mem_xFactsSyn_iff.mp hF with hit | ⟨Y, rfl, hit⟩
    · refine XDed.fact (mem_xFactsSyn_iff.mpr (Or.inl ?_))
      exact hkeep _ hit (by simp)
    · by_cases hYX : (⟨υ, Y⟩ : Sigma α) = ⟨τ₀, X⟩
      · obtain ⟨rfl, hY'⟩ := Sigma.mk.injEq .. ▸ hYX
        obtain rfl : Y = X := eq_of_heq hY'
        obtain rfl : u = tt := ded_val_eq hwf hit hXt
        rw [Term.subst_var, oneSubst_self, ← hunif]
        refine XDed.fact (mem_xFactsSyn_iff.mpr (Or.inl ?_))
        have := hkeep _ hrule (by simp)
        rwa [XItem.substSo, XItem.substFo, hMfix] at this
      · rw [Term.subst_var, oneSubst_of_ne _ _ _ fun hc => hYX (by rw [hc])]
        refine XDed.fact (mem_xFactsSyn_iff.mpr (Or.inr ⟨Y, rfl, ?_⟩))
        exact hkeep _ hit fun hc => hYX (by cases hc; rfl)
  · obtain ⟨q, hq', rfl⟩ := hq
    exact hkeep _ hq' (by simp)

/-- **`Narrowing` keeps it.** The step replaces the redex throughout the system, appends the
normalisation conditions on the replacement's arguments and applies the unifier. Its equations are
the ones the system had, both ways round (`mem_eqn_narrowing`, `eqn_mem_of_narrowing`), so the
witness' recipe does not move at all; and its value does not move either, which is the one thing to
see: the value is one `Φ^𝒩` keeps, so the redex is no subterm of it
(`not_mem_subterms_of_normBased`, read against the rule's own premise that no normalisation
condition contains the redex), and `XDed.narrows_of_facts` then carries the whole derivation. What
is left is the unifier, which is `XDed.substFo_of_facts`, and the normalisation conditions, which
the replacement leaves alone and the unifier substitutes. -/
theorem XEqnsVis.narrowing {Γ Γ' : XSystem S α ι} {ρ₀ : ElemRepl S α}
    {l : Term S α (S.resSort ρ₀.head)} {μ : Subst S α α} {xs : List (Sigma α)}
    (hR : (⟨S.resSort ρ₀.head, l, ρ₀.target⟩ : Rule S α) ∈ R)
    (hunif : (Term.app ρ₀.head rfl ρ₀.args).subst μ = l.subst μ)
    (hnorm : ∀ (υ : S.Srt) (t : Val S α ι υ), XItem.norm t ∈ Γ → ∀ i : ι,
      (⟨S.resSort ρ₀.head, Term.app ρ₀.head rfl ρ₀.args⟩ : (ω : S.Srt) × Term S α ω)
        ∉ (t i).subterms)
    (hnar : List.Forall₂ (XItem.Narrows ρ₀) Γ Γ')
    (h : XEqnsVis R Γ) :
    XEqnsVis R (xSubstFo μ (Γ' ++ xNorms ρ₀) ++ xRecordsFo xs μ) := by
  intro τ Zs M N hit σ hσ
  obtain ⟨A, t, hAeq, hA, hnbA⟩ := h τ Zs M N (eqn_mem_of_narrowing hnar hit) σ hσ
  -- the value the witness derives hides no redex, so neither does any fact the derivation uses
  have hno := fun i => not_mem_subterms_of_normBased hR hunif hnorm hnbA i
  have hmid : XDed (xFactsSyn (Γ' ++ xNorms ρ₀)) A t := by
    refine XDed.narrows_of_facts (ρ₀ := ρ₀) (fun υ P u hF hnou => ?_) hA hno
    rcases mem_xFactsSyn_iff.mp hF with hitu | ⟨Y, rfl, hitu⟩
    · obtain ⟨jt, hjt, hnarrow⟩ := forall₂_narrows_mem' hnar _ hitu
      obtain ⟨u', rfl, hrep⟩ := hnarrow.know_fwd
      have hfix : u' = u := funext fun i => eq_of_synReplaces (hrep i) (hnou i)
      subst hfix
      exact mem_xFactsSyn_iff.mpr (Or.inl (List.mem_append_left _ hjt))
    · obtain ⟨jt, hjt, hnarrow⟩ := forall₂_narrows_mem' hnar _ hitu
      obtain ⟨u', rfl, hrep⟩ := hnarrow.ded_fwd
      have hfix : u' = u := funext fun i => eq_of_synReplaces (hrep i) (hnou i)
      subst hfix
      exact mem_xFactsSyn_iff.mpr (Or.inr ⟨Y, rfl, List.mem_append_left _ hjt⟩)
  refine ⟨A, Val.isubst (diag μ) t, hAeq.mono_eqn (fun it hit' his => ?_),
    XDed.substFo_of_facts (fun υ P u hF => ?_) hmid, hnbA.map (fun q hq => ?_)⟩
  · cases it with
    | eqn Zs₀ M₀ N₀ => exact mem_eqn_narrowing hnar hit'
    | _ => exact absurd his (by simp [XItem.IsEqn])
  · rcases mem_xFactsSyn_iff.mp hF with hitu | ⟨Y, rfl, hitu⟩
    · exact .fact (mem_xFactsSyn_iff.mpr (Or.inl (List.mem_append_left _
        (List.mem_map.mpr ⟨XItem.know P u, hitu, rfl⟩))))
    · exact .fact (mem_xFactsSyn_iff.mpr (Or.inr ⟨Y, rfl, List.mem_append_left _
        (List.mem_map.mpr ⟨XItem.ded Y u, hitu, rfl⟩)⟩))
  · obtain ⟨q₀, hq₀, rfl⟩ := hq
    obtain ⟨jt, hjt, hnarrow⟩ := forall₂_narrows_mem' hnar _ hq₀
    cases hnarrow with
    | norm t₀ =>
      exact List.mem_append_left _ (List.mem_map.mpr ⟨XItem.norm q₀.2,
        List.mem_append_left _ hjt, rfl⟩)

/-- **`Context-1` keeps it.** The step inserts a block and substitutes, so the equations the system
had are carried by `substFo`; what the rule has to answer for is the **one equation the block
records**, between the recipe for the redex and the recipe for the reduct. Its witness is the second
side, and the block itself supplies both halves: the environment rule the step derives *is* the fact
that derives that recipe, and the rule's condition on its right-hand side — a strict subterm of
one of the matched terms — puts it under `XNormBased`'s first clause, the matched terms'
normalisation conditions standing in the same block. -/
theorem XEqnsVis.context₁ {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀}
    {d : Decomp l} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp rcp' : Subst S (Hole S α) α} {μ : Subst S α α} {xs : List (Sigma α)}
    (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : (υ : S.Srt) × Term S α υ) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : (υ : S.Srt) × Term S α υ) ≠ ⟨q.1, q.2⟩))
    (havoid' : ∀ p ∈ (d.ctx.subst rcp').varFinset, p ∉ d.binders Ys)
    (h : XEqnsVis R (Γ₁ ++ Γ₂)) :
    XEqnsVis R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) := by
  -- an item of the block, substituted, is an item of the target
  have hblk : ∀ it ∈ d.block₁ (ι := ι) Ys rcp rcp' r,
      XItem.substFo μ it ∈ xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ :=
    fun it hit => List.mem_append_left _ (List.mem_map.mpr ⟨it,
      List.mem_append_left _ (List.mem_append_right _ hit), rfl⟩)
  -- and so is an item the system already had
  have hold : ∀ it ∈ Γ₁ ++ Γ₂,
      XItem.substFo μ it ∈ xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ := by
    intro it hit
    refine List.mem_append_left _ (List.mem_map.mpr ⟨it, ?_, rfl⟩)
    rcases List.mem_append.mp hit with hc | hc
    · exact List.mem_append_left _ (List.mem_append_left _ hc)
    · exact List.mem_append_right _ hc
  -- the rule the step derives is the fact that derives the equation's second side
  have hknow : XItem.know (d.ctx.subst rcp') (Val.isubst (diag μ) (fun _ : ι => r)) ∈
      xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ :=
    hblk _ (List.mem_append_right _ (List.mem_cons_self ..))
  -- and the reduct is a value `Φ^𝒩` keeps
  have hnbr : XNormBased R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
      (Val.isubst (diag μ) (fun _ : ι => r)) := by
    obtain ⟨q, hq, hsub, -⟩ := hr
    have hnq : XItem.norm (Val.isubst (diag μ) (fun _ : ι => q.2)) ∈
        xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ :=
      hblk _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨q, hq, rfl⟩)))
    refine XNormBased.sub (t := Val.isubst (diag μ) (fun _ : ι => q.2))
      (Or.inl fun p hp i => ?_) fun i => ?_
    · obtain rfl := hp
      exact mem_termSubs_self hnq i
    · rw [isubst_diag_apply, isubst_diag_apply]
      exact Term.mem_subterms_subst μ hsub
  refine h.substFo (μ := μ) (fun τ Zs M N hit => ?_) (fun it hit his => ?_)
    (fun υ P u hF => ?_) (fun q hq => ?_)
  -- the equations: the ones the system had, or the one the block records
  · rcases List.mem_append.mp hit with hc | hc
    · obtain ⟨jt, hjt, heq⟩ := List.mem_map.mp hc
      cases jt with
      | eqn Zs₀ M₀ N₀ =>
        rw [XItem.substFo] at heq
        cases heq
        rcases List.mem_append.mp hjt with hd | hd
        · rcases List.mem_append.mp hd with he | he
          · exact Or.inl (List.mem_append_left _ he)
          · rcases List.mem_append.mp he with hg | hg
            · rcases List.mem_append.mp hg with hk | hk
              · obtain ⟨q, -, hq⟩ := List.mem_map.mp hk
                exact absurd hq (by simp)
              · obtain ⟨q, -, hq⟩ := List.mem_map.mp hk
                exact absurd hq (by simp)
            · rcases List.mem_cons.mp hg with hk | hk
              · exact absurd hk (by simp)
              · rcases List.mem_cons.mp hk with hk' | hk'
                · cases hk'
                  refine Or.inr fun σ hσ => ⟨d.ctx.subst rcp',
                    Val.isubst (diag μ) (fun _ : ι => r), ?_,
                    XDed.fact (mem_xFactsSyn_iff.mpr (Or.inl hknow)), hnbr⟩
                  have hstep := XEqv.step (Γ := xSubstFo μ
                      (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
                    (Zs := d.binders Ys) (M := d.ctx.subst rcp) (N := d.ctx.subst rcp')
                    (by rw [show XItem.eqn (ι := ι) (d.binders Ys) (d.ctx.subst rcp)
                          (d.ctx.subst rcp') = XItem.substFo μ (XItem.eqn (d.binders Ys)
                          (d.ctx.subst rcp) (d.ctx.subst rcp')) from rfl]
                        exact hblk _ (List.mem_append_right _ (List.mem_cons_of_mem _
                          (List.mem_cons_self ..))))
                    σ (fun υ y hy => hσ.1 ⟨υ, y⟩ hy)
                  rw [Term.subst_eq_self_of_eq_var (t := d.ctx.subst rcp') (ρ := σ)
                    fun q hq => hσ.1 q (havoid' q hq)] at hstep
                  exact hstep.symm
                · exact absurd hk' (by simp)
        · exact Or.inl (List.mem_append_right _ hd)
      | _ => exact absurd heq (by simp [XItem.substFo])
    · obtain ⟨q, -, heq⟩ := List.mem_map.mp hc
      exact absurd heq (by simp)
  -- an equation of the old system is itself under the substitution
  · have hsf : XItem.substFo μ it = it := by
      cases it <;> simp_all [XItem.substFo, XItem.IsEqn]
    exact hsf ▸ hold it hit
  -- the facts and the normalisation conditions travel with the substitution
  · rcases mem_xFactsSyn_iff.mp hF with hitu | ⟨Y, rfl, hitu⟩
    · exact .fact (mem_xFactsSyn_iff.mpr (Or.inl (hold _ hitu)))
    · exact .fact (mem_xFactsSyn_iff.mpr (Or.inr ⟨Y, rfl, hold _ hitu⟩))
  · obtain ⟨q₀, hq₀, rfl⟩ := hq
    exact hold _ hq₀

/-! ### And the travel along a derivation

The nine shapes above are stated at the system decompositions the rules' own constructors produce,
so what is left is the dispatch: a step of the procedure is one of them. Two cases do not close
from the rule's premises, and they are named rather than assumed silently — `Discard`'s, where the
value of the rule retired has to be one `Φ^𝒩` keeps (finding 154), and `Context-2`'s, where the
invariant's third component asks more than the rule gives (finding 158).
-/

/-- **What the travel owes at a step.** Both clauses are conditions on *this* step: the first says
the rule a `Discard` retires carried a value `Φ^𝒩` keeps, the second asks the invariant outright at
a `Context-2` step's target, which is where its third component fails.

Neither is an invariant, and the first is outright **false** in general: an initial system carries
no `norm` item, so `XNormBased` collapses there to "closed and
reduced", and a frame publishing one non-ground value twice — `w₁ ▷ enc(x,k); w₂ ▷ enc(x,k)` —
admits a `Discard` of the second rule at `w₁` whose retired value is neither. So the two clauses are
one open end: what the criterion needs is not `XNormBased` of the derived value but that **some**
value the frame derives the closed side to be normal *under the solution*, and the restatement is
what would discharge both.

Neither clause is owed by the *chapter*, though. `prop:syst_resolus`(2) puts its witness at the
initial `Σ₀`, where no normalisation condition stands, and the thesis' remark after the proposition
says a witness at `Σ` does not exist in general — a `Discard` equation's sides may compute a
reducible value. So what these two clauses stand between is `xEqnsVis_of_transStar` and the
*stronger* reading of the forward half, not the one the chapter states
(`exists_sol_not_sol_of_eqn`). -/
structure XEqnsVisOwed (R : Rules S α) (Γ Δ : XSystem S α ι) : Prop where
  /-- `Discard`: the retired rule's value is one `Φ^𝒩` keeps. -/
  disc : ∀ (Γ₁ Γ₂ : XSystem S α ι) (τ : S.Srt) (M N : Term S α τ) (t : Val S α ι τ),
    Γ = Γ₁ ++ XItem.know M t :: Γ₂ → Δ = Γ₁ ++ XItem.eqn [] N M :: Γ₂ → XNormBased R Δ t
  /-- `Context-2`: the invariant at its target. -/
  ctx₂ : XContext₂Step R Γ Δ → XEqnsVis R Δ

/-- **`Ψ`'s visibility travels across a step**, given what the step owes. -/
theorem xEqnsVis_of_trans {Γ Δ : XSystem S α ι} (hwf : XSysWF Γ)
    (howed : XEqnsVisOwed R Γ Δ) (hstep : XTrans R Γ Δ) (h : XEqnsVis R Γ) : XEqnsVis R Δ := by
  cases hstep with
  | pre hs =>
    cases hs with
    | coalesce hne => exact h.coalesce hne hwf
    | imitate hf hpub Xs ts hXs hXsnd => exact h.imitate hf hpub hXs hwf
    | project hf ts hrule hleg hX hcovt hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars hmgu =>
      exact h.project hf ts hrule hleg hX hunif hwf
  | main hm =>
    cases hm with
    | narrowing hR hl hrvars hunif hnar hμ hsupp hxs hnorm hxsnd hxsfresh hμimg hvfo hlfresh
        ht₀vars hμvars hmgu ht₀st =>
      exact h.narrowing hR hunif hnorm hnar
    | constrain hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars hmgu => exact h.constrain
    | relate X₀ hrule hX₀ => exact h.relate
    | discard hded hN hprec => exact h.discard hded (howed.disc _ _ _ _ _ _ rfl rfl)
    | @context₁ Γ₁ Γ₂ τ₀ l r hR d hproper hr rcp rcp' zc tv Ys hrules hfresh hsame hzpub hzc
        hzfix μ xs hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh
        hμvars hmgu hμfix =>
      -- the second side mentions no binder: at an `ls` hole its recipe is legal, so its variables
      -- are the system's, which the binders are fresh for; at a `ys` hole it is that hole's own
      -- name, which the `zs` holes' names are not; and at a `zs` hole it is a closed constant
      refine h.context₁ hr fun p hp hc => ?_
      obtain ⟨q', hq'z, hq'p⟩ := List.mem_map.mp hc
      obtain ⟨q, hq, hpq⟩ := exists_holeIn_of_mem_varFinset d.ctx hp
      rcases List.mem_append.mp (d.mem_pars_of_holeIn hq) with hqlsys | hqzs
      · rw [hsame q hqlsys] at hpq
        rcases List.mem_append.mp hqlsys with hqls | hqys
        · refine hYnew q' (List.mem_append_right _ hq'z) (Or.inl (Or.inl ?_))
          rw [hq'p]
          refine xVars_mono (fun it hit => List.mem_append_left _ hit) ?_
          rcases (hleg q hqls).2 (Finset.mem_coe.mpr hpq) with hpar | hded
          · exact mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xPars_subset_xBound _ hpar))
          · exact mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ hded))
        · rw [hfresh q (List.mem_append_left _ hqys), Term.varFinset_var,
            Finset.mem_singleton] at hpq
          have hqq' : q = q' := hYinj q (List.mem_append_left _ hqys) q'
            (List.mem_append_right _ hq'z) (by rw [← hpq, ← hq'p])
          subst hqq'
          exact (List.nodup_append.mp d.nodup).2.2 q hqlsys q hq'z rfl
      · rw [(hzpub q hqzs).2, varFinset_cstTerm] at hpq
        exact absurd hpq (Finset.notMem_empty p)
    | @context₂ Γ₁ Γ₂ τ₀ l r hR d hproper ctx' hpub' hinst' hvars' rcp tv Ys hrules hfresh μ xs
        hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars hmgu
        hμfix =>
      exact howed.ctx₂ (XContext₂Step.mk hR d hproper ctx' hpub' hinst' hvars' rcp Ys
        hrules hfresh hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo
        hqfresh hμvars hmgu hμfix)

/-- **And the invariant gives the forward half exactly what it asks.** The forward half names three
conditions on the witness' recipe, and two of them are this: the frame **under the solution**
derives it (`hAded`) and the value is in normal form (`hAnorm`); the third is its legality, which is
decided separately. So the syntactic invariant is the right object to carry along a derivation, and
this is where it is spent — the two transfers to the solution level being `xDed_inst_of_xFactsSyn`
and `normal_isubst_of_normBased`.

The recipe arrives as `Aρ` rather than `A` because a recipe is read in the solution's frame, where
the second-order variables are the ones `ρ` resolves; the `⋈`-class is read at the equation as
written, which is where `Discard` put it. -/
theorem XEqnsVis.atSol {Γ : XSystem S α ι} {E : Rules S α} {rc : Subst S α α}
    {lv : ∀ υ : S.Srt, α υ → Val S α ι υ} (h : XEqnsVis R Γ) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ)
    (hdiag : ∀ {υ : S.Srt} (u : Val S α ι υ), XItem.norm u ∈ Γ → ∀ i j : ι, u i = u j)
    {τ : S.Srt} {Zs : List (Sigma α)} {M N : Term S α τ} (hit : XItem.eqn Zs M N ∈ Γ)
    {σ : Subst S α α} (hσ : SoCloses σ Zs) :
    ∃ (A : Term S α τ) (v : Val S α ι τ), XEqv Γ A (M.subst σ) ∧
      XDed (xFacts rc lv Γ) (A.subst rc) v ∧ ∀ i : ι, Normal R (v i) := by
  obtain ⟨A, t, heq, hded, hnb⟩ := h τ Zs M N hit σ hσ
  exact ⟨A, Val.isubst lv t, heq, xDed_inst_of_xFactsSyn hrc hsat hded,
    fun i => normal_isubst_of_normBased hsat hdiag hnb i⟩

/-- **The invariants travel across a step of the procedure**, which is the two cases of `XTrans`
read off `XSysOk`'s own lemmas. -/
theorem XSysOk.trans {Γ Δ : XSystem S α ι} (h : XSysOk Γ) (hstep : XTrans R Γ Δ) : XSysOk Δ := by
  cases hstep with
  | pre hs => exact h.step hs
  | main hm => exact h.mainStep hm

/-- **And along a derivation.** -/
theorem XSysOk.transStar {Γ Λ : XSystem S α ι} (h : XSysOk Γ) (hder : XTransStar R Γ Λ) :
    XSysOk Λ := by
  induction hder with
  | refl => exact h
  | tail _ hstep ih => exact ih.trans hstep

/-- **`Ψ`'s visibility is an invariant of a derivation**, given what each step owes: the value a
`Discard` retires and a `Context-2` step's own equation. This is the travel the forward half's
second piece asks for, with the two open ends named rather than assumed silently. -/
theorem xEqnsVis_of_transStar {Γ Λ : XSystem S α ι} (hok : XSysOk Γ)
    (howed : ∀ Δ Θ : XSystem S α ι, XTransStar R Γ Δ → XTrans R Δ Θ → XEqnsVisOwed R Δ Θ)
    (hder : XTransStar R Γ Λ) (hvis : XEqnsVis R Γ) : XEqnsVis R Λ := by
  induction hder with
  | refl => exact hvis
  | @tail Δ Θ hd hstep ih =>
    exact xEqnsVis_of_trans (hok.transStar hd).wf (howed Δ Θ hd hstep) hstep ih

end Travel

/-! ## `prop:syst_resolus`(2)'s backward half: the step positivity pays for

¬(2) ⇒ ¬(1) ends by transporting `Σ'`'s canonical solution along a replacement of free constants:
"par stabilité de `E` par remplacement des symboles libres, sachant que `θ₀,λ₀' ⊨ Σ'` et vu la forme
de `Σ'` (initial, **positif**), on en déduit `θ, λ' ⊨ Σ'`" (procedure.tex:703–709). This is that
step, and the parenthetical is where the hypothesis is spent: an equality between values survives
the replacement (`conv_replaceConsts`) and a *dis*equality does not, so the system must carry
none. -/

section Backward

variable [Kinds S] [DecidableEq (Sigma α)] [∀ υ : S.Srt, Infinite (α υ)] {E : Rules S α}
  {g : ∀ f : S.Op, Option (Term S α (S.resSort f))} {θ θ₀ : Subst S α α}

/-- **A positive system's solutions survive a replacement of free constants**, one `λ` being the
`g`-image of the other up to `=ᴱ`. Two things the replacement does not give and that have to come
from elsewhere: the recipes' legality — in the thesis, from `θ` being a well-formed solution of
`Σ` — and that the system's own terms avoid the constants being replaced, which is what their being
**fresh** means. -/
theorem sol_of_conv_replaceConsts_of_positive (hfree : ∀ f, Replaced g f → FreeSem E f) :
    ∀ Γ : CSystem S α ι, PositiveSys Γ → Sol E Γ θ₀ →
      (∀ (Γ₁ Γ₂ : CSystem S α ι) (υ : S.Srt) (z : α υ), Γ = Γ₁ ++ Item.ded z :: Γ₂ →
        Recipe Γ₁ (θ υ z)) →
      (∀ Γ₁ Γ₂ : CSystem S α ι, Γ = Γ₁ ++ Γ₂ → ∀ (υ : S.Srt) (z : α υ) (i : ι),
        Conv E (fo θ Γ₁ υ z i) (replaceConsts g (fo θ₀ Γ₁ υ z i))) →
      (∀ (υ : S.Srt) (u v : Val S α ι υ), Item.eq u v ∈ Γ → ∀ i : ι,
        ¬ OccursAny (Replaced g) (u i) ∧ ¬ OccursAny (Replaced g) (v i)) →
      Sol E Γ θ := by
  intro Γ
  induction Γ using List.reverseRecOn with
  | nil => intro _ _ _ _ _; simp
  | append_singleton Γ it ih =>
    intro hpos hsol hrec heqv hocc
    obtain ⟨hsol', hit⟩ := Sol_snoc.mp hsol
    have hval : ∀ {υ : S.Srt} (u : Val S α ι υ) (i : ι), ¬ OccursAny (Replaced g) (u i) →
        Conv E (Val.isubst (fo θ Γ) u i)
          (replaceConsts g (Val.isubst (fo θ₀ Γ) u i)) := by
      intro υ u i hu
      change Conv E ((u i).subst fun ν z => fo θ Γ ν z i)
        (replaceConsts g ((u i).subst fun ν z => fo θ₀ Γ ν z i))
      rw [replaceConsts_subst hu]
      exact conv_subst_congr fun q _ => heqv Γ [it] rfl q.1 q.2 i
    refine Sol_snoc.mpr ⟨ih (fun jt hjt => hpos jt (List.mem_append_left _ hjt)) hsol'
      (fun Γ₁ Γ₂ υ z hdec => hrec Γ₁ (Γ₂ ++ [it]) υ z (by rw [hdec]; simp))
      (fun Γ₁ Γ₂ hdec => heqv Γ₁ (Γ₂ ++ [it]) (by rw [hdec]; simp))
      (fun υ u v hmem => hocc υ u v (List.mem_append_left _ hmem)), ?_⟩
    cases it with
    | pub w t => exact trivial
    | ded z => exact hrec Γ [] _ z rfl
    | eq u v =>
      intro i
      obtain ⟨hu, hv⟩ :=
        hocc _ u v (List.mem_append_right _ (List.mem_cons_self ..)) i
      refine Relation.EqvGen.trans _ _ _ (hval u i hu) ?_
      refine Relation.EqvGen.trans _ _ _ (conv_replaceConsts hfree (hit i)) ?_
      exact Relation.EqvGen.symm _ _ (hval v i hv)
    | neq u v =>
      exact absurd rfl (hpos _ (List.mem_append_right _ (List.mem_cons_self ..)) _ u v)


end Backward

/-! ### The induction along the other system

With the three steps in hand the half is an induction along `Σ'`, maintaining `λ'(y) =ᴱ κ(λ₀'(y))`
for the replacement read in the new frame. The `pub` step is the invariant carried through the
frame's own values; the `ded` step is where the other two go, and it enters here as a hypothesis so
that the induction and its step can be read apart. -/

section Induction

variable [DecidableEq (Sigma α)] {E : Rules S α} {θ θ₀ : Subst S α α}
  {g : ∀ f : S.Op, Option (Term S α (S.resSort f))}

/-- **The invariant transports along a term the constants do not occur in.** Both halves of the
induction's step are this: a value of the frame, and a recipe of the assignment. -/
theorem conv_subst_fo_of_invariant {Γ : CSystem S α ι}
    (hC : ∀ (υ : S.Srt) (z : α υ) (j : ι),
      Conv E (fo θ Γ υ z j) (replaceConsts g (fo θ₀ Γ υ z j)))
    {τ : S.Srt} {N : Term S α τ} (hN : ¬ OccursAny (Replaced g) N) (i : ι) :
    Conv E (N.subst fun υ z => fo θ Γ υ z i)
      (replaceConsts g (N.subst fun υ z => fo θ₀ Γ υ z i)) := by
  rw [replaceConsts_subst hN]
  exact conv_subst_congr fun q _ => hC q.1 q.2 i

/-- **The backward half's induction**, with its `ded` step as a hypothesis. -/
theorem conv_fo_replaceConsts :
    ∀ Γ : CSystem S α ι,
      (∀ (υ : S.Srt) (w : α υ) (t : Val S α ι υ), Item.pub w t ∈ Γ → ∀ i : ι,
        ¬ OccursAny (Replaced g) (t i)) →
      (∀ (Γ₁ Γ₂ : CSystem S α ι) (υ : S.Srt) (z : α υ), Γ = Γ₁ ++ Item.ded z :: Γ₂ →
        (∀ (ν : S.Srt) (y : α ν) (j : ι),
          Conv E (fo θ Γ₁ ν y j) (replaceConsts g (fo θ₀ Γ₁ ν y j))) →
        ∀ i : ι, Conv E (dsubst (fo θ Γ₁) (θ υ z) i)
          (replaceConsts g (dsubst (fo θ₀ Γ₁) (θ₀ υ z) i))) →
      ∀ (υ : S.Srt) (z : α υ) (i : ι),
        Conv E (fo θ Γ υ z i) (replaceConsts g (fo θ₀ Γ υ z i)) := by
  intro Γ
  induction Γ using List.reverseRecOn with
  | nil =>
    intro _ _ υ z i
    rw [fo_nil]
    change Conv E (Term.var z) (replaceConsts g (Term.var z))
    rw [replaceConsts_var]
    exact Relation.EqvGen.refl _
  | append_singleton Γ it ih =>
    intro hocc hded υ z i
    have ihΓ := ih (fun υ' w t hmem => hocc υ' w t (List.mem_append_left _ hmem))
      (fun Γ₁ Γ₂ υ' z' hdec => hded Γ₁ (Γ₂ ++ [it]) υ' z' (by rw [hdec]; simp))
    cases it with
    | pub w t =>
      rw [fo_append_pub, fo_append_pub]
      by_cases hzw : (⟨υ, z⟩ : Sigma α) = ⟨_, w⟩
      · obtain ⟨rfl, hz⟩ := Sigma.mk.injEq .. ▸ hzw
        cases eq_of_heq hz
        rw [updSubst_self, updSubst_self]
        exact conv_subst_fo_of_invariant ihΓ
          (hocc _ z t (List.mem_append_right _ (List.mem_cons_self ..)) i) i
      · rw [updSubst_of_ne _ _ _ _ hzw, updSubst_of_ne _ _ _ _ hzw]
        exact ihΓ υ z i
    | ded z₀ =>
      rw [fo_append_ded, fo_append_ded]
      by_cases hzz : (⟨υ, z⟩ : Sigma α) = ⟨_, z₀⟩
      · obtain ⟨rfl, hz⟩ := Sigma.mk.injEq .. ▸ hzz
        cases eq_of_heq hz
        rw [updSubst_self, updSubst_self]
        exact hded Γ [] _ z rfl ihΓ i
      · rw [updSubst_of_ne _ _ _ _ hzz, updSubst_of_ne _ _ _ _ hzz]
        exact ihΓ υ z i
    | eq u v => rw [fo_append_eq, fo_append_eq]; exact ihΓ υ z i
    | neq u v => rw [fo_append_neq, fo_append_neq]; exact ihΓ υ z i

/-- **The computation the `ded` step turns on.** On the left, the canonical recipe is evaluated in
the old frame and the constants are then replaced; on the right, the constants are first sent back
to their second-order variables, read under the other solution, and the whole evaluated in the new
frame. The two agree because the replacement *is* the second route read at each constant — the
replacement being read in the frame of `λ'` and not of `λ₀'` — and because the invariant relates the
two frames at the parameters. -/
theorem conv_replaceConsts_subst_replaceConsts
    {ρ₂ : ∀ f : S.Op, Option (Term S α (S.resSort f))}
    {lv' lv₀' : ∀ υ : S.Srt, α υ → Val S α ι υ} {rc : Subst S α α} (i : ι)
    (hdom : ∀ f : S.Op, ρ₂ f = none → g f = none)
    (harity : ∀ f : S.Op, Replaced ρ₂ f → S.arity f = 0)
    (hcst : ∀ (f : S.Op) (M : Term S α (S.resSort f)), ρ₂ f = some M →
      g f = some ((M.subst rc).subst fun υ z => lv' υ z i))
    (hpar : ∀ (υ : S.Srt) (w : α υ), Conv E (replaceConsts g (lv₀' υ w i)) (lv' υ w i)) :
    ∀ {τ : S.Srt} (A : Term S α τ), (∀ p ∈ A.varFinset, rc p.1 p.2 = Term.var p.2) →
      Conv E (replaceConsts g (A.subst fun υ z => lv₀' υ z i))
        (((replaceConsts ρ₂ A).subst rc).subst fun υ z => lv' υ z i)
  | _, .var w, hA => by
    rw [Term.subst_var, replaceConsts_var, Term.subst_var, hA ⟨_, w⟩ (by simp), Term.subst_var]
    exact hpar _ w
  | _, .app f hf ts, hA => by
    cases hρ : ρ₂ f with
    | none =>
      rw [Term.subst_app, replaceConsts_app_none (hdom f hρ), replaceConsts_app_none hρ,
        Term.subst_app, Term.subst_app]
      refine conv_congr fun k => ?_
      exact conv_replaceConsts_subst_replaceConsts i hdom harity hcst hpar (ts k) fun p hp =>
        hA p (by rw [Term.varFinset_app]; exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hp⟩)
    | some M =>
      have h0 : S.arity f = 0 := harity f (by rw [Replaced, hρ]; simp)
      have hvar : (Term.app f hf ts).varFinset = ∅ := by
        rw [Term.varFinset_app]
        refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
        obtain ⟨k, -, -⟩ := Finset.mem_biUnion.mp hp
        exact (Fin.cast h0 k).elim0
      subst hf
      rw [Term.subst_eq_self_of_eq_var_empty hvar,
        replaceConsts_app_some (hcst f M hρ) rfl, replaceConsts_app_some hρ rfl]
      exact Relation.EqvGen.refl _

/-- **The `ded` step of the backward half's induction, assembled.** Four things in a row: the
invariant at the assignment's own recipe, the link between `θ` and `λ` under the replacement
(`conv_xEval_of_xLinked`, through the `fo`/`xEval` bridge), the invariant again at `λ`'s recipe —
which the constants do not occur in — and the computation above, which is where the replacement's
being read in the *new* frame pays off. -/
theorem conv_dsubst_ded_step [∀ υ : S.Srt, Infinite (α υ)] {Γ₁ : CSystem S α ι}
    {ρ₂ : ∀ f : S.Op, Option (Term S α (S.resSort f))} {rc : Subst S α α}
    {υ : S.Srt} {z : α υ} {N : Term S α υ} (i : ι)
    (hfree : ∀ f : S.Op, Replaced g f → FreeSem E f)
    (hC : ∀ (ν : S.Srt) (y : α ν) (j : ι),
      Conv E (fo θ Γ₁ ν y j) (replaceConsts g (fo θ₀ Γ₁ ν y j)))
    (hθfree : ¬ OccursAny (Replaced g) (θ υ z))
    (hNfree : ¬ OccursAny (Replaced g) N)
    (hlink : Conv E ((θ υ z).subst fun ν y => fo θ₀ Γ₁ ν y i)
      (N.subst fun ν y => fo θ₀ Γ₁ ν y i))
    (hN : N = (replaceConsts ρ₂ (θ₀ υ z)).subst rc)
    (hdom : ∀ f : S.Op, ρ₂ f = none → g f = none)
    (harity : ∀ f : S.Op, Replaced ρ₂ f → S.arity f = 0)
    (hcst : ∀ (f : S.Op) (M : Term S α (S.resSort f)), ρ₂ f = some M →
      g f = some ((M.subst rc).subst fun ν y => fo θ Γ₁ ν y i))
    (hA : ∀ p ∈ (θ₀ υ z).varFinset, rc p.1 p.2 = Term.var p.2) :
    Conv E (dsubst (fo θ Γ₁) (θ υ z) i)
      (replaceConsts g (dsubst (fo θ₀ Γ₁) (θ₀ υ z) i)) := by
  have hpar : ∀ (ν : S.Srt) (w : α ν),
      Conv E (replaceConsts g (fo θ₀ Γ₁ ν w i)) (fo θ Γ₁ ν w i) :=
    fun ν w => Relation.EqvGen.symm _ _ (hC ν w i)
  refine Relation.EqvGen.trans _ _ _ (conv_subst_fo_of_invariant hC hθfree i) ?_
  refine Relation.EqvGen.trans _ _ _ (conv_replaceConsts hfree hlink) ?_
  refine Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (conv_subst_fo_of_invariant hC hNfree i)) ?_
  rw [hN]
  exact Relation.EqvGen.symm _ _
    (conv_replaceConsts_subst_replaceConsts i hdom harity hcst hpar (θ₀ υ z) hA)

/-! ### The backward half's replacement, named

The thesis' `ρ¹` sends each of §4.1.1's constants to the value its second-order variable has under
the other solution, read in the frame of `λ₀'`; it has to be read in the frame of `λ'` instead. This
is that replacement, with the three structural conditions the induction asks of it — its domain, the
arity of what it replaces, and its value at each constant — read off `FreshConsts`. -/

section Kappa

variable [Kinds S] {Γ : XSystem S α ι}

/-- **The replacement the backward half runs on**. -/
noncomputable def kappa (hc : FreshConsts E Γ) (rc : Subst S α α)
    (lv' : ∀ υ : S.Srt, α υ → Val S α ι υ) (i : ι) :
    ∀ f : S.Op, Option (Term S α (S.resSort f)) :=
  fun f => (hc.backSo f).map fun M => (M.subst rc).subst fun υ z => lv' υ z i

variable (hc : FreshConsts E Γ) (rc : Subst S α α)
  (lv' : ∀ υ : S.Srt, α υ → Val S α ι υ) (i : ι)

theorem kappa_none {f : S.Op} (h : hc.backSo f = none) : kappa hc rc lv' i f = none := by
  rw [kappa, h, Option.map_none]

theorem kappa_some {f : S.Op} {M : Term S α (S.resSort f)} (h : hc.backSo f = some M) :
    kappa hc rc lv' i f = some ((M.subst rc).subst fun υ z => lv' υ z i) := by
  rw [kappa, h, Option.map_some]

/-- **It replaces exactly what the inverse inverts.** -/
theorem replaced_kappa_iff {f : S.Op} :
    Replaced (kappa hc rc lv' i) f ↔ Replaced hc.backSo f := by
  cases h : hc.backSo f with
  | none => simp [Replaced, kappa_none hc rc lv' i h, h]
  | some M => simp [Replaced, kappa_some hc rc lv' i h, h]

/-- **So its symbols are free and nullary**, the second-order inverse's being so. -/
theorem kappa_free {f : S.Op} (h : Replaced (kappa hc rc lv' i) f) : FreeSem E f :=
  hc.backSo_free f ((replaced_kappa_iff hc rc lv' i).mp h)

theorem kappa_arity {f : S.Op} (h : Replaced (kappa hc rc lv' i) f) : S.arity f = 0 :=
  hc.backSo_arity f ((replaced_kappa_iff hc rc lv' i).mp h)

theorem kappa_notIn {f : S.Op} (h : Replaced (kappa hc rc lv' i) f) : ¬ xOccursOp f Γ :=
  hc.backSo_notIn f ((replaced_kappa_iff hc rc lv' i).mp h)

end Kappa

end Induction

section BackwardEqv

variable [DecidableEq (Sigma α)] {E : Rules S α} {θ : Subst S α α}

/-- **The `=ᴱ` step of the backward half's induction**: at a system whose frame validates every
equation `Σ` has collected, a solution's `θ` and its `λ` evaluate alike. This is
`def:solutions_sce`(vi) (`XLinked`) fed to `lem:context_equations` (`xEval_eqv`), and it is the one
step of the chain `xᵢλ' =ᴱ xᵢλ₀'ρ¹` that is not bookkeeping — the thesis' "l'hypothèse sur les
équations de `Ψ` et le fait que `θ,λ ⊨ Σ` impliquent `(Xᵢθ)[Φ'λ₀'] =ᴱ (Xᵢλ)[Φ'λ₀']`"
(procedure.tex:723–728). -/
theorem conv_xEval_of_xLinked {Γ Δ : XSystem S α ι} {lv : ∀ υ : S.Srt, α υ → Val S α ι υ}
    {rc : Subst S α α} {V : Set (Sigma α)}
    (hfrpar : xFrameDom Δ ⊆ xPars Δ)
    (hfresh : ∀ Zs ∈ xBinders (xSubstSo rc Γ), FrameFresh Δ lv Zs)
    (hvalid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (M N : Term S α υ),
      XItem.eqn Zs M N ∈ xSubstSo rc Γ → Val.Eqv E (xEval Δ lv M) (xEval Δ lv N))
    (hlink : XLinked V θ rc Γ) {p : Sigma α} (hp : p ∈ V) :
    Val.Eqv E (xEval Δ lv (θ p.1 p.2)) (xEval Δ lv (rc p.1 p.2)) :=
  xEval_eqv hfrpar hfresh hvalid (hlink p hp)

/-- **The `=ᴱ` step read in chapter 3's vocabulary.** `conv_xEval_of_xLinked` says that a solution's
`θ` and its `λ` evaluate alike in any frame validating `Σ`'s equations; the two bridges
(`xFrameDom_ofCSystem`, `xEval_ofCSystem`) carry that to the frame of a chapter-3 system, which is
where `prop:syst_resolus`(2) reads it: the thesis' `(Xᵢθ)[Φ'λ₀'] =ᴱ (Xᵢλ)[Φ'λ₀']`. -/
theorem conv_dsubst_of_xLinked [Kinds S] {Γ : XSystem S α ι} {Γ' : CSystem S α ι}
    {rc θ₀' : Subst S α α} {V : Set (Sigma α)} (hwf' : SysWF Γ')
    (hfresh : ∀ Zs ∈ xBinders (xSubstSo rc Γ),
      FrameFresh (ofCSystem Γ') (fo θ₀' Γ') Zs)
    (hvalid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (M N : Term S α υ),
      XItem.eqn Zs M N ∈ xSubstSo rc Γ →
        Val.Eqv E (xEval (ofCSystem Γ') (fo θ₀' Γ') M) (xEval (ofCSystem Γ') (fo θ₀' Γ') N))
    (hlink : XLinked V θ rc Γ) {p : Sigma α} (hp : p ∈ V)
    (hθ : Recipe Γ' (θ p.1 p.2)) (hrc : Recipe Γ' (rc p.1 p.2)) :
    Val.Eqv E (dsubst (fo θ₀' Γ') (θ p.1 p.2)) (dsubst (fo θ₀' Γ') (rc p.1 p.2)) := by
  have h := conv_xEval_of_xLinked (Δ := ofCSystem Γ') (lv := fo θ₀' Γ')
    (by rw [xFrameDom_ofCSystem]) hfresh hvalid hlink hp
  rwa [xEval_ofCSystem hwf' hθ, xEval_ofCSystem hwf' hrc] at h

/-- **The canonical recipes, inverted and read under another solution, give that solution's
recipes.** This is the backward half's step (iii): the thesis' `σ|_𝒴 = θ₀|_𝒴 ρ²` composed with
`def:solutions_sce`(v)'s `σλ = λ`, which together turn `Xλ` into `Xθ₀ρ²λ` — the rewriting the chain
needs before `ρ¹` (corrected, `κ`) can be read off it.

Everything is read at a set `V` of variables, and it has to be: `prop:syst_resolus`(1) *pairs* the
constant of a constraint's second-order variable with the constant of the variable it deduces
(`FreshConsts.paired`), so one constant has two preimages of different kinds and a replacement can
only invert one of them. `V` is the second-order side, where the thesis' `ρ²` inverts.

Both halves of `ρ²` enter as hypotheses: that it undoes the constants at the variables the records
do **not** resolve (`hbase`, where `RcOk` covers the parameters), and that it leaves the recorded
recipes alone (`hso`, which `FreshConsts.back_notIn` gives — the constants are fresh for the
system). The recursion is along the system, each record's recipe mentioning only variables resolved
before it. -/
theorem subst_replaceConsts_canonFrom
    {ρ₂ : ∀ f : S.Op, Option (Term S α (S.resSort f))} {rc₀ rc : Subst S α α}
    {lv₀ : ∀ υ : S.Srt, α υ → Val S α ι υ} {V : Set (Sigma α)} :
    ∀ Δ : XSystem S α ι,
      (∀ (υ : S.Srt) (Z : α υ), (⟨υ, Z⟩ : Sigma α) ∈ V →
        (replaceConsts ρ₂ (rc₀ υ Z)).subst rc = rc υ Z) →
      (∀ (υ : S.Srt) (Z : α υ) (M : Term S α υ), XItem.solSo Z M ∈ Δ →
        (⟨υ, Z⟩ : Sigma α) ∈ V →
        rc υ Z = M.subst rc ∧ ¬ OccursAny (Replaced ρ₂) M ∧ ↑M.varFinset ⊆ V) →
      ∀ (υ : S.Srt) (Z : α υ), (⟨υ, Z⟩ : Sigma α) ∈ V →
        (replaceConsts ρ₂ ((canonFrom rc₀ lv₀ Δ).1 υ Z)).subst rc = rc υ Z := by
  intro Δ
  induction Δ using List.reverseRecOn with
  | nil => intro hbase _ υ Z hZV; exact hbase υ Z hZV
  | append_singleton Δ it ih =>
    intro hbase hso υ Z hZV
    have ihΔ := ih hbase fun υ' Z' M hmem => hso υ' Z' M (List.mem_append_left _ hmem)
    rw [canonFrom_append]
    cases it with
    | solSo Z₀ M =>
      by_cases hZ : (⟨υ, Z⟩ : Sigma α) = ⟨_, Z₀⟩
      · obtain ⟨rfl, hz⟩ := Sigma.mk.injEq .. ▸ hZ
        cases eq_of_heq hz
        obtain ⟨hrcZ₀, hM, hMV⟩ :=
          hso _ Z M (List.mem_append_right _ (List.mem_cons_self ..)) hZV
        rw [canonStep_solSo_fst, updT_self, replaceConsts_subst hM, Term.subst_subst,
          Term.subst_congr (θ := rc) fun q hq =>
            ihΔ q.1 q.2 (hMV (Finset.mem_coe.mpr hq))]
        exact hrcZ₀.symm
      · rw [canonStep_rc_of_ne fun p hp => by
          rw [XItem.solvedSo, Option.some.injEq] at hp
          exact fun hc => hZ (by rw [← hc, hp])]
        exact ihΔ υ Z hZV
    | _ => rw [canonStep_rc_of_ne (by simp [XItem.solvedSo])]; exact ihΔ υ Z hZV

/-- **And `prop:syst_resolus`(1)'s own constants meet its base case.** At a parameter the canonical
assignment keeps the variable, and substituting a variable *is* reading the assignment at it, so
nothing is needed there — not even `RcOk`; elsewhere the assignment is the variable's constant,
which the second-order inverse undoes. -/
theorem subst_replaceConsts_rc₀ [Kinds S] {Γ : XSystem S α ι} {rc : Subst S α α}
    (hc : FreshConsts E Γ) (υ : S.Srt) (Z : α υ)
    (hZ : (⟨υ, Z⟩ : Sigma α) ∈ xSoVars Γ) :
    (replaceConsts hc.backSo (hc.rc₀ υ Z)).subst rc = rc υ Z := by
  by_cases hp : (⟨υ, Z⟩ : Sigma α) ∈ xPars Γ
  · rw [hc.rc₀_of_mem hp, replaceConsts_var, Term.subst_var]
  · rw [hc.rc₀_of_not_mem hp, hc.backSo_inv υ Z hZ, Term.subst_var]

/-- **And the record's own clause.** What the inversion step asks of a `solSo` item is read off the
solution and off well-formedness: the record is satisfied wherever it stands — `XItemOk`'s `solSo`
clause reads no prefix — the recipe avoids the fresh constants because they are fresh for the
system, and its variables are on the second-order side because a recipe's variables are ones the
system *introduces* (`XSysWF`) and the kinds are separated (`XSysOk.sep`). -/
theorem solSo_clause_of_xSatBy [Kinds S] {R : Rules S α} {weak : Bool} {Γ : XSystem S α ι}
    {rc : Subst S α α} {lv : ∀ υ : S.Srt, α υ → Val S α ι υ}
    (hc : FreshConsts E Γ) (hwf : XSysWF Γ) (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ)
    (hsat : XSatBy E R weak rc lv Γ) {τ : S.Srt} {X : α τ} {M : Term S α τ}
    (hit : XItem.solSo X M ∈ Γ) :
    rc τ X = M.subst rc ∧ ¬ OccursAny (Replaced hc.backSo) M ∧
      ↑M.varFinset ⊆ xSoVars Γ := by
  refine ⟨?_, ?_, ?_⟩
  · have key : ∀ Δ pre : XSystem S α ι, XRunsFrom E R weak rc lv Γ pre Δ →
        XItem.solSo X M ∈ Δ → rc τ X = M.subst rc := by
      intro Δ
      induction Δ with
      | nil => intro _ _ hit'; exact absurd hit' (by simp)
      | cons it rest ih =>
        intro pre hrun hit'
        rcases List.mem_cons.mp hit' with rfl | hc'
        · exact hrun.1
        · exact ih _ hrun.2 hc'
    exact key Γ [] hsat hit
  · rintro ⟨f, hf, hocc⟩
    exact hc.backSo_notIn f hf ⟨XItem.solSo X M, hit, hocc⟩
  · intro p hp
    obtain ⟨Γ₁, Γ₂, hdec⟩ := List.append_of_mem hit
    obtain ⟨-, -, hr⟩ := hwf.at_pos hdec
    have hintro : p ∈ xIntro Γ := by
      have h₁ : p ∈ xIntro Γ₁ := by
        refine xBound_subset_xIntro Γ₁ ?_
        rcases hr.2 (Finset.mem_coe.mp hp) with hc' | hc'
        · exact xPars_subset_xBound Γ₁ hc'
        · exact xDed_subset_xBound Γ₁ hc'
      obtain ⟨jt, hjt, hqjt⟩ := Set.mem_iUnion₂.mp h₁
      exact Set.mem_biUnion (by rw [hdec]; exact List.mem_append_left _ hjt) hqjt
    exact ⟨Or.inr (Or.inr ⟨XItem.solSo X M, hit, Finset.mem_coe.mp hp⟩),
      fun hval => hsep p hval hintro⟩

/-- **`prop:syst_resolus`(2)'s step (iii), with nothing left as a hypothesis**: at a well-formed
system with the kinds separated, the canonical recipes of `prop:syst_resolus`(1), inverted on the
second-order side and read under any solution, give that solution's recipes. This is the thesis'
`σ|_𝒴 = θ₀|_𝒴 ρ²` together with `def:solutions_sce`(v), and it is what the backward half's chain
rewrites `Xλ` by. -/
theorem subst_replaceConsts_canonFrom_of_xSatBy [Kinds S] {R : Rules S α} {weak : Bool}
    {Γ : XSystem S α ι} {rc : Subst S α α} {lv : ∀ υ : S.Srt, α υ → Val S α ι υ}
    (hc : FreshConsts E Γ) (hwf : XSysWF Γ) (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ)
    (hsat : XSatBy E R weak rc lv Γ) (υ : S.Srt) (Z : α υ)
    (hZ : (⟨υ, Z⟩ : Sigma α) ∈ xSoVars Γ) :
    (replaceConsts hc.backSo ((canonFrom hc.rc₀ hc.lv₀ Γ).1 υ Z)).subst rc = rc υ Z :=
  subst_replaceConsts_canonFrom Γ (fun υ' Z' hZ' => subst_replaceConsts_rc₀ hc υ' Z' hZ')
    (fun _ _ _ hmem _ => solSo_clause_of_xSatBy hc hwf hsep hsat hmem) υ Z hZ


/-! ### The `ded` step at a chapter-3 system

`conv_dsubst_ded_step` is the step; this is the step with `κ` in place of its `g`, which is where
that correction is spent, and with the two conditions that are not about the replacement named for
what they are in the thesis.

The second of them is the **level condition**. `κ` is read in one frame — the whole of `Σ'`'s —
while the induction reads each step in the frame of the *prefix*, so the two agree only where the
parameters are available in that prefix. In the thesis that is regularity condition (2), "pour tous
`k ≤ k₀` et `x ∈ var(t_k)`, il existe une contrainte `(Xᵢ ▷? xᵢ) ∈ 𝒞` telle que `ar(Xᵢ) < k`", and
it is the one hypothesis of the backward half that crosses between the two systems' arities: it is
what makes the recipes of `Σ`'s variables legal at the matching positions of `Σ'`.
-/

/-- **The `ded` step of the backward half, at a chapter-3 system and with `κ` named.** -/
theorem conv_dsubst_ded_step_cs [Kinds S] [∀ υ : S.Srt, Infinite (α υ)] {Γ : XSystem S α ι}
    {Γ₁ : CSystem S α ι} {rc θ₀' : Subst S α α} {υ : S.Srt} {Z : α υ} {z : α υ} (i : ι)
    (hc : FreshConsts E Γ) (lv' : ∀ ν : S.Srt, α ν → Val S α ι ν)
    (hC : ∀ (ν : S.Srt) (y : α ν) (j : ι),
      Conv E (fo θ Γ₁ ν y j) (replaceConsts (kappa hc rc lv' i) (fo θ₀' Γ₁ ν y j)))
    (hθfree : ¬ OccursAny (Replaced hc.backSo) (θ υ z))
    (hrcfree : ¬ OccursAny (Replaced hc.backSo) (rc υ Z))
    (hlink : Conv E ((θ υ z).subst fun ν y => fo θ₀' Γ₁ ν y i)
      ((rc υ Z).subst fun ν y => fo θ₀' Γ₁ ν y i))
    (hinv : (replaceConsts hc.backSo (θ₀' υ z)).subst rc = rc υ Z)
    (hlevel : ∀ (f : S.Op) (M : Term S α (S.resSort f)), hc.backSo f = some M →
      (M.subst rc).subst (fun ν y => lv' ν y i)
        = (M.subst rc).subst fun ν y => fo θ Γ₁ ν y i)
    (hA : ∀ p ∈ (θ₀' υ z).varFinset, rc p.1 p.2 = Term.var p.2) :
    Conv E (dsubst (fo θ Γ₁) (θ υ z) i)
      (replaceConsts (kappa hc rc lv' i) (dsubst (fo θ₀' Γ₁) (θ₀' υ z) i)) := by
  have htransfer : ∀ {ν : S.Srt} {t : Term S α ν},
      ¬ OccursAny (Replaced hc.backSo) t → ¬ OccursAny (Replaced (kappa hc rc lv' i)) t := by
    rintro ν t h ⟨g, hg, ho⟩
    exact h ⟨g, (replaced_kappa_iff hc rc lv' i).mp hg, ho⟩
  refine conv_dsubst_ded_step i (fun f hf => kappa_free hc rc lv' i hf) hC
    (htransfer hθfree) (htransfer hrcfree) hlink hinv.symm
    (fun f hf => kappa_none hc rc lv' i hf)
    (fun f hf => hc.backSo_arity f hf)
    (fun f M hf => ?_) hA
  rw [kappa_some hc rc lv' i hf, hlevel f M hf]

/-! ### The half, assembled

¬(2) ⇒ ¬(1) is now the composition of the three: the induction along `Σ'`
(`conv_fo_replaceConsts`), the `ded` step above, and the transport of a positive system's solutions
along the replacement (`sol_of_conv_replaceConsts_of_positive`). The induction reads each step in
the frame of a *prefix*, so the invariant is needed at every prefix; what makes that free is that a
decomposition of a prefix is a decomposition of the whole, so the two hypotheses stated at `Σ'`
serve every prefix of it.
-/

/-- **The backward half, assembled**: given the invariant's two steps at `Σ'`, every solution of the
resolved system is a solution of the initial, positive one. -/
theorem sol_of_backward [Kinds S] [∀ υ : S.Srt, Infinite (α υ)]
    {g : ∀ f : S.Op, Option (Term S α (S.resSort f))} {θ θ₀ : Subst S α α}
    (hfree : ∀ f : S.Op, Replaced g f → FreeSem E f) (Γ' : CSystem S α ι)
    (hpos : PositiveSys Γ') (hsol₀ : Sol E Γ' θ₀)
    (hrec : ∀ (Γ₁ Γ₂ : CSystem S α ι) (υ : S.Srt) (z : α υ),
      Γ' = Γ₁ ++ Item.ded z :: Γ₂ → Recipe Γ₁ (θ υ z))
    (hocc : ∀ (υ : S.Srt) (w : α υ) (t : Val S α ι υ), Item.pub w t ∈ Γ' → ∀ i : ι,
      ¬ OccursAny (Replaced g) (t i))
    (hded : ∀ (Γ₁ Γ₂ : CSystem S α ι) (υ : S.Srt) (z : α υ),
      Γ' = Γ₁ ++ Item.ded z :: Γ₂ →
      (∀ (ν : S.Srt) (y : α ν) (j : ι),
        Conv E (fo θ Γ₁ ν y j) (replaceConsts g (fo θ₀ Γ₁ ν y j))) →
      ∀ i : ι, Conv E (dsubst (fo θ Γ₁) (θ υ z) i)
        (replaceConsts g (dsubst (fo θ₀ Γ₁) (θ₀ υ z) i)))
    (heq : ∀ (υ : S.Srt) (u v : Val S α ι υ), Item.eq u v ∈ Γ' → ∀ i : ι,
      ¬ OccursAny (Replaced g) (u i) ∧ ¬ OccursAny (Replaced g) (v i)) :
    Sol E Γ' θ := by
  refine sol_of_conv_replaceConsts_of_positive hfree Γ' hpos hsol₀ hrec ?_ heq
  intro Γ₁ Γ₂ hdec υ z i
  refine conv_fo_replaceConsts Γ₁ ?_ ?_ υ z i
  · intro ν w t hmem j
    exact hocc ν w t (by rw [hdec]; exact List.mem_append_left _ hmem) j
  · intro Δ₁ Δ₂ ν y hdec' hinv j
    exact hded Δ₁ (Δ₂ ++ Γ₂) ν y (by rw [hdec, hdec']; simp) hinv j

/-! ### Two of the five hypotheses, discharged

The inversion is the `Σ`-side theorem read through the pairing, and the equation's being read in
the prefix's frame rather than the whole system's costs nothing: a well-formed system binds each
variable once, so a parameter of the prefix is not bound again, and the two frames agree where the
recipe's parameters are.
-/

/-- **A well-formed system binds a variable once**, so a later block does not rebind what an
earlier one did. -/
theorem not_mem_csBound_of_sysWF : ∀ {Γ Δ : CSystem S α ι}, SysWF (Γ ++ Δ) →
    ∀ p ∈ csBound Γ, p ∉ csBound Δ := by
  intro Γ Δ
  induction Δ using List.reverseRecOn with
  | nil => intro _ p _; simp
  | append_singleton Δ it ih =>
    intro h p hp
    rw [← List.append_assoc] at h
    obtain ⟨hwf, hnew, -⟩ := h.snoc_inv
    rw [csBound_append, Set.mem_union, not_or]
    refine ⟨ih hwf p hp, ?_⟩
    intro hc
    rw [csBound, Set.mem_ofPred_eq, List.map_cons, List.map_nil, List.mem_singleton] at hc
    exact hnew p hc.symm (by rw [csBound_append]; exact Or.inl hp)

/-- **The frame of a prefix agrees with the whole system's** where a recipe's parameters are. -/
theorem dsubst_fo_prefix [Kinds S] {Γ₁ Γ₂ : CSystem S α ι}
    (hwf : SysWF (Γ₁ ++ Γ₂)) {τ : S.Srt} {M : Term S α τ} (hM : Recipe Γ₁ M) (i : ι) :
    dsubst (fo θ (Γ₁ ++ Γ₂)) M i = dsubst (fo θ Γ₁) M i :=
  subst_congr_of_vars fun ν y hy =>
    congrFun (fo_append_of_not_mem (θ := θ)
      (not_mem_csBound_of_sysWF hwf ⟨ν, y⟩ (csPars_subset_csBound Γ₁ (hM.2 hy)))) i

/-- **The `hlink` hypothesis, discharged at every prefix.** The equation holds in the whole
system's frame — that is ¬(2) together with `θ, λ ⊨ Σ`, through `conv_dsubst_of_xLinked` — and the
prefix's frame agrees with it where the two recipes' parameters are. -/
theorem conv_dsubst_of_xLinked_prefix [Kinds S] {Γ : XSystem S α ι} {Γ₁ Γ₂ : CSystem S α ι}
    {rc θ₀' : Subst S α α} {V : Set (Sigma α)} (hwf' : SysWF (Γ₁ ++ Γ₂))
    (hfresh : ∀ Zs ∈ xBinders (xSubstSo rc Γ),
      FrameFresh (ofCSystem (Γ₁ ++ Γ₂)) (fo θ₀' (Γ₁ ++ Γ₂)) Zs)
    (hvalid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (M N : Term S α υ),
      XItem.eqn Zs M N ∈ xSubstSo rc Γ →
        Val.Eqv E (xEval (ofCSystem (Γ₁ ++ Γ₂)) (fo θ₀' (Γ₁ ++ Γ₂)) M)
          (xEval (ofCSystem (Γ₁ ++ Γ₂)) (fo θ₀' (Γ₁ ++ Γ₂)) N))
    (hlinked : XLinked V θ rc Γ) {p : Sigma α} (hp : p ∈ V)
    (hθ : Recipe Γ₁ (θ p.1 p.2)) (hrc : Recipe Γ₁ (rc p.1 p.2)) (i : ι) :
    Conv E ((θ p.1 p.2).subst fun ν y => fo θ₀' Γ₁ ν y i)
      ((rc p.1 p.2).subst fun ν y => fo θ₀' Γ₁ ν y i) := by
  have hmono : csPars Γ₁ ⊆ csPars (Γ₁ ++ Γ₂) := by
    rw [csPars_append]; exact Set.subset_union_left
  have h := conv_dsubst_of_xLinked hwf' hfresh hvalid hlinked hp (hθ.mono hmono)
    (hrc.mono hmono) i
  rwa [dsubst_fo_prefix hwf' hθ, dsubst_fo_prefix hwf' hrc] at h

/-- **The inversion hypothesis, discharged at `Σ`**: the canonical solution read through the pairing
is `Σ`'s own canonical recipe, and `subst_replaceConsts_canonFrom_of_xSatBy` inverts it. -/
theorem invert_csRead_canonFrom [Kinds S] {R : Rules S α} {weak : Bool} {Γ : XSystem S α ι}
    {Γ' : CSystem S α ι} {rc : Subst S α α} {lv : ∀ υ : S.Srt, α υ → Val S α ι υ}
    {W : ∀ υ : S.Srt, α υ → α υ} (hc : FreshConsts E Γ) (hwf : XSysWF Γ)
    (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ) (hsat : XSatBy E R weak rc lv Γ)
    {υ : S.Srt} {z : α υ} (hz : (⟨υ, z⟩ : Sigma α) ∉ csPars Γ')
    (hW : (⟨υ, W υ z⟩ : Sigma α) ∈ xSoVars Γ) :
    (replaceConsts hc.backSo (csRead W Γ' (canonFrom hc.rc₀ hc.lv₀ Γ).1 υ z)).subst rc
      = rc υ (W υ z) := by
  rw [csRead_of_not_mem hz]
  exact subst_replaceConsts_canonFrom_of_xSatBy hc hwf hsep hsat υ (W υ z) hW


/-! ### The freshness group, discharged

Four of the backward half's hypotheses say the construction's constants are **new**: they do not
occur in the other system's values, nor in the two solutions at its constraints. That is what the
thesis' "quitte à renommer les constantes libres" delivers, and it is a *finite* condition — the
system has finitely many items and finitely many constraints — so the construction can be asked for
it outright (`exists_freshConsts_avoiding`). What has to be written down is the set, and it is read
off the two places the hypotheses look at.
-/

section Avoiding

variable [Fintype ι] [DecidableEq S.Op]

/-- **The symbols the constants must avoid**: those the other system's values mention, and those
the two solutions use at its constraints. -/
def avoidSet (Γ' : CSystem S α ι) (θ rc : Subst S α α) (W : ∀ υ : S.Srt, α υ → α υ) :
    Finset S.Op :=
  xOpFinset (ofCSystem Γ') ∪
    (csDedFinset Γ').biUnion fun p => opFinset (θ p.1 p.2) ∪ opFinset (rc p.1 (W p.1 p.2))

theorem mem_avoidSet_of_occurs_pub {Γ' : CSystem S α ι} {θ rc : Subst S α α}
    {W : ∀ υ : S.Srt, α υ → α υ} {υ : S.Srt} {w : α υ} {t : Val S α ι υ}
    (hmem : Item.pub w t ∈ Γ') {f : S.Op} {i : ι} (hocc : Occurs f (t i)) :
    f ∈ avoidSet Γ' θ rc W :=
  Finset.mem_union_left _ (mem_xOpFinset_of_occursOp
    ⟨XItem.know (Term.var w) t, by
      refine List.mem_flatMap.mpr ⟨Item.pub w t, hmem, ?_⟩
      rw [ofItem]
      exact List.mem_cons_of_mem _ (List.mem_singleton_self _), Or.inr ⟨i, hocc⟩⟩)

theorem mem_avoidSet_of_occurs_eq {Γ' : CSystem S α ι} {θ rc : Subst S α α}
    {W : ∀ υ : S.Srt, α υ → α υ} {υ : S.Srt} {u v : Val S α ι υ}
    (hmem : Item.eq u v ∈ Γ') {f : S.Op} {i : ι}
    (hocc : Occurs f (u i) ∨ Occurs f (v i)) : f ∈ avoidSet Γ' θ rc W :=
  Finset.mem_union_left _ (mem_xOpFinset_of_occursOp
    ⟨XItem.eq u v, List.mem_flatMap.mpr ⟨Item.eq u v, hmem, by rw [ofItem]; simp⟩,
      hocc.imp (fun h => ⟨i, h⟩) fun h => ⟨i, h⟩⟩)

theorem mem_avoidSet_of_occurs_sol {Γ' : CSystem S α ι} {θ rc : Subst S α α}
    {W : ∀ υ : S.Srt, α υ → α υ} {υ : S.Srt} {z : α υ} (hz : (⟨υ, z⟩ : Sigma α) ∈ csDed Γ')
    {f : S.Op} (hocc : Occurs f (θ υ z) ∨ Occurs f (rc υ (W υ z))) :
    f ∈ avoidSet Γ' θ rc W :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨υ, z⟩, mem_csDedFinset.mpr hz,
    Finset.mem_union.mpr (hocc.imp (fun h => mem_opFinset.mpr h) fun h => mem_opFinset.mpr h)⟩)

end Avoiding

/-- **¬(2) ⇒ ¬(1), with `κ` in place**: the backward half of `prop:syst_resolus`(2), every piece
supplied and nothing left inside. What remains outside are the thesis' own assumptions, grouped here
as they are made there — the constants of clause 1 are fresh for the input and for the two solutions
("quitte à renommer les constantes libres"), the recipes are legal at their positions (`θ` being
well formed), the canonical recipes invert to the other solution's
(`subst_replaceConsts_canonFrom_of_xSatBy` gives this at `Σ`), the equations of `Ψ` hold in `Σ'`'s
frame read at each prefix (`conv_dsubst_of_xLinked` gives this from ¬(2) and `θ, λ ⊨ Σ`), and the
level condition. Discharging *those* from the standardness of the pair is what is left of the
criterion.

Every one of them is asked **at the constraints of `Σ'` only**, which is where the proof uses them
and is what makes them conditions a renaming can discharge: the system has finitely many
constraints, while the variable supply it is read over is infinite, so the same hypotheses
quantified over *every* variable — which is how they first went down — are not what "quitte à
renommer les constantes libres" delivers. -/
theorem sol_of_canonical_sol [Kinds S] [Subsingleton ι] [∀ υ : S.Srt, Infinite (α υ)]
    {Γ : XSystem S α ι}
    {Γ' : CSystem S α ι} {rc θ₀' : Subst S α α} {W : ∀ υ : S.Srt, α υ → α υ}
    (hc : FreshConsts E Γ) (i₀ : ι) (lv' : ∀ ν : S.Srt, α ν → Val S α ι ν)
    (hpos : PositiveSys Γ') (hsol₀ : Sol E Γ' θ₀')
    (hrec : ∀ (Γ₁ Γ₂ : CSystem S α ι) (υ : S.Srt) (z : α υ),
      Γ' = Γ₁ ++ Item.ded z :: Γ₂ → Recipe Γ₁ (θ υ z))
    (hoccpub : ∀ (υ : S.Srt) (w : α υ) (t : Val S α ι υ), Item.pub w t ∈ Γ' → ∀ i : ι,
      ¬ OccursAny (Replaced hc.backSo) (t i))
    (hocceq : ∀ (υ : S.Srt) (u v : Val S α ι υ), Item.eq u v ∈ Γ' → ∀ i : ι,
      ¬ OccursAny (Replaced hc.backSo) (u i) ∧ ¬ OccursAny (Replaced hc.backSo) (v i))
    (hθfree : ∀ (Γ₁ Γ₂ : CSystem S α ι) (υ : S.Srt) (z : α υ),
      Γ' = Γ₁ ++ Item.ded z :: Γ₂ → ¬ OccursAny (Replaced hc.backSo) (θ υ z))
    (hrcfree : ∀ (Γ₁ Γ₂ : CSystem S α ι) (υ : S.Srt) (z : α υ),
      Γ' = Γ₁ ++ Item.ded z :: Γ₂ → ¬ OccursAny (Replaced hc.backSo) (rc υ (W υ z)))
    (hinvert : ∀ (Γ₁ Γ₂ : CSystem S α ι) (υ : S.Srt) (z : α υ),
      Γ' = Γ₁ ++ Item.ded z :: Γ₂ →
        (replaceConsts hc.backSo (θ₀' υ z)).subst rc = rc υ (W υ z))
    (hlink : ∀ (Γ₁ Γ₂ : CSystem S α ι) (υ : S.Srt) (z : α υ),
      Γ' = Γ₁ ++ Item.ded z :: Γ₂ → ∀ i : ι,
        Conv E ((θ υ z).subst fun ν y => fo θ₀' Γ₁ ν y i)
          ((rc υ (W υ z)).subst fun ν y => fo θ₀' Γ₁ ν y i))
    (hlevel : ∀ (Γ₁ Γ₂ : CSystem S α ι) (υ : S.Srt) (z : α υ),
      Γ' = Γ₁ ++ Item.ded z :: Γ₂ → ∀ (i : ι) (f : S.Op) (M : Term S α (S.resSort f)),
        hc.backSo f = some M →
          (M.subst rc).subst (fun ν y => lv' ν y i)
            = (M.subst rc).subst fun ν y => fo θ Γ₁ ν y i)
    (hfix : ∀ (Γ₁ Γ₂ : CSystem S α ι) (υ : S.Srt) (z : α υ), Γ' = Γ₁ ++ Item.ded z :: Γ₂ →
      ∀ p ∈ (θ₀' υ z).varFinset, rc p.1 p.2 = Term.var p.2) :
    Sol E Γ' θ := by
  have htransfer : ∀ {ν : S.Srt} {t : Term S α ν},
      ¬ OccursAny (Replaced hc.backSo) t →
        ¬ OccursAny (Replaced (kappa hc rc lv' i₀)) t := by
    rintro ν t h ⟨g, hg, ho⟩
    exact h ⟨g, (replaced_kappa_iff hc rc lv' i₀).mp hg, ho⟩
  refine sol_of_backward (fun f hf => kappa_free hc rc lv' i₀ hf) Γ' hpos hsol₀ hrec
    (fun υ w t hmem i => htransfer (hoccpub υ w t hmem i)) ?_
    (fun υ u v hmem i => ⟨htransfer (hocceq υ u v hmem i).1,
      htransfer (hocceq υ u v hmem i).2⟩)
  intro Γ₁ Γ₂ υ z hdec hC i
  obtain rfl : i = i₀ := Subsingleton.elim i i₀
  exact conv_dsubst_ded_step_cs i hc lv' hC (hθfree Γ₁ Γ₂ υ z hdec)
    (hrcfree Γ₁ Γ₂ υ z hdec) (hlink Γ₁ Γ₂ υ z hdec i) (hinvert Γ₁ Γ₂ υ z hdec)
    (hlevel Γ₁ Γ₂ υ z hdec i) (hfix Γ₁ Γ₂ υ z hdec)


/-- **And with the freshness group discharged.** Four of the hypotheses above say the construction's
constants are new — not in the other system's values, not in the two solutions at its constraints —
and that is a finite condition the construction can be *asked* for (`exists_freshConsts_avoiding`).
So what is left of `prop:syst_resolus`(2)'s backward half, at constants chosen to avoid `avoidSet`,
is the thesis' other three assumptions: the recipes' legality, the inversion of the canonical
recipes, the equations of `Ψ` in `Σ'`'s frame read at each prefix, and the level condition. -/
theorem sol_of_canonical_sol_avoiding [Kinds S] [Subsingleton ι] [∀ υ : S.Srt, Infinite (α υ)]
    [DecidableEq S.Op] [Fintype ι] {Γ : XSystem S α ι}
    {Γ' : CSystem S α ι} {rc θ₀' : Subst S α α} {W : ∀ υ : S.Srt, α υ → α υ}
    (hc : FreshConsts E Γ) (i₀ : ι) (lv' : ∀ ν : S.Srt, α ν → Val S α ι ν)
    (hV : ∀ f, Replaced hc.backSo f → f ∉ avoidSet Γ' θ rc W)
    (hpos : PositiveSys Γ') (hsol₀ : Sol E Γ' θ₀')
    (hrec : ∀ (Γ₁ Γ₂ : CSystem S α ι) (υ : S.Srt) (z : α υ),
      Γ' = Γ₁ ++ Item.ded z :: Γ₂ → Recipe Γ₁ (θ υ z))
    (hinvert : ∀ (Γ₁ Γ₂ : CSystem S α ι) (υ : S.Srt) (z : α υ),
      Γ' = Γ₁ ++ Item.ded z :: Γ₂ →
        (replaceConsts hc.backSo (θ₀' υ z)).subst rc = rc υ (W υ z))
    (hlink : ∀ (Γ₁ Γ₂ : CSystem S α ι) (υ : S.Srt) (z : α υ),
      Γ' = Γ₁ ++ Item.ded z :: Γ₂ → ∀ i : ι,
        Conv E ((θ υ z).subst fun ν y => fo θ₀' Γ₁ ν y i)
          ((rc υ (W υ z)).subst fun ν y => fo θ₀' Γ₁ ν y i))
    (hlevel : ∀ (Γ₁ Γ₂ : CSystem S α ι) (υ : S.Srt) (z : α υ),
      Γ' = Γ₁ ++ Item.ded z :: Γ₂ → ∀ (i : ι) (f : S.Op) (M : Term S α (S.resSort f)),
        hc.backSo f = some M →
          (M.subst rc).subst (fun ν y => lv' ν y i)
            = (M.subst rc).subst fun ν y => fo θ Γ₁ ν y i)
    (hfix : ∀ (Γ₁ Γ₂ : CSystem S α ι) (υ : S.Srt) (z : α υ), Γ' = Γ₁ ++ Item.ded z :: Γ₂ →
      ∀ p ∈ (θ₀' υ z).varFinset, rc p.1 p.2 = Term.var p.2) :
    Sol E Γ' θ := by
  refine sol_of_canonical_sol hc i₀ lv' hpos hsol₀ hrec ?_ ?_ ?_ ?_ hinvert hlink hlevel hfix
  · -- the frame's values
    intro υ w t hmem i ⟨f, hf, hocc⟩
    exact hV f hf (mem_avoidSet_of_occurs_pub hmem hocc)
  · -- the equalities'
    intro υ u v hmem i
    exact ⟨fun ⟨f, hf, hocc⟩ => hV f hf (mem_avoidSet_of_occurs_eq hmem (Or.inl hocc)),
      fun ⟨f, hf, hocc⟩ => hV f hf (mem_avoidSet_of_occurs_eq hmem (Or.inr hocc))⟩
  · -- the solution's recipes
    intro Γ₁ Γ₂ υ z hdec ⟨f, hf, hocc⟩
    refine hV f hf (mem_avoidSet_of_occurs_sol ?_ (Or.inl hocc))
    exact List.mem_map.mpr ⟨Item.ded z, by
      rw [hdec]; exact List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
  · -- and the canonical ones
    intro Γ₁ Γ₂ υ z hdec ⟨f, hf, hocc⟩
    refine hV f hf (mem_avoidSet_of_occurs_sol ?_ (Or.inr hocc))
    exact List.mem_map.mpr ⟨Item.ded z, by
      rw [hdec]; exact List.mem_append_right _ (List.mem_cons_self ..), rfl⟩

/-! ## §4.6's second clause: the witness a failure of inclusion leaves -/

section ClauseTwo

variable [Kinds S] [Finite ι] [Nonempty ι] [Subsingleton ι] [Nonempty S.Srt]
  [∀ υ : S.Srt, Infinite (α υ)] {R : Rules S α}

omit [Subsingleton ι] [Nonempty S.Srt] in
/-- **§4.1.1's construction at the leaf, with its witness named.**
`exists_xSatBy_small_of_derivation` is this with the witness hidden by an existential, which is all
`prop:resume`'s *first* clause needs. The **second** clause needs it by name: the alternative it has
to exhibit — the canonical read failing to solve `Σ'`, or one of the leaf's equations failing in its
frame — is about that same assignment, so the dag bound and the alphabet have to be known of the
*named* object (`not_sol_or_exists_eqn_fail`). The assignment is the canonical solution of the
system the derivation reaches, its recipes **read at the initial system**, which is what `csRead`
does: a parameter keeps its own name, everything else is read through `W`. -/
theorem xSatBy_csRead_canonFrom_of_derivation {R' : Rules S α}
    {W : ∀ υ : S.Srt, α υ → α υ} {Γ₀ : CSystem S α ι} {Λ : XSystem S α ι}
    (hclo : R' ⊆ renClosure R) (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs)
    (hRfree : ∀ p ∈ R, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem E f)
    (hW : WFresh W Γ₀) (hwf : SysWF Γ₀)
    (hder : XStdStar R' (ofCSystemW W Γ₀) Λ) (hres : XResolved E R' Λ)
    (hc : FreshConsts E Λ) :
    RcOk (csRead W Γ₀ (canonFrom hc.rc₀ hc.lv₀ Λ).1) (ofCSystem Γ₀) ∧
      XSatBy E R' true (csRead W Γ₀ (canonFrom hc.rc₀ hc.lv₀ Λ).1)
        (canonFrom hc.rc₀ hc.lv₀ Λ).2 (ofCSystem Γ₀) ∧
      (∀ f : S.Op,
        (∃ (υ : S.Srt) (x : α υ) (i : ι), Occurs f ((canonFrom hc.rc₀ hc.lv₀ Λ).2 υ x i)) →
        xValOccursOp f (ofCSystem Γ₀) ∨
        (∃ rule ∈ R, Occurs f rule.lhs ∨ Occurs f rule.rhs) ∨
        (Kinds.Pub f ∧ S.arity f = 0)) ∧
      ∀ V : Set (Sigma α), V.Finite → ∀ i : ι,
        (xLvSt (canonFrom hc.rc₀ hc.lv₀ Λ).2 V i).ncard ≤ (xStSys Λ i).ncard + V.ncard := by
  have : Fintype ι := Fintype.ofFinite ι
  have hRfree' : ∀ p ∈ R', ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem E f := by
    intro p hp f hf
    obtain ⟨q, hq, hfq⟩ := occurs_of_mem_renClosure (hclo hp) hf
    exact hRfree q hq f hfq
  have hd : XTransStar R' (ofCSystemW W Γ₀) Λ := hder.toTransStar
  have hwfΛ : XSysWF Λ := xSysWF_of_derivation' (xSysWF_ofCSystemW hW hwf)
    (xNpsOk_ofCSystemW Γ₀) hd
  have hσΛ : XSigmaOk Λ := xSigmaOk_of_derivation' (xSysWF_ofCSystemW hW hwf)
    (xNpsOk_ofCSystemW Γ₀) (xValsOk_ofCSystemW Γ₀) hd
  obtain ⟨hrcΛ, hsatΛ⟩ := xSatBy_canonFrom hRfree' hwfΛ hσΛ hres hc
  have hsym : ∀ f : S.Op,
      (∃ (υ : S.Srt) (x : α υ) (i : ι), Occurs f ((canonFrom hc.rc₀ hc.lv₀ Λ).2 υ x i)) →
      xValOccursOp f (ofCSystem Γ₀) ∨
        (∃ rule ∈ R, Occurs f rule.lhs ∨ Occurs f rule.rhs) ∨
        (Kinds.Pub f ∧ S.arity f = 0) := by
    intro f hf
    rcases occurs_canonFrom_lv hf with ⟨υ, y, j, h'⟩ | h'
    · obtain rfl := eq_c_of_occurs_lv₀ hc h'
      exact Or.inr (Or.inr ⟨hc.pub υ y, hc.arity υ y⟩)
    · rcases xOpsFrom_of_derivation hd h' with h'' | ⟨rule, hrule, hfr⟩
      · exact Or.inl (xValOccursOp_ofCSystemW h'')
      · obtain ⟨q, hq, hfq⟩ := occurs_of_mem_renClosure (hclo hrule) hfr
        exact Or.inr (Or.inl ⟨q, hq, hfq⟩)
  have hpar' : ∀ p ∈ csPars Γ₀, (canonFrom hc.rc₀ hc.lv₀ Λ).1 p.1 p.2 = Term.var p.2 :=
    fun p hp => RcOk.mono (xPars_of_derivation' hd) hrcΛ p (by rw [xPars_ofCSystemW]; exact hp)
  have hpar : ∀ p ∈ csPars Γ₀,
      csRead W Γ₀ (canonFrom hc.rc₀ hc.lv₀ Λ).1 p.1 p.2 = Term.var p.2 :=
    fun _ hp => csRead_of_mem hp
  refine ⟨fun p hp => hpar p (by rwa [xPars_ofCSystem] at hp), ?_, hsym,
    fun V hV i => le_trans (ncard_xLvSt_canonFrom_le hσΛ hc i hV)
      (Nat.add_le_add_right (Set.ncard_le_ncard (xStSol_subset_xStSys Λ i)
        (xStSys_finite Λ i)) _)⟩
  refine xSatBy_ofCSystem_of_W (W := W) (fun υ x hx => ?_) hpar hpar' ?_
  · exact (csRead_of_not_mem fun hc' => absurd hx (hwf.csPars_disjoint _ hc')).symm
  · exact ((xReach_of_derivation' (fun p hp => conv_of_mem_renClosure hRE p (hclo hp))
      (xReach_ofCSystemW hwf) hd).sound _ _ hrcΛ hsatΛ.weaken)

end ClauseTwo

end BackwardEqv

end Procedure
