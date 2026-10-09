import Compute.Finsets
import Procedure.Main
import Procedure.Diagonal

/-!
# Searching the deduction relation

`Discard` is the one rule that **guesses a recipe**: it fires when some recipe `N`, legal earlier
than the rule it removes, already computes that rule's value out of the system's own facts. The
other rules only ever *test* a recipe, and over a frame deducibility is evaluation
(`xDed_xEval`), so `PLAN-TOOL.md` could record that no search over the facts was needed. `Discard`
needs one.

What makes the search terminate is the shape of the relation: `XDed`'s `app` rule applies a public
symbol to recipes for the arguments *of the value*, so the recursion is on the value's own term and
the branching is over the facts, both finite. The recipes for one value are therefore a finite list,
and `deduceTerm` is that list.

One general utility comes with it: the recipes for an application are built from one recipe per
argument, so the search needs the product of a family of lists (`piList`).
-/

namespace Compute

open Preliminaires Specification Procedure

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## The product of a family of lists -/

/-- **Every way of choosing one element from each of `n` lists.** -/
def piList : ∀ {n : Nat} {β : Fin n → Type}, ((i : Fin n) → List (β i)) → List ((i : Fin n) → β i)
  | 0, _, _ => [fun i => i.elim0]
  | _ + 1, _, l =>
    (l 0).flatMap fun b => (piList fun i => l i.succ).map fun g => Fin.cases b g

theorem mem_piList : ∀ {n : Nat} {β : Fin n → Type} (l : (i : Fin n) → List (β i))
    (g : (i : Fin n) → β i), g ∈ piList l ↔ ∀ i, g i ∈ l i
  | 0, _, _, g => by
    constructor
    · exact fun _ i => i.elim0
    · exact fun _ => by
        rw [piList, List.mem_singleton]
        exact funext fun i => i.elim0
  | n + 1, β, l, g => by
    rw [piList, List.mem_flatMap]
    constructor
    · rintro ⟨b, hb, hg⟩
      obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
      intro i
      induction i using Fin.cases with
      | zero => simpa using hb
      | succ i => simpa using (mem_piList (fun i => l i.succ) g').mp hg' i
    · intro h
      refine ⟨g 0, h 0, List.mem_map.mpr ⟨fun i => g i.succ,
        (mem_piList (fun i => l i.succ) _).mpr fun i => h i.succ, ?_⟩⟩
      funext i
      induction i using Fin.cases with
      | zero => rfl
      | succ i => rfl

/-! ## The facts, as a list -/

/-- **The facts a selector reads off a system, as a list.** Every set of facts the development uses
is `{F | some F ∈ Γ.map sel}` for one selector `sel` — `XItem.fact` for the environment rules under
an assignment, `XItem.factC` for those and the constraints — so one definition and one membership
bridge serve them all. -/
def factsOf (sel : XItem S α ι → Option (XFact S α ι)) (Γ : XSystem S α ι) :
    List (XFact S α ι) := Γ.filterMap sel

theorem mem_factsOf_iff {sel : XItem S α ι → Option (XFact S α ι)} {Γ : XSystem S α ι}
    {F : XFact S α ι} : F ∈ factsOf sel Γ ↔ some F ∈ Γ.map sel := by
  rw [factsOf, List.mem_filterMap]
  exact ⟨fun ⟨it, hit, hF⟩ => List.mem_map.mpr ⟨it, hit, hF⟩,
    fun h => (List.mem_map.mp h).imp fun _ h => h⟩

/-- **The facts the system offers**, read with the identity assignment — the `xFactsSyn` of
`Discard`'s side condition. -/
def factList (Γ : XSystem S α ι) : List (XFact S α ι) :=
  factsOf (XItem.factC Term.idSubst (dsubstVars S α ι)) Γ

theorem mem_factList {Γ : XSystem S α ι} {F : XFact S α ι} (h : F ∈ factList Γ) :
    F ∈ xFactsSyn Γ := mem_factsOf_iff.mp h

/-- **And the converse**: the list is the whole reading, so what the rules may deduce from is what
the oracle is given. -/
theorem mem_factList_of_mem {Γ : XSystem S α ι} {F : XFact S α ι} (h : F ∈ xFactsSyn Γ) :
    F ∈ factList Γ := mem_factsOf_iff.mpr h

/-- **And the frame's rules under an assignment** — `Φθ, Λλ`, which is the set
`prop:syst_resolus`(2)'s witness derives in. -/
def frameFacts (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (Γ : XSystem S α ι) :
    List (XFact S α ι) := factsOf (XItem.fact rc lv) Γ

theorem mem_xFacts_of_mem_frameFacts {rc : Subst S α α}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ : XSystem S α ι} {F : XFact S α ι}
    (h : F ∈ frameFacts rc lv Γ) : F ∈ xFacts rc lv Γ := mem_factsOf_iff.mp h

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Fintype ι]

/-- The recipes a fact offers for a given value: those of the facts whose value it is. -/
def factRecipes (F : List (XFact S α ι)) {τ : S.Srt} (t : Val S α ι τ) : List (Term S α τ) :=
  F.filterMap fun G =>
    if h : (⟨G.1, G.2.2⟩ : (υ : S.Srt) × Val S α ι υ) = ⟨τ, t⟩ then
      some (cast (congrArg (Term S α) (congrArg Sigma.fst h)) G.2.1)
    else none

theorem mem_factRecipes {F : List (XFact S α ι)} {τ : S.Srt} {t : Val S α ι τ}
    {M : Term S α τ} (h : M ∈ factRecipes F t) : (⟨τ, M, t⟩ : XFact S α ι) ∈ F := by
  rw [factRecipes, List.mem_filterMap] at h
  obtain ⟨G, hG, hM⟩ := h
  split at hM
  case isFalse => exact absurd hM (by simp)
  case isTrue hq =>
    obtain ⟨rfl, hz⟩ := Sigma.mk.injEq .. ▸ hq
    cases eq_of_heq hz
    rw [Option.some.injEq] at hM
    subst hM
    exact hG


/-- **The converse**: a fact of the list is one of the recipes it offers. -/
theorem mem_factRecipes_of_mem {F : List (XFact S α ι)} {τ : S.Srt} {t : Val S α ι τ}
    {M : Term S α τ} (h : (⟨τ, M, t⟩ : XFact S α ι) ∈ F) : M ∈ factRecipes F t := by
  rw [factRecipes, List.mem_filterMap]
  exact ⟨⟨τ, M, t⟩, h, by simp⟩

/-- **Precedence is decidable**, being two numbers and a finite check: `Discard` tests it of the
recipe it guesses. -/
instance decidableXPrec {Γ : XSystem S α ι} {τ τ' : S.Srt} {M : Term S α τ} {N : Term S α τ'} :
    Decidable (XPrec Γ M N) :=
  decidable_of_iff (maxpar Γ M ≤ maxpar Γ N ∧
    ∀ p ∈ M.varFinset, p ∈ N.varFinset ∨ dedLevel Γ p < maxpar Γ N) Iff.rfl

/-! ## The search

The recursion is on the value's own term: `XDed`'s `app` rule reads the value's head, so a recipe
for `f(t₁,…,tₙ)` is either one a fact offers outright or `f` applied to recipes for the arguments —
and `f` has to be public, which is the attacker's own restriction.
-/

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))]

/-- **Every recipe that computes a given term out of the facts.** -/
def deduceTerm (F : List (XFact S α ι)) : ∀ {τ : S.Srt}, Term S α τ → List (Term S α τ)
  | _, .var x => factRecipes F fun _ => Term.var x
  | _, .app f hf args =>
    (factRecipes F fun _ => Term.app f hf args) ++
      (if Kinds.Pub f then
        (piList fun i => deduceTerm F (args i)).map fun Ms => Term.app f hf Ms
      else [])

/-- **Soundness**: every recipe it offers computes the term. -/
theorem deduceTerm_sound {F : List (XFact S α ι)} : ∀ {τ : S.Srt} {t : Term S α τ}
    {M : Term S α τ}, M ∈ deduceTerm F t → XDed {G | G ∈ F} M (fun _ => t)
  | _, .var x, M, h => XDed.fact (mem_factRecipes h)
  | _, .app f hf args, M, h => by
    rw [deduceTerm, List.mem_append] at h
    rcases h with h | h
    · exact XDed.fact (mem_factRecipes h)
    · split at h
      case isFalse => exact absurd h (by simp)
      case isTrue hpub =>
        obtain ⟨Ms, hMs, rfl⟩ := List.mem_map.mp h
        exact XDed.app hf hpub Ms (fun i _ => args i)
          fun i => deduceTerm_sound ((mem_piList _ Ms).mp hMs i)

variable [Inhabited ι]

/-- **The recipes for a value**, there being one index. -/
def deduce (F : List (XFact S α ι)) {τ : S.Srt} (t : Val S α ι τ) : List (Term S α τ) :=
  deduceTerm F (t default)

theorem deduce_sound [Subsingleton ι] {F : List (XFact S α ι)} {τ : S.Srt} {t : Val S α ι τ}
    {M : Term S α τ} (h : M ∈ deduce F t) : XDed {G | G ∈ F} M t := by
  rw [deduce] at h
  have := deduceTerm_sound h
  rwa [← val_eq_diag t default] at this


/-! ## And nothing is missed

The enumeration recurses on the **term**, and `XDed` has exactly two ways to compute one: a fact of
the list, or a public symbol applied to recipes for the arguments. So the oracle is not only sound
but **complete**, which is what `Discard`'s own completeness rests on — it is the one rule that
guesses a recipe, and what it may guess is what this offers.
-/

theorem deduceTerm_complete [Subsingleton ι] {F : List (XFact S α ι)} {τ : S.Srt}
    {M : Term S α τ} {u : Val S α ι τ} (h : XDed {G | G ∈ F} M u) :
    M ∈ deduceTerm F (u (default : ι)) := by
  induction h with
  | @fact υ N v hk =>
    have hk' : (⟨υ, N, fun _ : ι => v (default : ι)⟩ : XFact S α ι) ∈ F := by
      rw [← val_eq_diag v default]
      exact hk
    cases hv : v (default : ι) with
    | var y =>
      rw [hv] at hk'
      rw [deduceTerm]
      exact mem_factRecipes_of_mem hk'
    | app g hg args =>
      rw [hv] at hk'
      rw [deduceTerm, List.mem_append]
      exact Or.inl (mem_factRecipes_of_mem hk')
  | @app υ f hf hpub Ms ts hded ih =>
    rw [deduceTerm, List.mem_append]
    refine Or.inr ?_
    split
    case isFalse hc => exact absurd hpub hc
    case isTrue =>
      exact List.mem_map.mpr ⟨Ms, (mem_piList _ Ms).mpr ih, rfl⟩

/-- **So the oracle is complete**: every recipe that computes the value is one it offers. -/
theorem deduce_complete [Subsingleton ι] {F : List (XFact S α ι)} {τ : S.Srt}
    {t : Val S α ι τ} {M : Term S α τ} (h : XDed {G | G ∈ F} M t) : M ∈ deduce F t :=
  deduceTerm_complete h

end Compute
