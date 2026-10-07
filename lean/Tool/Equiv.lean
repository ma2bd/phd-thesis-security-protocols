import Tool.Witness

/-!
# The second mode: S-equivalence

§4.6's second half decides **inclusion**, and the criterion it rests on is Proposition 4.5(2): a
standard derivation from `Σ` collects a set `Ψ` of *visible equations between recipes* — equations
that hold in `Σ`'s own frame — and `Σ ⊆ Σ'` fails exactly when one of them **fails in `Σ'`'s**.

So the tool's second mode takes a second frame and asks that question of the equations the search
has collected. What it answers positively is the half that carries a witness:

> here is a pair of recipes that compute the same value in `Σ` and different values in `Σ'`

and that is a refutation of inclusion by `exists_xSol_not_sol_of_eqn` — the forward half of
Proposition 4.5(2), which is proved. The equation's *failing* side is this file's business and is
decided by layer 1's oracle (`equivTest_sound`); its *holding* side is Proposition 4.5(1)'s, the
canonical solution satisfying every item of a resolved system, equations included
(`canonSol_spec`).

Two things this mode does **not** do, and they are the same two the other mode leaves open: it does
not append Definition 4.7's test pair, so the systems it compares are frames rather than the
standard systems §4.6's second half is stated for; and a *negative* answer — no equation of `Ψ`
refutes — is inclusion only through the backward half, three of whose hypotheses are still the
thesis' own assumptions rather than theorems (`sol_of_canonical_sol`). So the verdict for "no
distinguishing equation" says that, and no more.
-/

namespace Tool

open Preliminaires Specification Procedure Compute

/-! ## The equations a system has collected -/

/-- **`Ψ`, as a list of recipe pairs.** The binders go with them: an equation is universally
quantified over the recipe variables it introduces, and what closes them off is the canonical
solution, which gives each its own constant. -/
def eqnPairs : XSystem sig var Unit → List (Term sig var () × Term sig var ())
  | [] => []
  | .eqn _ M N :: rest => (M, N) :: eqnPairs rest
  | _ :: rest => eqnPairs rest

theorem mem_eqnPairs : ∀ {Λ : XSystem sig var Unit} {M N : Term sig var ()},
    (M, N) ∈ eqnPairs Λ → ∃ Zs, XItem.eqn Zs M N ∈ Λ
  | [], _, _, h => by simp [eqnPairs] at h
  | it :: rest, M, N, h => by
    cases it with
    | eqn Zs M' N' =>
      rw [eqnPairs, List.mem_cons] at h
      rcases h with h | h
      · rw [Prod.mk.injEq] at h
        exact ⟨Zs, by rw [h.1, h.2]; exact List.mem_cons_self ..⟩
      · obtain ⟨Zs', h⟩ := mem_eqnPairs h
        exact ⟨Zs', List.mem_cons_of_mem _ h⟩
    | _ => exact (mem_eqnPairs (Λ := rest) h).imp fun _ hZ => List.mem_cons_of_mem _ hZ

/-! ## The test

A recipe of a resolved system is a recipe over the parameters, the second-order variables it still
mentions and the equation's own binders; the canonical solution closes all three — it keeps a
parameter and gives everything else a public constant — so what is evaluated in the other frame is
a recipe over that frame's own parameters, which is what `xEval` asks for.
-/

/-- The assignment the other frame is read under: the identity, its values being the input's own
terms. -/
def frameLv : ∀ τ : sig.Srt, var τ → Val sig var Unit τ := dsubstVars sig var Unit

/-- **A recipe, closed off and evaluated in a frame.** -/
def evalIn (Φ' : XSystem sig var Unit) (rc : Subst sig var var) (M : Term sig var ()) :
    Term sig var () := xEval Φ' frameLv (M.subst rc) ()

/-- **The test**: the first equation of `Ψ` that fails in the other frame. -/
def equivTest (fuel : Nat) (E : List (Rule sig var)) (Λ : XSystem sig var Unit)
    (h : kindsTest Λ = true) (Φ' : XSystem sig var Unit) :
    Option (Term sig var () × Term sig var ()) :=
  (eqnPairs Λ).find? fun p =>
    convDec E fuel (evalIn Φ' (canonSol Λ E h).1 p.1)
      (evalIn Φ' (canonSol Λ E h).1 p.2) == some false

/-- **And what a positive answer means**: the two recipes the tool prints are an equation the
system has collected, and they compute **inconvertible** values in the other frame. With
Proposition 4.5(2)'s forward half that is a refutation of inclusion; here it is the oracle's
business, and the oracle answers `some false` only when the two normal forms differ. -/
theorem equivTest_sound {fuel : Nat} {E : List (Rule sig var)} {Λ : XSystem sig var Unit}
    {h : kindsTest Λ = true} {Φ' : XSystem sig var Unit} {M N : Term sig var ()}
    (hconf : Confluent (RuleList.toRules E))
    (hw : equivTest fuel E Λ h Φ' = some (M, N)) :
    (∃ Zs, XItem.eqn Zs M N ∈ Λ) ∧
      ¬ Conv (RuleList.toRules E) (evalIn Φ' (canonSol Λ E h).1 M)
        (evalIn Φ' (canonSol Λ E h).1 N) := by
  rw [equivTest] at hw
  have hmem := List.mem_of_find?_eq_some hw
  have hprop := List.find?_eq_some_iff_append.mp hw
  refine ⟨mem_eqnPairs hmem, fun hc => ?_⟩
  obtain ⟨htest, -⟩ := hprop
  rw [beq_iff_eq] at htest
  exact absurd ((convDec_sound hconf htest).mpr hc) (by simp)

end Tool
