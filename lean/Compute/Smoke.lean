import Compute.DecEq
import Compute.Finsets
import Compute.Match
import Compute.Rewrite
import Compute.Unify
import Compute.Steps
import Compute.Narrow
import Compute.Search
import Compute.SubsumeTest
import Compute.Decomp
import Compute.LevelTest
import Procedure.Equations
import Specification.Handshake

/-!
# The computability pins

What the executable procedure needs of the development is not only that a predicate be *decidable*
but that the instance **compute** — a `Decidable` instance built with `Classical.propDecidable` is
useless to a tool. `#eval` is the only check of that, and a `#guard_msgs` pin turns it into a
regression test: if an instance on this path is ever made `noncomputable`, this file breaks rather
than the tool.

The signature is §3.6's handshake example, which already carries the concrete `DecidableEq`
instances a tool needs.
-/

namespace Compute

open Preliminaires Specification Specification.Handshake

-- **Equality of terms computes.**
/-- info: (true, false, true, false) -/
#guard_msgs in
#eval
  let x : Term sig var () := .var 0
  let y : Term sig var () := .var 1
  let k : Term sig var () := .app .ffun rfl fun _ => x
  let k' : Term sig var () := .app .ffun rfl fun _ => y
  (decide (x = x), decide (x = y), decide (k = k), decide (k = k'))

-- **And the readings the rules test compute, through their finite twins.**
/-- info: (true, false, true, false) -/
#guard_msgs in
#eval
  let Γ : Procedure.XSystem sig var Unit :=
    [.pub (τ := ()) 0, .ded (τ := ()) 1 (fun _ => Term.var 0)]
  (decide ((⟨(), 0⟩ : Sigma var) ∈ xParsFinset Γ),
   decide ((⟨(), 1⟩ : Sigma var) ∈ xParsFinset Γ),
   decide ((⟨(), 1⟩ : Sigma var) ∈ xDedFinset Γ),
   decide ((⟨(), 0⟩ : Sigma var) ∈ xDedFinset Γ))

-- **And the frame and the evaluation of a recipe in it compute**, which is the deduction oracle
-- `Project` and `Discard` test: over a frame, deducibility *is* evaluation (`xDed_xEval`).
/-- info: (true, true, true) -/
#guard_msgs in
#eval
  let Γ : Procedure.XSystem sig var Unit :=
    [.pub (τ := ()) 0, .know (Term.var (0 : var ())) (fun _ => Term.var 7),
     .ded (τ := ()) 1 (fun _ => Term.var 2)]
  let lv : ∀ τ : sig.Srt, var τ → Val sig var Unit τ := fun _ x _ => Term.var x
  (decide (Procedure.xFrame Γ lv () 0 () = Term.var 7),
   decide (Procedure.xEval Γ lv (Term.var (0 : var ())) () = Term.var 7),
   decide (Procedure.xEval Γ lv (Term.var (1 : var ())) () = Term.var 1))

-- **And one-sided matching computes**, which is what applying a rule asks: the pattern's variables
-- get the bindings the term dictates, a repeated variable is checked rather than rebound, and a
-- head mismatch fails.
/-- info: (true, true, true, false, false) -/
#guard_msgs in
#eval
  let x : Term sig var () := .var 0
  let y : Term sig var () := .var 1
  let t := encT (nmT 1) (fT (nmT 2))
  let m := matchTerm? (encT x y) t
  ((m.map fun σ => decide ((encT x y).subst (Assoc.toSubst σ) = t)).getD false,
   (m.map fun σ => decide ((Assoc.toSubst σ () 0 : Term sig var ()) = nmT 1)).getD false,
   (matchTerm? (encT x x) (encT (nmT 1) (nmT 1))).isSome,
   (matchTerm? (encT x x) (encT (nmT 1) (nmT 2))).isSome,
   (matchTerm? (encT x y) (decT (nmT 1) (nmT 2))).isSome)

/-! ## The equality oracle

The rewriting system is §3.1's `E₀`, as data. The first statement is the one that makes the pins
below mean something: the list the tool is handed denotes the very system the specification names.
-/

/-- **The list denotes `E₀`.** -/
theorem toRules_handshake : (RuleList.toRules [eqn₁, eqn₂] : Rules sig var) = E := by
  ext p
  simp [RuleList.toRules, E]

-- **Normalisation computes, and decides `=_E₀`.** `dec(enc(a,b),b)` reduces to `a`, nested
-- cipher/decipher pairs collapse, and two distinct names stay distinct.
/-- info: (true, true, true, true) -/
#guard_msgs in
#eval
  let R : RuleList sig var := [eqn₁, eqn₂]
  let hR : SubtermProperty R.toRules := subtermProperty_of_test rfl
  let a := nmT 1
  let b := nmT 2
  (decide (normalise R hR (decT (encT a b) b) = a),
   decide (normalise R hR (encT (decT (encT (decT a b) b) b) b) = a),
   convDec R hR (decT (encT a b) b) a,
   !convDec R hR a b)

/-! ## The unifier -/

-- **And unification computes**: the bindings a decomposition dictates, the records kept reduced so
-- that a variable bound to a variable bound to a term reaches the term, the occurs check, and the
-- clash.
/-- info: (true, true, true, false, false, true) -/
#guard_msgs in
#eval
  let x : Term sig var () := .var 0
  let y : Term sig var () := .var 1
  let a := nmT 1
  let b := nmT 2
  let one : Eqns sig var := [⟨(), encT x y, encT a (fT b)⟩]
  let chain : Eqns sig var := [⟨(), x, y⟩, ⟨(), y, a⟩]
  (((unify one []).toOption.map fun σ => decide (x.subst σ.toSubst = a)).getD false,
   ((unify one []).toOption.map fun σ => decide (y.subst σ.toSubst = fT b)).getD false,
   ((unify chain []).toOption.map fun σ => decide (x.subst σ.toSubst = a)).getD false,
   (unify [(⟨(), x, fT x⟩ : Rule sig var)] []).toOption.isSome,
   (unify [(⟨(), encT x x, encT a b⟩ : Rule sig var)] []).toOption.isSome,
   (unify [(⟨(), decT x b, decT a y⟩ : Rule sig var)] []).toOption.isSome)

/-! ## The enumerators -/

-- **And the first rule's enumerator computes**: two constraints on the same term coalesce, two on
-- different terms do not, a constraint does not coalesce with itself, and three on one term give
-- the three pairs.
/-- info: (1, 0, 0, 3) -/
#guard_msgs in
#eval
  let t : Val sig var Unit () := fun _ => nmT 1
  let t' : Val sig var Unit () := fun _ => nmT 2
  ((stepCoalesce [Procedure.XItem.ded (0 : var ()) t, Procedure.XItem.ded (1 : var ()) t]).length,
   (stepCoalesce [Procedure.XItem.ded (0 : var ()) t, Procedure.XItem.ded (1 : var ()) t']).length,
   (stepCoalesce [Procedure.XItem.ded (0 : var ()) t, Procedure.XItem.ded (0 : var ()) t]).length,
   (stepCoalesce [Procedure.XItem.ded (0 : var ()) t, Procedure.XItem.ded (1 : var ()) t,
     Procedure.XItem.ded (2 : var ()) t]).length)

-- **And the second rule's**: an equation whose two values unify gives one step, whose system is the
-- normality condition the rule leaves behind together with one record per variable the unifier
-- moves; an equation whose values clash gives none.
/-- info: (1, 3, 0) -/
#guard_msgs in
#eval
  let x : Term sig var () := .var 0
  let y : Term sig var () := .var 1
  let u : Val sig var Unit () := fun _ => encT x (nmT 1)
  let v : Val sig var Unit () := fun _ => encT (nmT 2) y
  let w : Val sig var Unit () := fun _ => decT (nmT 2) y
  ((stepConstrain [Procedure.XItem.eq u v]).length,
   ((stepConstrain [Procedure.XItem.eq u v]).head?.map List.length).getD 0,
   (stepConstrain [Procedure.XItem.eq u w]).length)

-- **And the third rule's**, which invents variables: a constraint on a public application gives one
-- step, whose system is the two new constraints and the record; a constraint on a name gives none,
-- the symbol not being public.
/-- info: (1, 3, 0) -/
#guard_msgs in
#eval
  let t : Val sig var Unit () := fun _ => encT (nmT 1) (nmT 2)
  let n : Val sig var Unit () := fun _ => nmT 1
  ((stepImitate [Procedure.XItem.ded (0 : var ()) t]).length,
   ((stepImitate [Procedure.XItem.ded (0 : var ()) t]).head?.map List.length).getD 0,
   (stepImitate [Procedure.XItem.ded (0 : var ()) n]).length)

-- **And the fourth and fifth rules'**: `Project` fires where an environment rule's ground term
-- unifies with the constraint's and its recipe is legal at that position, and `Fail` is the verdict
-- at a constraint on a private symbol with no rule to meet it — while a public head leaves `Fail`
-- silent, `Imitate` being what applies there.
/-- info: (1, 4, true, false) -/
#guard_msgs in
#eval
  let w : var () := 2
  let tG : Val sig var Unit () := fun _ => encT (nmT 2) (nmT 3)
  let tX : Val sig var Unit () := fun _ => encT (nmT 2) (Term.var 1)
  let Γ : Procedure.XSystem sig var Unit :=
    [.pub w, .know (Term.var w) tG, Procedure.XItem.ded (0 : var ()) tX]
  let nm : Val sig var Unit () := fun _ => nmT 1
  let pub : Val sig var Unit () := fun _ => encT (nmT 1) (nmT 2)
  ((stepProject Γ).length,
   ((stepProject Γ).head?.map List.length).getD 0,
   stepFail [Procedure.XItem.ded (0 : var ()) nm],
   stepFail [Procedure.XItem.ded (0 : var ()) pub])

-- **And the sixth rule's**, the only one that searches the deduction relation rather than testing
-- it: the second environment rule's value is `f` of the first's, and `f` is public, so the recipe
-- the attacker already has makes the rule redundant — while the first rule's value is a name, which
-- nothing else computes.
/-- info: (1, 3) -/
#guard_msgs in
#eval
  let w : var () := 2
  let Γ : Procedure.XSystem sig var Unit :=
    [.pub w, .know (Term.var w) (fun _ => nmT 1),
      .know (fT (Term.var w)) (fun _ => fT (nmT 1))]
  ((stepDiscard Γ).length, ((stepDiscard Γ).head?.map List.length).getD 0)

-- **And the seventh rule's**, the simplest: one new constraint, one equation and one normality
-- condition appended per environment rule, the fresh variable coming from the supply.
/-- info: (1, 5) -/
#guard_msgs in
#eval
  let w : var () := 2
  let Γ : Procedure.XSystem sig var Unit := [.pub w, .know (Term.var w) (fun _ => nmT 1)]
  ((stepRelate Γ).length, ((stepRelate Γ).head?.map List.length).getD 0)

-- **And the syntactic replacement computes**: `enc(a,b)` inside `f(enc(a,b))` becomes `c`, and a
-- term the redex does not occur in is unchanged.
/-- info: (true, true) -/
#guard_msgs in
#eval
  let ρ : ElemRepl sig var :=
    { head := .enc, args := args₂ (nmT 1) (nmT 2), target := chanT }
  (decide (replaceSyn ρ (fT (encT (nmT 1) (nmT 2))) = fT chanT),
   decide (replaceSyn ρ (fT (nmT 3)) = fT (nmT 3)))

-- **And the eighth rule's**: the value of the frame's one rule is a redex for `E₀`'s first
-- equation, so the step replaces it by the rule's right-hand side — renamed fresh — and adds a
-- normality condition per argument of the redex together with the unifier's records.
/-- info: (1, 5) -/
#guard_msgs in
#eval
  let t : Val sig var Unit () := fun _ => decT (encT (nmT 1) (nmT 2)) (nmT 2)
  let Γ : Procedure.XSystem sig var Unit := [.know (Term.var (2 : var ())) t]
  ((stepNarrow [eqn₁] Γ).length,
   ((stepNarrow [eqn₁] Γ).head?.map List.length).getD 0)

/-! ## The search

The first end-to-end run: the procedure's own loop, over the enumerators above and the equality
oracle of layer 1.
-/

-- **The empty system is resolved**, vacuously; **an equality constraint whose two values unify is
-- solved in one phase**, the system it leaves being a normality condition and two records; and
-- **one whose values clash is not solved**, no step applying and the constraint remaining.
/-- info: (true, true, false) -/
#guard_msgs in
#eval
  let x : Term sig var () := .var 0
  let y : Term sig var () := .var 1
  let u : Val sig var Unit () := fun _ => encT x (nmT 1)
  let v : Val sig var Unit () := fun _ => encT (nmT 2) y
  let w : Val sig var Unit () := fun _ => decT (nmT 2) y
  let hE : SubtermProperty (RuleList.toRules ([] : RuleList sig var)) := subtermProperty_of_test rfl
  (search 3 1 [] [] hE ([] : Procedure.XSystem sig var Unit),
   search 3 1 [] [] hE [Procedure.XItem.eq u v],
   search 3 1 [] [] hE [Procedure.XItem.eq u w])

-- **And the decompositions of a rule's left-hand side enumerate**: `dec(enc(x0,x1),x1)` has three
-- public cuts — the whole term as one hole, one that descends through `dec`, and one that descends
-- through `enc` as well — and the three groups are read off each: at the coarsest the term itself
-- is the one `lᵢ`; in the middle `enc(x0,x1)` is the `lᵢ` and `x1` a `yᵢ`, being a variable of it;
-- at the finest there is no `lᵢ` and the two variables are `z_j`s.
--
-- This is the thesis' own table (`ex:decomp_sym`, procedure.tex:919) **including the line it
-- crossed out**: the two *proper* decompositions it lists are `D₁ = dec(enc(w₁,w₂),w₂)` with
-- `n = p = 0, q = 2` and `D₂ = dec(w₁,w₂)` with `n = p = 1, q = 0`, which are the last two triples
-- below; the first, `(1, 0, 0)`, is the bare hole `D₃ = w₁` the thesis commented out, and what
-- excludes it is properness — a test the enumerators make (`isApp d.ctx`) rather than a condition
-- on the enumeration.
/-- info: (3, (1, 0, 0), (1, 1, 0), 0, 0, 2) -/
#guard_msgs in
#eval
  let l : Term sig var () := decT (encT (Term.var 0) (Term.var 1)) (Term.var 1)
  let d : Term sig (Procedure.Hole sig var) () := Term.var l
  let cs := ctxList l
  let groups := fun (D : Term sig (Procedure.Hole sig var) ()) =>
    ((lsOf D).length, (ysOf D).length, (zsOf D).length)
  (cs.length, groups (cs.getD 0 d), groups (cs.getD 1 d), groups (cs.getD 2 d))

-- **And the stopping condition's order computes**: a renamed copy with a normality condition
-- added is subsumed, one that identifies two variables is not, and a record has to find its match
-- among the other system's records.
/-- info: (true, true, false, false, true) -/
#guard_msgs in
#eval
  let Γ : Procedure.XSystem sig var Unit :=
    [.pub (τ := ()) 0, .ded (τ := ()) 1 (fun _ => Term.var 0)]
  let Γ' : Procedure.XSystem sig var Unit :=
    [.pub (τ := ()) 5, .ded (τ := ()) 7 (fun _ => Term.var 5),
     .norm (τ := ()) (fun _ => Term.var 5)]
  let Δ : Procedure.XSystem sig var Unit :=
    [.pub (τ := ()) 5, .ded (τ := ()) 7 (fun _ => Term.var 7)]
  let Γr : Procedure.XSystem sig var Unit := Γ ++ [.solFo (τ := ()) 3 (fun _ => Term.var 0)]
  (subsumesTest Γ Γ, subsumesTest Γ Γ', subsumesTest Γ Δ, subsumesTest Γr Γ',
   subsumesTest Γr (Γ' ++ [.solFo (τ := ()) 9 (fun _ => Term.var 5)]))

-- **And the supply above a reserved block computes**: one above the largest of the set it is
-- asked to avoid and of the block, whichever is larger.
/-- info: (8, 4) -/
#guard_msgs in
#eval
  let B : Finset ℕ := {5, 7}
  ((freshNatAbove B).fresh ({⟨(), 3⟩} : Finset (Sigma var)) (),
   (freshNatAbove (∅ : Finset ℕ)).fresh ({⟨(), 3⟩} : Finset (Sigma var)) ())

end Compute
