import Tool.Witness
import Tool.Encode
import Compute.Search
import Procedure.Travel

/-!
# The second mode: S-equivalence

§4.6's second half decides **inclusion**, and the criterion it rests on is Proposition 4.5(2): a
standard derivation from `Σ` collects a set `Ψ` of *visible equations between recipes* — equations
that hold in `Σ`'s own frame — and `Σ ⊆ Σ'` fails exactly when one of them **fails in `Σ'`'s**.

So the tool's second mode takes a second frame and asks that question of the equations the search
has collected. What it answers positively is the half that carries a witness:

> here is a pair of recipes that compute the same value in `Σ` and different values in `Σ'`

The pieces of that answer are proved, and the question is asked of a **standard** system. The test
pair is appended at chapter 3's level, so the encoding is Definition 4.7's form (a)
(`xStdA_encodedTest`); the shape travels along the derivation (`XStandard.stdStar`); and only form
(c) survives resolution, so the system the tool prints is in form (c) at one of its four readings
(`xStdC_of_equivFind`). The equation's *failing* side is this file's business and is decided by
layer 1's oracle — under the solution the criterion compares it under, which is what `fo` is doing
here (`equivTest_sound`, finding 149); its *holding* side is Proposition 4.5(1)'s, the canonical
solution satisfying every item of a resolved system, equations included (`canonSol_spec`).

What is **not** yet assembled is the step from those pieces to "inclusion fails".
`exists_xSol_not_sol_of_eqn_cases` is the chapter's forward half and it is proved, but instantiating
it here still asks for the closing substitution of the equation's binders, for the recipe's legality
at the test's surviving constraint (finding 111's territory) and for finding 148's normality
obligation. The verdict says what the pieces give and no more.

And a *negative* answer — no equation of `Ψ` refutes — is inclusion only through the backward half,
three of whose hypotheses are still the thesis' own assumptions rather than theorems
(`sol_of_canonical_sol`). So the verdict for "no distinguishing equation" says that, and no more.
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
mentions and the equation's own binders; the canonical solution closes the middle one — it keeps a
parameter and gives everything else a public constant — so what is evaluated in the other frame is
a recipe over that frame's own parameters and the equation's binders, which is what the criterion's
reading asks for.

And that reading is `Φ'λ₀'`, **not** `Φ'`: `prop:syst_resolus`(2) compares the two sides under the
other system's first-order solution, which is `fo (csRead W Γ₂ θ₀) Γ₂` — the frame's published
values instantiated by the recipes the first system's solution gives. Reading them under the
identity instead is right only when the other frame's values are closed, which Definition 3.12 does
not require (finding 149), so the tool computes `fo`: `csRead` is decidable
(`decidableMemCsPars`) and `fo` is a fold.
-/

/-- **A recipe evaluated in the other system's frame, under the solution the criterion compares it
under.** This *is* the criterion's expression, so `equivTest_sound` hands back
`prop:syst_resolus`(2)'s own hypothesis at the open equation, and `not_eqv_subst_of_closing` is all
that stands between it and the closed one. -/
def evalIn (Γ₂ : CSystem sig var Unit) (W : ∀ τ : sig.Srt, var τ → var τ)
    (rc : Subst sig var var) (M : Term sig var ()) : Term sig var () :=
  dsubst (fo (csRead W Γ₂ rc) Γ₂) (M.subst rc) ()

/-- **The test**: the first equation of `Ψ` that fails in the other frame.

One word about the sharing, because this predicate is what the search *prunes* with (`refutes`), so
it runs at every system the search reaches and its cost is multiplied by the whole search: the
canonical solution is a fold along the system whose result is a pair of closures, so it is built
**once** here rather than once — three times, in fact — per equation.

Finding 148 is why the *normality* of the equation's own value is **not** tested here. It is an
obligation on the witness `prop:syst_resolus`(2) builds, but it is an obligation on the recipe the
witness puts at `X*`, which may be either side of the equation or any recipe `⋈`-related to them —
and in `examples/handshake.txt` the side the tool reports first is precisely the reducible one, so
testing that side rejects the right answer. -/
def equivTest (fuel : Nat) (E : List (Rule sig var)) (Λ : XSystem sig var Unit)
    (h : kindsTest Λ = true) (Γ₂ : CSystem sig var Unit)
    (W : ∀ τ : sig.Srt, var τ → var τ) :
    Option (Term sig var () × Term sig var ()) :=
  let σ := canonSol Λ E h
  (eqnPairs Λ).find? fun p =>
    convDec E fuel (evalIn Γ₂ W σ.1 p.1) (evalIn Γ₂ W σ.1 p.2) == some false

/-- **And what a positive answer means**: the two recipes the tool prints are an equation the
system has collected, and they compute **inconvertible** values in the other frame. With
Proposition 4.5(2)'s forward half that is a refutation of inclusion; here it is the oracle's
business, and the oracle answers `some false` only when the two normal forms differ. -/
theorem equivTest_sound {fuel : Nat} {E : List (Rule sig var)} {Λ : XSystem sig var Unit}
    {h : kindsTest Λ = true} {Γ₂ : CSystem sig var Unit}
    {W : ∀ τ : sig.Srt, var τ → var τ} {M N : Term sig var ()}
    (hconf : Confluent (RuleList.toRules E))
    (hw : equivTest fuel E Λ h Γ₂ W = some (M, N)) :
    (∃ Zs, XItem.eqn Zs M N ∈ Λ) ∧
      ¬ Conv (RuleList.toRules E) (evalIn Γ₂ W (canonSol Λ E h).1 M)
        (evalIn Γ₂ W (canonSol Λ E h).1 N) := by
  simp only [equivTest] at hw
  have hmem := List.mem_of_find?_eq_some hw
  have hprop := List.find?_eq_some_iff_append.mp hw
  obtain ⟨htest, -⟩ := hprop
  rw [beq_iff_eq] at htest
  refine ⟨mem_eqnPairs hmem, fun hc => ?_⟩
  exact absurd ((convDec_sound hconf htest).mpr hc) (by simp)

/-! ## Definition 4.7's test pair

§4.6's second half is stated for **standard** systems: the question `Σ ⊆ Σ'` is asked of `Σ` with a
test appended — two constraints of maximal arity and the equality between what they deduce — and
that test is what *drives* the collection of `Ψ`. Without it a pair of frames gives the procedure
nothing to do, and the only equations it collects are the ones `Discard` finds between literally
redundant rules of the frame.

The test is appended at **chapter 3's** level, to the system the user wrote, and the encoding then
carries it over: `ofCSystemW_append` says the encoding of `Γ ++ sTest x y` *is* the encoding of `Γ`
with the three items appended, so `xStdA_ofCSystemW` gives Definition 4.7's form (a) and
`xSysOk_ofCSystemW` gives the invariant bundle a standard derivation carries — both for free, where
appending the already-encoded test would have asked for each again. What the choice costs is that
the test's two second-order names are the ones the encoding mints for its two constraints rather
than two more members of the fresh supply, which changes nothing but the numbering the tool prints.

The two first-order variables are taken above everything the system mentions (`maxVar`), which is
the freshness `prop:syst_resolus`(2) asks of the test pair; the arithmetic of `Wof`'s shift is what
keeps all four apart.
-/

/-- **A variable the system binds is one it mentions.** -/
theorem csBound_subset_xVars {Γ₀ : CSystem sig var Unit} {p : Sigma var}
    (hp : p ∈ csBound Γ₀) : p ∈ xVars (ofCSystem Γ₀) :=
  mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (by rwa [xBound_ofCSystem]))

/-- **And so is one it asks a recipe for.** -/
theorem csDed_subset_xVars {Γ₀ : CSystem sig var Unit} {p : Sigma var}
    (hp : p ∈ csDed Γ₀) : p ∈ xVars (ofCSystem Γ₀) :=
  mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ (by rwa [xDed_ofCSystem])))

/-- **`maxVar` grows with the system.** -/
theorem maxVar_mono {Γ Δ : CSystem sig var Unit}
    (h : xVars (ofCSystem Γ) ⊆ xVars (ofCSystem Δ)) : maxVar Γ ≤ maxVar Δ := by
  rw [maxVar, maxVar]
  refine Nat.succ_le_succ (Finset.sup_mono ?_)
  intro n hn
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
  exact Finset.mem_image.mpr ⟨p, mem_xVarsFinset.mpr (h (mem_xVarsFinset.mp hp)), rfl⟩

theorem one_le_maxVar (Γ : CSystem sig var Unit) : 1 ≤ maxVar Γ := by
  rw [maxVar]
  exact Nat.le_add_left 1 _

/-- **The two first-order variables the test uses**: above a bound the caller supplies, and both
multiples of 3, which is the residue the printer writes `x…` — the encoding's shift then puts the
two names it gives them at residue 1, which it writes `X…`.

The bound is a parameter and not `maxVar Γ₀` because the test has to be fresh for **both** systems
of an S-equivalence question: `prop:syst_resolus`(2) appends it to `Σ'` as well, and asks there that
its two variables be unbound (`hxb`) and not parameters (`hxpar`). Taking it above the first system
only would let it collide with a name of the second (finding 150). -/
def testFo (n : ℕ) : var () × var () := (3 * n, 3 * n + 3)

@[simp] theorem testFo_fst (n : ℕ) : (testFo n).1 = 3 * n := rfl

@[simp] theorem testFo_snd (n : ℕ) : (testFo n).2 = 3 * n + 3 := rfl

theorem not_lt_testFo_fst {Γ₀ : CSystem sig var Unit} {n : ℕ} (hn : maxVar Γ₀ ≤ n) :
    ¬ 3 * n < maxVar Γ₀ := by omega

theorem not_lt_testFo_snd {Γ₀ : CSystem sig var Unit} {n : ℕ} (hn : maxVar Γ₀ ≤ n) :
    ¬ 3 * n + 3 < maxVar Γ₀ := by omega

/-- **The question chapter 3 poses**: the system with the test appended. -/
def withTestCS (n : ℕ) (Γ₀ : CSystem sig var Unit) : CSystem sig var Unit :=
  Γ₀ ++ sTest (testFo n).1 (testFo n).2

/-- The names the encoding gives that system's constraints. -/
def testW (n : ℕ) (Γ₀ : CSystem sig var Unit) : ∀ τ : sig.Srt, var τ → var τ :=
  Wof (withTestCS n Γ₀)

/-- **The system the search runs from.** -/
def encodedTest (n : ℕ) (Γ₀ : CSystem sig var Unit) : XSystem sig var Unit :=
  ofCSystemW (testW n Γ₀) (withTestCS n Γ₀)

/-- **The system with the test appended mentions the test's variables**, so its own bound is above
them — which is the gap the encoding's shift needs in order to keep all four names apart. -/
theorem testFo_lt_maxVar_withTestCS (n : ℕ) (Γ₀ : CSystem sig var Unit) :
    3 * n + 3 < maxVar (withTestCS n Γ₀) := by
  have hmem : (⟨(), (testFo n).2⟩ : Sigma var) ∈ csDed (withTestCS n Γ₀) := by
    simp [withTestCS, sTest, csDed, Item.dedVar]
  have h := lt_maxVar (csDed_subset_xVars hmem)
  simpa using h

/-- **A name is outside the encoding when it is neither one of the system's own variables nor one
of the names the encoding mints** (`xVars_ofCSystemW_subset`). -/
theorem not_mem_xVars_encodedOf {Γ₀ : CSystem sig var Unit} {n : ℕ} {m : ℕ}
    (h1 : ¬ m < maxVar Γ₀)
    (h2 : ∀ z : ℕ, z < maxVar Γ₀ → m ≠ testW n Γ₀ () z) :
    (⟨(), m⟩ : Sigma var) ∉ xVars (ofCSystemW (testW n Γ₀) Γ₀) := by
  intro hc
  rcases xVars_ofCSystemW_subset Γ₀ hc with hc' | ⟨q, hq, hc'⟩
  · exact h1 (lt_maxVar hc')
  · exact h2 q.2 (lt_maxVar (csDed_subset_xVars hq)) (by simpa using hc')

/-- The test's first variable is outside it. -/
theorem testFo_notMem_fst {Γ₀ : CSystem sig var Unit} {n : ℕ} (hn : maxVar Γ₀ ≤ n) :
    (⟨(), (testFo n).1⟩ : Sigma var) ∉ xVars (ofCSystemW (testW n Γ₀) Γ₀) := by
  refine not_mem_xVars_encodedOf (by simpa using not_lt_testFo_fst hn) fun z hz hc => ?_
  have hgap := testFo_lt_maxVar_withTestCS n Γ₀
  simp only [testFo_fst, testW, Wof] at hc
  omega

/-- And so is the second. -/
theorem testFo_notMem_snd {Γ₀ : CSystem sig var Unit} {n : ℕ} (hn : maxVar Γ₀ ≤ n) :
    (⟨(), (testFo n).2⟩ : Sigma var) ∉ xVars (ofCSystemW (testW n Γ₀) Γ₀) := by
  refine not_mem_xVars_encodedOf (by simpa using not_lt_testFo_snd hn) fun z hz hc => ?_
  have hgap := testFo_lt_maxVar_withTestCS n Γ₀
  simp only [testFo_snd, testW, Wof] at hc
  omega

/-- **And so are the two names the encoding gives them**, the shift being injective and the test's
variables not among the system's. -/
theorem testW_notMem (n : ℕ) (Γ₀ : CSystem sig var Unit) {m : ℕ} (hm : ¬ m < maxVar Γ₀) :
    (⟨(), testW n Γ₀ () m⟩ : Sigma var) ∉ xVars (ofCSystemW (testW n Γ₀) Γ₀) := by
  refine not_mem_xVars_encodedOf (by simp only [testW, Wof]; omega) fun z hz hc => ?_
  simp only [testW, Wof] at hc
  omega

/-- **Form (a), at the encoding of the question chapter 3 poses.** -/
theorem xStdA_encodedTest {Γ₀ : CSystem sig var Unit} {n : ℕ} (hn : maxVar Γ₀ ≤ n) :
    XStdA (testW n Γ₀ () (testFo n).1) (testW n Γ₀ () (testFo n).2)
      (testFo n).1 (testFo n).2 (encodedTest n Γ₀) :=
  xStdA_ofCSystemW (testW_notMem n Γ₀ (by simpa using not_lt_testFo_fst hn))
    (testW_notMem n Γ₀ (by simpa using not_lt_testFo_snd hn))
    (testFo_notMem_fst hn) (testFo_notMem_snd hn)

/-- **The system the question is asked of is well formed**, the test's two variables being fresh
and distinct (`sysWF_append_sTest`). -/
theorem sysWF_withTestCS {Γ₀ : CSystem sig var Unit} {n : ℕ} (hwf : SysWF Γ₀)
    (hn : maxVar Γ₀ ≤ n) : SysWF (withTestCS n Γ₀) :=
  sysWF_append_sTest hwf
    (fun hc => absurd (lt_maxVar (csBound_subset_xVars hc))
      (by simpa using not_lt_testFo_fst hn))
    (fun hc => absurd (lt_maxVar (csBound_subset_xVars hc))
      (by simpa using not_lt_testFo_snd hn))
    (by simp [testFo])

/-- **And its encoding carries the invariant bundle a standard derivation needs.** -/
theorem xSysOk_encodedTest {Γ₀ : CSystem sig var Unit} {n : ℕ} (hwf : SysWF Γ₀)
    (hn : maxVar Γ₀ ≤ n) : XSysOk (encodedTest n Γ₀) :=
  xSysOk_ofCSystemW (wfresh_Wof _) (sysWF_withTestCS hwf hn)

/-- **So a standard derivation from the tool's input reaches a system in form (c)** once it is
resolved — at one of the four readings finding 145 forced. This is the criterion's hypothesis on
`Σ`, discharged. -/
theorem xStdC_of_stdStar_encodedTest {Γ₀ : CSystem sig var Unit} {n : ℕ} {E R : Rules sig var}
    {Λ : XSystem sig var Unit} (hwf : SysWF Γ₀) (hn : maxVar Γ₀ ≤ n)
    (hder : XStdStar R (encodedTest n Γ₀) Λ) (hres : XResolved E R Λ) :
    XStdC (testW n Γ₀ () (testFo n).1) (testW n Γ₀ () (testFo n).2)
          (testFo n).1 (testFo n).2 Λ ∨
      XStdC (testW n Γ₀ () (testFo n).1) (testW n Γ₀ () (testFo n).2)
          (testFo n).2 (testFo n).1 Λ ∨
      XStdC (testW n Γ₀ () (testFo n).2) (testW n Γ₀ () (testFo n).1)
          (testFo n).1 (testFo n).2 Λ ∨
      XStdC (testW n Γ₀ () (testFo n).2) (testW n Γ₀ () (testFo n).1)
          (testFo n).2 (testFo n).1 Λ :=
  xStdC_of_stdStar_ofCSystemW (wfresh_Wof _) (sysWF_withTestCS hwf hn)
    (testW_notMem n Γ₀ (by simpa using not_lt_testFo_fst hn))
    (testW_notMem n Γ₀ (by simpa using not_lt_testFo_snd hn))
    (testFo_notMem_fst hn) (testFo_notMem_snd hn) (by simp [testFo]) hder hres

/-! ## The search, and the first refuting equation

The criterion's forward half reads the equation off **a** resolved system a standard derivation
reaches, so the scan is over every system the search collects rather than over the first resolved
one: a derivation that has gone further has collected more equations, and any of them will do.
-/

/-- **The test the scan threads through the search**: a system is what the question is looking for
when it is resolved and one of its equations fails in the other frame. -/
def refutes (fuel : Nat) (E : List (Rule sig var)) (Γ₂ : CSystem sig var Unit)
    (W : ∀ τ : sig.Srt, var τ → var τ) (Λ : XSystem sig var Unit) : Bool :=
  if resolvedTest fuel E E Λ = some true then
    if h : kindsTest Λ = true then (equivTest fuel E Λ h Γ₂ W).isSome else false
  else false

/-- **The scan**: the first system the search reaches that refutes, with the equation that does it.
Threading the test through the search is what makes it stop there (`stdFind`) rather than build
every system a standard derivation reaches and look afterwards. -/
def equivFind (fuel depth phases : Nat) (E : List (Rule sig var))
    (Γ₀ Γ₂ : CSystem sig var Unit) :
    Option (XSystem sig var Unit × Term sig var () × Term sig var ()) :=
  let n := max (maxVar Γ₀) (maxVar Γ₂)
  match stdFind fuel depth E (refutes fuel E Γ₂ (testW n Γ₀)) phases (encodedTest n Γ₀) with
  | none => none
  | some Λ =>
    if h : kindsTest Λ = true then
      (equivTest fuel E Λ h Γ₂ (testW n Γ₀)).map fun p => (Λ, p.1, p.2)
    else none

/-- **And the system it stops at is standard, in form (c).** The search's own soundness gives the
derivation (`stdFind_mem`, `stdReach_sound`), the test it passed gives Definition 4.4's
resolvedness (`resolved_of_test`), and the two together are the hypotheses
`prop:syst_resolus`(2) makes about `Σ`. So the criterion's reading of the system the tool prints is
not an assumption: it is what the search produces, from the question as chapter 3 poses it. -/
theorem xStdC_of_equivFind {fuel depth phases : Nat} {E : List (Rule sig var)}
    {Γ₀ Γ₂ : CSystem sig var Unit} {Λ : XSystem sig var Unit} {M N : Term sig var ()}
    (hconf : Confluent (RuleList.toRules E)) (hwf : SysWF Γ₀)
    (h : equivFind fuel depth phases E Γ₀ Γ₂ = some (Λ, M, N)) :
    letI n := max (maxVar Γ₀) (maxVar Γ₂)
    XStdC (testW n Γ₀ () (testFo n).1) (testW n Γ₀ () (testFo n).2)
          (testFo n).1 (testFo n).2 Λ ∨
      XStdC (testW n Γ₀ () (testFo n).1) (testW n Γ₀ () (testFo n).2)
          (testFo n).2 (testFo n).1 Λ ∨
      XStdC (testW n Γ₀ () (testFo n).2) (testW n Γ₀ () (testFo n).1)
          (testFo n).1 (testFo n).2 Λ ∨
      XStdC (testW n Γ₀ () (testFo n).2) (testW n Γ₀ () (testFo n).1)
          (testFo n).2 (testFo n).1 Λ := by
  rw [equivFind] at h
  split at h
  case h_1 => exact absurd h (by simp)
  case h_2 Λ' hf =>
    split at h
    case isFalse => exact absurd h (by simp)
    case isTrue hk =>
      obtain ⟨p, -, hp⟩ := Option.map_eq_some_iff.mp h
      obtain rfl : Λ' = Λ := by
        rw [Prod.mk.injEq] at hp
        exact hp.1
      obtain ⟨hmem, href⟩ := stdFind_mem phases _ _ hf
      refine xStdC_of_stdStar_encodedTest (E := RuleList.toRules E) hwf (le_max_left _ _)
        (stdReach_sound phases _ _ hmem) ?_
      rw [refutes] at href
      split at href
      case isFalse => exact absurd href (by simp)
      case isTrue hres => exact xResolved_renClosureInj (resolved_of_test hconf hres)

end Tool
