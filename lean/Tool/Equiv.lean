import Tool.Witness
import Tool.Encode
import Compute.Search
import Compute.Values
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
here (`equivTest_sound`, finding 149). Its *holding* side is **not** proved: `XItemOk` makes an
`eqn` item vacuous — Definition 4.3's only use of `Ψ` is condition (vi), which relates `θ` and `λ`
through `⋈_Ψ` and does not say the equations are true in the frame — so "the equations of `Ψ` hold
in `Σ`'s own frame" is an invariant the development still owes (finding 154). The forward half does
not need it in that form; what it needs is the one condition on the witness' recipe below, which is
the same fact in the shape the witness spends it.

And the step from those pieces to "inclusion fails" is assembled:
`exists_xSol_not_sol_of_equivFind` instantiates the chapter's forward half
(`exists_xSol_not_sol_of_eqn_cases`) at what the tool computes, discharging fifteen of its sixteen
hypotheses from the construction of the question — the test's own freshness, the canonical
solution, and the oracle's answer with the equation's binders already closed. The sixteenth is the
recipe the witness puts on the `λ` side (findings 148, 151, 153), and it is three statements about a
term the tool has in hand, all three **decidable** at the system the tool has in hand. So the tool
decides them: `dedNormTest` for the frame deriving the recipe to a value in normal form,
`recipeTest` and `noPubAfterTest` for its legality where the test's surviving constraint stands
(finding 155). On a run where the three answer yes — which they do on every example of
`examples/`, `handshake.txt` and `guessing.txt` included, which are the ones finding 148 was raised
at — `exists_xSol_not_sol_of_equivFind_of_tests` gives the refutation of inclusion with nothing left
over but the chapter's own hypotheses about `ℛ`. The verdict reports which way they went.

And a *negative* answer — no equation of `Ψ` refutes — is inclusion only through the backward half,
three of whose hypotheses are still the thesis' own assumptions rather than theorems
(`sol_of_canonical_sol`). So the verdict for "no distinguishing equation" says that, and no more.
-/

namespace Tool

open Preliminaires Specification Procedure Compute

/-! ## The equations a system has collected -/

/-- **`Ψ`, as a list of equations.** Each carries its **binders**: an equation of `Ψ` is
universally quantified over the variables `Context-1` invents and whose recipes its right-hand side
cannot keep, and what the criterion refutes is an *instance* of it. So the binders travel with the
two recipes and `closeOf` picks the instance. -/
def eqnPairs : XSystem sig var Unit →
    List (List (Sigma var) × Term sig var () × Term sig var ())
  | [] => []
  | .eqn Zs M N :: rest => (Zs, M, N) :: eqnPairs rest
  | _ :: rest => eqnPairs rest

theorem mem_eqnPairs : ∀ {Λ : XSystem sig var Unit} {Zs : List (Sigma var)}
    {M N : Term sig var ()}, (Zs, M, N) ∈ eqnPairs Λ → XItem.eqn Zs M N ∈ Λ
  | [], _, _, _, h => by simp [eqnPairs] at h
  | it :: rest, Zs, M, N, h => by
    cases it with
    | eqn Zs' M' N' =>
      rw [eqnPairs, List.mem_cons] at h
      rcases h with h | h
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_eqnPairs h)
    | _ => exact List.mem_cons_of_mem _ (mem_eqnPairs (Λ := rest) h)

/-- **The instance the criterion refutes**: the binders go to public constants.

`prop:syst_resolus`(2)'s witness puts a **recipe** at the test pair, and a recipe has no room for a
variable an equation of `Ψ` universally quantifies. So the closing sends each binder to one of
§3.1.1's public constants — which a recipe may mention and which `freeConstsInfinite_sig`
supplies — indexed by the variable's own number, so distinct binders get distinct constants and no
fresh supply has to be threaded through the test.

Closing **here**, before the equation is evaluated, rather than leaving it to the forward half, is
what makes the test the right one. The inequality the criterion spends is between the two *closed*
sides; testing the open ones instead and closing afterwards would need the binders to be fresh for
the **second** system as well, since the closing has to commute with that system's frame, and the
procedure's freshness — being relative to `Σ` — does not give that (finding 152). -/
def closeOf (Zs : List (Sigma var)) : Subst sig var var :=
  fun τ z => if (⟨τ, z⟩ : Sigma var) ∈ Zs then pcT z else Term.var z

/-- **It leaves alone everything the equation does not bind**, which is `hμ`. -/
theorem closeOf_of_not_mem {Zs : List (Sigma var)} {τ : sig.Srt} {z : var τ}
    (h : (⟨τ, z⟩ : Sigma var) ∉ Zs) : closeOf Zs τ z = Term.var z := by
  simp [closeOf, h]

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
    (rc : Subst sig var var) (Zs : List (Sigma var)) (M : Term sig var ()) :
    Term sig var () :=
  dsubst (fo (csRead W Γ₂ rc) Γ₂) ((M.subst rc).subst (closeOf Zs)) ()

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
    Option (List (Sigma var) × Term sig var () × Term sig var ()) :=
  let σ := canonSol Λ E h
  (eqnPairs Λ).find? fun q =>
    convDec E fuel (evalIn Γ₂ W σ.1 q.1 q.2.1) (evalIn Γ₂ W σ.1 q.1 q.2.2) == some false

/-- **And what a positive answer means**: the two recipes the tool prints are an equation the
system has collected, and the instance of it the closing picks computes **inconvertible** values in
the other frame. With Proposition 4.5(2)'s forward half that is a refutation of inclusion; here it
is the oracle's business, and the oracle answers `some false` only when the two normal forms
differ. -/
theorem equivTest_sound {fuel : Nat} {E : List (Rule sig var)} {Λ : XSystem sig var Unit}
    {h : kindsTest Λ = true} {Γ₂ : CSystem sig var Unit}
    {W : ∀ τ : sig.Srt, var τ → var τ} {Zs : List (Sigma var)} {M N : Term sig var ()}
    (hconf : Confluent (RuleList.toRules E))
    (hw : equivTest fuel E Λ h Γ₂ W = some (Zs, M, N)) :
    XItem.eqn Zs M N ∈ Λ ∧
      ¬ Conv (RuleList.toRules E) (evalIn Γ₂ W (canonSol Λ E h).1 Zs M)
        (evalIn Γ₂ W (canonSol Λ E h).1 Zs N) := by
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

/-- **And they are distinct**, which is the freshness of the pair *within* the test. -/
theorem testFo_ne (n : ℕ) : (testFo n).1 ≠ (testFo n).2 := by
  change (3 * n : ℕ) ≠ 3 * n + 3
  omega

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
    Option (XSystem sig var Unit × List (Sigma var) ×
      Term sig var () × Term sig var ()) :=
  let n := max (maxVar Γ₀) (maxVar Γ₂)
  match stdFind fuel depth E (refutes fuel E Γ₂ (testW n Γ₀)) phases (encodedTest n Γ₀) with
  | none => none
  | some Λ =>
    if h : kindsTest Λ = true then
      (equivTest fuel E Λ h Γ₂ (testW n Γ₀)).map fun q => (Λ, q)
    else none

/-- **And the system it stops at is standard, in form (c).** The search's own soundness gives the
derivation (`stdFind_mem`, `stdReach_sound`), the test it passed gives Definition 4.4's
resolvedness (`resolved_of_test`), and the two together are the hypotheses
`prop:syst_resolus`(2) makes about `Σ`. So the criterion's reading of the system the tool prints is
not an assumption: it is what the search produces, from the question as chapter 3 poses it. -/
theorem xStdC_of_equivFind {fuel depth phases : Nat} {E : List (Rule sig var)}
    {Γ₀ Γ₂ : CSystem sig var Unit} {Λ : XSystem sig var Unit} {Zs : List (Sigma var)}
    {M N : Term sig var ()}
    (hconf : Confluent (RuleList.toRules E)) (hwf : SysWF Γ₀)
    (h : equivFind fuel depth phases E Γ₀ Γ₂ = some (Λ, Zs, M, N)) :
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


/-! ## The forward half, at the tool

The pieces above are what `prop:syst_resolus`(2)'s forward half asks about `Σ`, and
`exists_xSol_not_sol_of_eqn_cases` is that half. Instantiating it here is a bookkeeping exercise in
sixteen hypotheses, and all but one of them is settled by the construction of the question:

* `hXY`, `hxy`, `hWx`, `hWy`, `hWinj` — `testFo` keeps the two first-order variables apart and
  `Wof`'s shift is injective, which is also what keeps the four names apart;
* `hXp`, `hYp` — the two names the encoding mints for the test's constraints are not parameters of
  the question, and no rule of the procedure publishes a parameter or takes one away, so they are
  not parameters of anything the search reaches either (`xPars_eq_of_derivation'`);
* `hrc`, `hsat` — the canonical solution satisfies what the search reaches
  (`canonSol_spec_encodedTest`);
* `hlink` — the canonical solution is its own `θ`, so this is reflexivity;
* `hxpar`, `hypar`, `hxded`, `hyded`, `hxb` — the test pair sits above `maxVar Γ₂` as well as
  `maxVar Γ₀`, which is exactly what finding 150 asked the bound for;
* `hit`, `hμ`, `hne` — `equivTest_sound`, with the binders closed before the equation is evaluated
  (`closeOf`), so nothing stands between the oracle's answer and the inequality the criterion
  spends.

What is left is the **one** condition finding 151 isolated, on the recipe the witness puts on the
`λ` side: a representative of the equation's `⋈`-class that the frame derives, whose value is
normal, and which is legal where the test's surviving constraint stands. That stays a hypothesis
here — findings 148, 153 and 154 — and it is the open mathematics of this half; its positional
half is decided below rather than assumed (finding 155).
-/

section Forward

variable {fuel depth phases n : ℕ} {E : List (Rule sig var)}
  {Γ₀ Γ₂ : CSystem sig var Unit} {Λ : XSystem sig var Unit}

/-- **A variable the system takes as a parameter is one it mentions.** -/
theorem csPars_subset_xVars {p : Sigma var} (hp : p ∈ csPars Γ₀) :
    p ∈ xVars (ofCSystem Γ₀) :=
  mem_xVars_of_mem_xIntro
    (xBound_subset_xIntro _ (xPars_subset_xBound _ (by rwa [xPars_ofCSystem])))

/-- **The names the encoding mints are not parameters of the question**, the shift putting them
above every index the system with the test appended mentions. -/
theorem testW_not_mem_csPars (n : ℕ) (Γ₀ : CSystem sig var Unit) (m : ℕ) :
    (⟨(), testW n Γ₀ () m⟩ : Sigma var) ∉ csPars (withTestCS n Γ₀) := fun hc => by
  have h : m + (3 * maxVar (withTestCS n Γ₀) + 1) < maxVar (withTestCS n Γ₀) :=
    lt_maxVar (csPars_subset_xVars hc)
  omega

/-- **And so not of anything the search reaches**: `xPars_eq_of_step` says every rule's effect on
the parameters is an equality, so the set the question starts with is the set the search ends
with. -/
theorem testW_not_mem_xPars {R : Rules sig var} (hder : XStdStar R (encodedTest n Γ₀) Λ)
    (m : ℕ) : (⟨(), testW n Γ₀ () m⟩ : Sigma var) ∉ xPars Λ := by
  rw [xPars_eq_of_derivation' hder.toTransStar, encodedTest, xPars_ofCSystemW]
  exact testW_not_mem_csPars n Γ₀ m

/-- **And the canonical solution satisfies what the search reaches**, which is `canonSol_spec` with
the three properties of the starting system supplied by the encoding of the question chapter 3
poses and carried along the derivation. -/
theorem canonSol_spec_encodedTest {R : Rules sig var}
    (hRfree : ∀ p ∈ R, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs →
      ¬ FreeSem (RuleList.toRules E) f)
    (hwf : SysWF Γ₀) (hn : maxVar Γ₀ ≤ n) (hder : XStdStar R (encodedTest n Γ₀) Λ)
    (hres : XResolved (RuleList.toRules E) R Λ) (hk : kindsTest Λ = true) :
    RcOk (canonSol Λ E hk).1 Λ ∧
      XSatBy (RuleList.toRules E) R false (canonSol Λ E hk).1 (canonSol Λ E hk).2 Λ := by
  have hok := xSysOk_encodedTest hwf hn
  refine canonSol_spec hRfree (xSysWF_of_derivation' hok.wf hok.nps hder.toTransStar)
    (xSigmaOk_of_derivation' hok.wf hok.nps ?_ hder.toTransStar) hres hk
  rw [encodedTest]
  exact xValsOk_ofCSystemW _

/-! ### The witness' recipe, decided

Finding 151's one condition on the recipe the witness puts on the `λ` side is three statements about
a term the tool has in hand, and all three are **decidable** at the system it has in hand. So the
tool decides them rather than assuming them, as it does for well-formedness (`sysWFTest`), for
§4.1's kinds (`kindsTest`) and for Definition 4.4 (`resolvedTest`).

Taking the recipe to be the equation's own first side, closed, makes `hAeq` reflexivity. What is
left is that the frame **derives** it to a value in normal form — `values` enumerates the values a
recipe computes and `step?` decides normality, so this is a `find?` — and that it is a legal recipe,
which is a public term over the system's parameters. The positional half of the legality is
`noPubAfterTest` above.
-/

def frameFacts (Λ : XSystem sig var Unit) (rc : Subst sig var var)
    (lv : ∀ τ : sig.Srt, var τ → Val sig var Unit τ) : List (XFact sig var Unit) :=
  Λ.filterMap (XItem.fact rc lv)

theorem mem_xFacts_of_mem_frameFacts {Λ : XSystem sig var Unit} {rc : Subst sig var var}
    {lv : ∀ τ : sig.Srt, var τ → Val sig var Unit τ} {F : XFact sig var Unit}
    (h : F ∈ frameFacts Λ rc lv) : F ∈ xFacts rc lv Λ := by
  rw [frameFacts, List.mem_filterMap] at h
  obtain ⟨it, hit, hF⟩ := h
  exact List.mem_map.mpr ⟨it, hit, hF⟩

/-- **The witness' derivation, decided**: the first value the frame derives the recipe to that is
in normal form. -/
def dedNormTest (E : List (Rule sig var)) (Λ : XSystem sig var Unit) (rc : Subst sig var var)
    (lv : ∀ τ : sig.Srt, var τ → Val sig var Unit τ) (A : Term sig var ()) :
    Option (Val sig var Unit ()) :=
  (values (frameFacts Λ rc lv) A).find? fun v => (step? E (v ())).isNone

/-- **And what it decides**: `hAded` and `hAnorm`, the two halves of finding 151's condition that
are about the frame. -/
theorem dedNormTest_sound {E : List (Rule sig var)} {Λ : XSystem sig var Unit}
    {rc : Subst sig var var} {lv : ∀ τ : sig.Srt, var τ → Val sig var Unit τ}
    {A : Term sig var ()} {v : Val sig var Unit ()}
    (h : dedNormTest E Λ rc lv A = some v) :
    XDed (xFacts rc lv Λ) A v ∧
      ∀ i : Unit, Normal (renClosureInj (RuleList.toRules E)) (v i) := by
  rw [dedNormTest] at h
  have hmem := List.mem_of_find?_eq_some h
  obtain ⟨hnorm, -⟩ := List.find?_eq_some_iff_append.mp h
  refine ⟨(values_sound hmem).mono fun F hF => mem_xFacts_of_mem_frameFacts hF, fun i => ?_⟩
  rw [Subsingleton.elim i ()]
  exact normal_renClosureInj_iff.mpr (step?_eq_none (Option.isNone_iff_eq_none.mp hnorm))

/-- **And the recipe's legality, decided**: a public term over the system's parameters. -/
def recipeTest (Λ : XSystem sig var Unit) (A : Term sig var ()) : Bool :=
  decide (PubTerm A) && decide (A.varFinset ⊆ xParsFinset Λ)

theorem xRecipe_of_recipeTest {Λ : XSystem sig var Unit} {A : Term sig var ()}
    (h : recipeTest Λ A = true) : XRecipe Λ A := by
  rw [recipeTest, Bool.and_eq_true] at h
  refine ⟨of_decide_eq_true h.1, fun p hp => ?_⟩
  exact mem_xParsFinset.mp (of_decide_eq_true h.2 (Finset.mem_coe.mp hp))

/-! ### The arity side of `hA`, decided

`hA` asks the witness' recipe to be legal **where the test's surviving constraint stands**, and
`xRecipe_at_of_pars_suffix_empty` splits that into a recipe of the whole system plus one positional
fact: nothing is published after that constraint. The fact is the thesis' maximal-arity condition
`ar(X*) = ar(Y*) = k₀`, and proving it an invariant of a standard derivation is finding 111's
remaining work.

It is, however, **decidable** at the system in hand, and that is what this test does — the same
move `sysWFTest` makes for well-formedness. So the tool does not assume it: it checks it, on the
system it actually printed, and the forward half's positional quantification disappears in favour of
`XRecipe Λ A`, which is part of the one condition on the recipe that is left.
-/

/-- **No parameter is published after a constraint on one of the test's two names.** -/
def noPubAfterTest (X Y : var ()) : XSystem sig var Unit → Bool
  | [] => true
  | it :: rest =>
      (if XItem.dedVar it = some ⟨(), X⟩ ∨ XItem.dedVar it = some ⟨(), Y⟩ then
        rest.all fun jt => (XItem.par jt).isNone else true) && noPubAfterTest X Y rest

/-- **And what it decides**: at every position one of those constraints stands, the suffix publishes
nothing — which is what `xRecipe_at_of_pars_suffix_empty` reads. -/
theorem xPars_suffix_empty_of_noPubAfterTest {X Y : var ()} :
    ∀ {Λ : XSystem sig var Unit}, noPubAfterTest X Y Λ = true →
      ∀ (Γ₁ Γ₂ : XSystem sig var Unit) (it : XItem sig var Unit),
        (XItem.dedVar it = some ⟨(), X⟩ ∨ XItem.dedVar it = some ⟨(), Y⟩) →
        Λ = Γ₁ ++ it :: Γ₂ → xPars Γ₂ = ∅
  | [], _, Γ₁, Γ₂, it, _, hsplit => by
    exact absurd hsplit.symm (List.append_ne_nil_of_right_ne_nil Γ₁ (by simp))
  | jt :: rest, h, Γ₁, Γ₂, it, hit, hsplit => by
    rw [noPubAfterTest, Bool.and_eq_true] at h
    cases Γ₁ with
    | nil =>
      rw [List.nil_append, List.cons.injEq] at hsplit
      obtain ⟨rfl, rfl⟩ := hsplit
      simp only [eq_true hit, ite_true] at h
      exact xPars_eq_empty fun kt hkt =>
        Option.isNone_iff_eq_none.mp (List.all_eq_true.mp h.1 kt hkt)
    | cons kt Γ₁' =>
      rw [List.cons_append, List.cons.injEq] at hsplit
      exact xPars_suffix_empty_of_noPubAfterTest h.2 Γ₁' Γ₂ it hit hsplit.2

/-- **The same check at the names the tool's own question uses**, so that what the tool decides and
what the forward half assumes are the one expression. -/
def noPubAfterTestOf (Γ₀ Γ₂ : CSystem sig var Unit) (Λ : XSystem sig var Unit) : Bool :=
  let n := max (maxVar Γ₀) (maxVar Γ₂)
  noPubAfterTest (testW n Γ₀ () (testFo n).1) (testW n Γ₀ () (testFo n).2) Λ

/-- **A constraint on one of the test's two names is one the test ran at**, as the test reads it. -/
theorem dedVar_eq_of_mem {X Y Z z : var ()}
    (hZ : (⟨(), Z⟩ : Sigma var) ∈ ({⟨(), X⟩, ⟨(), Y⟩} : Set (Sigma var))) :
    XItem.dedVar (XItem.ded Z (fun _ : Unit => Term.var z) : XItem sig var Unit)
        = some ⟨(), X⟩ ∨
      XItem.dedVar (XItem.ded Z (fun _ : Unit => Term.var z) : XItem sig var Unit)
        = some ⟨(), Y⟩ := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sigma.mk.injEq, heq_eq_eq,
    true_and] at hZ
  rcases hZ with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **`prop:syst_resolus`(2)'s forward half, at the system the search stops on.** What it hands
back is the witness the criterion asks for: a solution of `Σ` under which the test's two
constraints take the two sides of the refuting equation, and which therefore does *not* solve `Σ'`
with the same test appended. The one hypothesis it still carries is the recipe the witness puts on
the `λ` side (findings 148, 151, 153), with its positional half decided rather than assumed
(finding 155); everything else about the question is discharged. -/
theorem exists_xSol_not_sol_of_refutes {V : Set (Sigma var)}
    (hconf : Confluent (RuleList.toRules E))
    (hRfree : ∀ p ∈ E, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs →
      ¬ FreeSem (RuleList.toRules E) f)
    (hwf : SysWF Γ₀) (hn₀ : maxVar Γ₀ ≤ n) (hn₂ : maxVar Γ₂ ≤ n)
    (hfind : stdFind fuel depth E (refutes fuel E Γ₂ (testW n Γ₀)) phases (encodedTest n Γ₀)
      = some Λ)
    (hk : kindsTest Λ = true)
    {Zs : List (Sigma var)} {M N : Term sig var ()}
    (hw : equivTest fuel E Λ hk Γ₂ (testW n Γ₀) = some (Zs, M, N))
    {A : Term sig var ()} {v : Val sig var Unit ()}
    (hAded : XDed (xFacts (canonSol Λ E hk).1 (canonSol Λ E hk).2 Λ) A v)
    (hAnorm : ∀ i : Unit, Normal (renClosureInj (RuleList.toRules E)) (v i))
    (hpub : noPubAfterTest (testW n Γ₀ () (testFo n).1) (testW n Γ₀ () (testFo n).2) Λ = true)
    (hA : XRecipe Λ A)
    (hAeq : XEqv (xSubstSo (retestRc (canonSol Λ E hk).1
        (testW n Γ₀ () (testFo n).1) (testW n Γ₀ () (testFo n).2) A) Λ)
      ((M.subst (canonSol Λ E hk).1).subst (closeOf Zs)) A) :
    ∃ θ : Subst sig var var,
      XSol (RuleList.toRules E) (renClosureInj (RuleList.toRules E)) false V θ Λ ∧
        ¬ Sol (RuleList.toRules E) (Γ₂ ++ sTest (testFo n).1 (testFo n).2)
          (csRead (testW n Γ₀) Γ₂ θ) := by
  obtain ⟨hmem, href⟩ := stdFind_mem phases _ _ hfind
  have hder := stdReach_sound phases _ _ hmem
  have hRfree' : ∀ p ∈ renClosureInj (RuleList.toRules E), ∀ f,
      Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem (RuleList.toRules E) f := by
    intro p hp f hf
    obtain ⟨q, hq, hfq⟩ := occurs_of_mem_renClosureInj hp hf
    exact hRfree q (RuleList.mem_toRules.mp hq) f hfq
  have hres : XResolved (RuleList.toRules E) (renClosureInj (RuleList.toRules E)) Λ := by
    rw [refutes] at href
    split at href
    case isFalse => exact absurd href (by simp)
    case isTrue hr => exact xResolved_renClosureInj (resolved_of_test hconf hr)
  obtain ⟨hrc, hsat⟩ := canonSol_spec_encodedTest hRfree' hwf hn₀ hder hres hk
  obtain ⟨hit, hne⟩ := equivTest_sound hconf hw
  refine exists_xSol_not_sol_of_eqn_cases
    (xStdC_of_stdStar_encodedTest hwf hn₀ hder hres) ?_ ?_
    (testW_not_mem_xPars hder _) (testW_not_mem_xPars hder _) hrc hsat
    (fun p _ => XEqv.refl _) rfl rfl (wfresh_Wof _).inj ?_ ?_ ?_ ?_ ?_ hit
    (fun _ _ hz => closeOf_of_not_mem hz) hAded hAnorm
    (fun Γ₁ Γ₃ Z z hZ _ hd => xRecipe_at_of_pars_suffix_empty
      (fun Δ₁ Δ₂ hs =>
        xPars_suffix_empty_of_noPubAfterTest hpub Δ₁ Δ₂ _ (dedVar_eq_of_mem hZ) hs)
      hA Γ₁ Γ₃ hd) hAeq ?_
  · simp only [ne_eq, Sigma.mk.injEq, heq_eq_eq, true_and]
    exact fun hc => testFo_ne n ((wfresh_Wof (withTestCS n Γ₀)).inj () _ _ hc)
  · simp only [ne_eq, Sigma.mk.injEq, heq_eq_eq, true_and]
    exact testFo_ne n
  · exact fun hc =>
      absurd (lt_maxVar (csPars_subset_xVars hc)) (by simpa using not_lt_testFo_fst hn₂)
  · exact fun hc =>
      absurd (lt_maxVar (csPars_subset_xVars hc)) (by simpa using not_lt_testFo_snd hn₂)
  · exact fun hc =>
      absurd (lt_maxVar (csDed_subset_xVars hc)) (by simpa using not_lt_testFo_fst hn₂)
  · exact fun hc =>
      absurd (lt_maxVar (csDed_subset_xVars hc)) (by simpa using not_lt_testFo_snd hn₂)
  · exact fun hc =>
      absurd (lt_maxVar (csBound_subset_xVars hc)) (by simpa using not_lt_testFo_fst hn₂)
  · exact fun hc => hne (hc ())

/-- **And at the tool's entry point.** `equivFind` takes its bound above *both* systems
(finding 150), which is what makes the test pair fresh for the second as well as the first, so the
theorem above applies to what the tool actually computes. The hypotheses that remain are the
chapter's own about `ℛ` and the one condition on the witness' recipe. -/
theorem exists_xSol_not_sol_of_equivFind {V : Set (Sigma var)} {Zs : List (Sigma var)}
    {M N : Term sig var ()} {n : ℕ} (hn : n = max (maxVar Γ₀) (maxVar Γ₂))
    (hconf : Confluent (RuleList.toRules E))
    (hRfree : ∀ p ∈ E, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs →
      ¬ FreeSem (RuleList.toRules E) f)
    (hwf : SysWF Γ₀) (h : equivFind fuel depth phases E Γ₀ Γ₂ = some (Λ, Zs, M, N))
    (hk : kindsTest Λ = true) {A : Term sig var ()} {v : Val sig var Unit ()}
    (hAded : XDed (xFacts (canonSol Λ E hk).1 (canonSol Λ E hk).2 Λ) A v)
    (hAnorm : ∀ i : Unit, Normal (renClosureInj (RuleList.toRules E)) (v i))
    (hpub : noPubAfterTestOf Γ₀ Γ₂ Λ = true)
    (hA : XRecipe Λ A)
    (hAeq : XEqv (xSubstSo (retestRc (canonSol Λ E hk).1
        (testW n Γ₀ () (testFo n).1) (testW n Γ₀ () (testFo n).2) A) Λ)
      ((M.subst (canonSol Λ E hk).1).subst (closeOf Zs)) A) :
    ∃ θ : Subst sig var var,
      XSol (RuleList.toRules E) (renClosureInj (RuleList.toRules E)) false V θ Λ ∧
        ¬ Sol (RuleList.toRules E) (Γ₂ ++ sTest (testFo n).1 (testFo n).2)
          (csRead (testW n Γ₀) Γ₂ θ) := by
  subst hn
  rw [equivFind] at h
  split at h
  case h_1 => exact absurd h (by simp)
  case h_2 Λ' hf =>
    split at h
    case isFalse => exact absurd h (by simp)
    case isTrue hk' =>
      obtain ⟨q, hq, hp⟩ := Option.map_eq_some_iff.mp h
      rw [Prod.mk.injEq] at hp
      obtain rfl := hp.1
      obtain rfl : q = (Zs, M, N) := hp.2
      exact exists_xSol_not_sol_of_refutes hconf hRfree hwf (le_max_left _ _)
        (le_max_right _ _) hf hk' hq hAded hAnorm hpub hA hAeq

/-- **And then the forward half carries no hypothesis about the witness at all.** Take the witness'
recipe to be the equation's own first side, closed: `hAeq` is then reflexivity, and the three
statements that remain about it — the frame derives it, the value it derives it to is in normal
form, and it is a legal recipe where the test's surviving constraint stands — are *decided*, by
`dedNormTest`, `recipeTest` and `noPubAfterTest`. So on a run where those three answer yes, a
positive answer of `equivFind` **is** a refutation of inclusion, and what is left over is only the
chapter's own hypotheses about `ℛ` (findings 151, 153, 155). -/
theorem exists_xSol_not_sol_of_equivFind_of_tests {V : Set (Sigma var)} {Zs : List (Sigma var)}
    {M N : Term sig var ()} {n : ℕ} (hn : n = max (maxVar Γ₀) (maxVar Γ₂))
    (hconf : Confluent (RuleList.toRules E))
    (hRfree : ∀ p ∈ E, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs →
      ¬ FreeSem (RuleList.toRules E) f)
    (hwf : SysWF Γ₀) (h : equivFind fuel depth phases E Γ₀ Γ₂ = some (Λ, Zs, M, N))
    (hk : kindsTest Λ = true)
    (hded : (dedNormTest E Λ (canonSol Λ E hk).1 (canonSol Λ E hk).2
      ((M.subst (canonSol Λ E hk).1).subst (closeOf Zs))).isSome = true)
    (hpub : noPubAfterTestOf Γ₀ Γ₂ Λ = true)
    (hrec : recipeTest Λ ((M.subst (canonSol Λ E hk).1).subst (closeOf Zs)) = true) :
    ∃ θ : Subst sig var var,
      XSol (RuleList.toRules E) (renClosureInj (RuleList.toRules E)) false V θ Λ ∧
        ¬ Sol (RuleList.toRules E) (Γ₂ ++ sTest (testFo n).1 (testFo n).2)
          (csRead (testW n Γ₀) Γ₂ θ) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hded
  obtain ⟨hAded, hAnorm⟩ := dedNormTest_sound hv
  exact exists_xSol_not_sol_of_equivFind hn hconf hRfree hwf h hk hAded hAnorm hpub
    (xRecipe_of_recipeTest hrec) (XEqv.refl _)

/-- **The three decisions, as one test** — what the tool runs and what the verdict reports. -/
def witnessTest (E : List (Rule sig var)) (Γ₀ Γ₂ : CSystem sig var Unit)
    (Λ : XSystem sig var Unit) (Zs : List (Sigma var)) (M : Term sig var ()) : Bool :=
  if h : kindsTest Λ = true then
    let A := (M.subst (canonSol Λ E h).1).subst (closeOf Zs)
    (dedNormTest E Λ (canonSol Λ E h).1 (canonSol Λ E h).2 A).isSome &&
      noPubAfterTestOf Γ₀ Γ₂ Λ && recipeTest Λ A
  else false

end Forward

end Tool
