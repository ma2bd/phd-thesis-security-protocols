import Procedure.Complete

/-!
# §4.4's stopping condition: `lem:comp_std`

`Procedure/Complete.lean` proves `prop:completude` for derivations **respecting the priorities**.
The thesis' definition of a *standard* derivation asks for one thing more, and `lem:comp_std` is the
step that supplies it. The definition has three points:

* **(1)** a rule fires only on a system saturated for the rules above it — the order being the
  two-level stratification of the four pre-resolution rules above `Discard` above the five main
  rules;
* **(2)** the **stopping condition**, which the thesis now states at the pairs its proofs consult:
  for each main rule step, the system it starts from against the first system after it saturated for
  the priority rules, and against that system's `Discard` successors. `XStopTested` is that form;
* **(3)** `Discard` removes the rule a `Context-1` step added, named by the position at which that
  step inserted it.

What this file proves is the **universal** form — `Σᵢ ≱ Σⱼ` for every `1 ≤ i < j ≤ n` — which
implies the localised one (`xStopTested_of_prioStar`). So the argument below delivers more than the
definition now asks, and nothing in it has to change for the weakening; what the weakening buys is
on the other side, where termination consults the condition.

Points (1) and (3) are conditions on a *step* — on the pair `(Σᵢ₋₁, Σᵢ)` and the rule — and
"respecte les priorités entre règles" is exactly (1) and (3). So they belong in the step relation,
and that is how they are read here: a derivation respecting the priorities is a chain over a step
relation that already carries them. (`XStdStar` reads the same thing as *phases*, which is the shape
§4.3.5 and §4.4 want; the list is the shape this argument wants, because its induction is on the
derivation's **length** and its hypothesis is about two systems that are not adjacent.)

Point (2) is the only one that is not about a step, and the universal form of it is the content of
this file. A derivation
is written as the list of systems it passes through — `List.IsChain Step L` with
`L.head? = some Σ₀` and `L.getLast? = some Σ`, so the number of steps is `L.length - 1` — and the
stopping condition is read on that list in the development's usual idiom for "two positions, in
this order": the shape `XPreResolved.disj` uses.

The argument asks only two things of the subsumption relation, and nothing at all of the rules, so
it is proved for an abstract `Step` and an abstract `Sub`:

* `Sub` transports backwards whatever the conclusion claims of the end of the derivation — which is
  `prop:syst_equiv_sub` (4) and (5) together: if `Σ ≥ Σ'` and `Σ'` is resolved then `Σ` is resolved,
  and every solution of `Σ'` is a solution of `Σ`;
* a step taken by a subsumed system is **replayed** by the system subsuming it, by the same rule —
  `prop:syst_equiv_sub` (6).

**Note on the text.** `prop:syst_equiv_sub` (6) **had its inequality the wrong way round**, and
the thesis has been corrected: it read "assume `Σ ≥ Σ'`; if `Σ' ⟹ Σ₁'` by a rule `R`, then there is
`Σ₁` with `Σ₁' ≥ Σ₁` and `Σ ⟹ Σ₁` by the same rule", where it must be `Σ₁ ≥ Σ₁'`. The system that
subsumes steps to a system that subsumes: `Σ'` is `Σ` renamed with extra normality conditions and
extra records, a rule reading `Φ', Ψ', 𝒞'` reads `Φ, Ψ, 𝒞` renamed, and what it leaves behind still
carries the extra bookkeeping on the primed side. The thesis' own proof of `lem:comp_std` already
used the corrected form — it concludes `Σ' ≥ Σ` from `Σ₁ ≥ Σ₂` and `Σ₂ ⟹* Σ`, which is the subsumer
stepping to a subsumer, iterated — so it was a typo rather than a gap; but read as printed the
induction cannot even be stated, since `Σ₁' ≥ Σ₁` hands the next step a hypothesis pointing the
other way. `XReplays` is (6) as corrected, and (4) and (5) are what the first hypothesis transports.

One gain over the thesis' statement comes free. Point (2) is asked only from `Σ₁` on, the initial
system excluded. The argument does not need the exclusion — replaying from `Σ₀` is replaying from
the start of the derivation, which is where it starts anyway — so what comes out here is the
stopping condition at **every** pair of positions, `Σ₀` included.
-/

namespace Procedure

open Preliminaires Specification

/-! ## The stopping condition on a derivation written out -/

section Loop

variable {Sys : Type} {Step Sub : Sys → Sys → Prop}

/-- **The stopping condition** (point (2) of the definition of a standard derivation), read on the
list of systems a derivation passes through: no system of the list subsumes a later one. -/
def NoLoop (Sub : Sys → Sys → Prop) (L : List Sys) : Prop :=
  ∀ (L₁ L₂ L₃ : List Sys) (a b : Sys), L = L₁ ++ a :: (L₂ ++ b :: L₃) → ¬ Sub a b

/-- **Why a derivation fails it**: two positions, in order, the first subsuming the second. -/
theorem exists_loop_of_not_noLoop {L : List Sys} (h : ¬ NoLoop Sub L) :
    ∃ (L₁ L₂ L₃ : List Sys) (a b : Sys), L = L₁ ++ a :: (L₂ ++ b :: L₃) ∧ Sub a b := by
  by_contra hc
  exact h fun L₁ L₂ L₃ a b hdec hsub => hc ⟨L₁, L₂, L₃, a, b, hdec, hsub⟩

/-- **The last system of a list is the last of any suffix it ends with.** -/
theorem getLast?_append_cons (L₁ : List Sys) (a : Sys) (l : List Sys) :
    (L₁ ++ a :: l).getLast? = (a :: l).getLast? := by
  rw [List.getLast?_append, List.getLast?_eq_some_getLast (List.cons_ne_nil a l)]
  rfl

/-- **A subsuming system replays a step taken by the system it subsumes**, by the same rule —
`prop:syst_equiv_sub` (6) (see the note in the file header on the direction of its inequality). -/
def XReplays (Step Sub : Sys → Sys → Prop) : Prop :=
  ∀ a b d : Sys, Sub a b → Step b d → ∃ c : Sys, Step a c ∧ Sub c d

/-- **And so it replays a whole derivation**, step for step: the run from `b` is run again from
`a`, at the same length, and what the original ends at is subsumed by what the replay ends at. This
is the thesis' "par une récurrence évidente". -/
theorem exists_replay (hlift : XReplays Step Sub) :
    ∀ (l : List Sys) (a b : Sys), Sub a b → List.IsChain Step (b :: l) →
      ∃ l' : List Sys, List.IsChain Step (a :: l') ∧ l'.length = l.length ∧
        Sub ((a :: l').getLast (List.cons_ne_nil a l'))
          ((b :: l).getLast (List.cons_ne_nil b l)) := by
  intro l
  induction l with
  | nil => exact fun a b hsub _ => ⟨[], List.isChain_singleton a, rfl, hsub⟩
  | cons d t ih =>
    intro a b hsub hchain
    rw [List.isChain_cons_cons] at hchain
    obtain ⟨c, hac, hcd⟩ := hlift a b d hsub hchain.1
    obtain ⟨t', hchain', hlen, hlast⟩ := ih c d hcd hchain.2
    refine ⟨c :: t', List.isChain_cons_cons.mpr ⟨hac, hchain'⟩, by simp [hlen], ?_⟩
    rwa [List.getLast_cons_cons, List.getLast_cons_cons]

end Loop

/-! ## `lem:comp_std` -/

section Std

variable {Sys : Type} {Step Sub : Sys → Sys → Prop} {Good : Sys → Prop}

/-- **`lem:comp_std`**: a derivation whose end carries `Good` can be replaced by one of no greater
length, from the same system, whose end carries `Good` and which satisfies the **stopping
condition**.

The derivation is the list of systems it passes through, so the number of steps is `L.length - 1`,
and `Step` is whatever each step is asked to respect — points (1) and (3) of the definition of a
standard derivation being conditions on a step, they belong there. `Good` is what the thesis carries
along: that the end is resolved and that `θ` satisfies it. What is asked of the subsumption relation
is that it transport `Good` backwards (`prop:syst_equiv_sub` (4) and (5)) and that it replay a step
(`prop:syst_equiv_sub` (6)).

The induction is the thesis' own, on the length: a derivation failing the stopping condition reads
`Σ₀ ⟹* Σ₁ ⟹⁺ Σ₂ ⟹* Σ` with `Σ₁ ≥ Σ₂`, the tail from `Σ₂` is replayed from `Σ₁`, and what comes
out is strictly shorter because the run from `Σ₁` to `Σ₂` that it skips has at least one step. -/
theorem exists_noLoop_of_chain (hsub : ∀ a b : Sys, Sub a b → Good b → Good a)
    (hlift : XReplays Step Sub) :
    ∀ (L : List Sys) (Γ Δ : Sys), List.IsChain Step L → L.head? = some Γ →
      L.getLast? = some Δ → Good Δ →
      ∃ (L' : List Sys) (Δ' : Sys), List.IsChain Step L' ∧ L'.head? = some Γ ∧
        L'.getLast? = some Δ' ∧ L'.length ≤ L.length ∧ NoLoop Sub L' ∧ Good Δ' := by
  intro L
  refine (InvImage.wf (List.length (α := Sys)) wellFounded_lt).induction
    (C := fun L => ∀ Γ Δ : Sys, List.IsChain Step L → L.head? = some Γ →
      L.getLast? = some Δ → Good Δ →
      ∃ (L' : List Sys) (Δ' : Sys), List.IsChain Step L' ∧ L'.head? = some Γ ∧
        L'.getLast? = some Δ' ∧ L'.length ≤ L.length ∧ NoLoop Sub L' ∧ Good Δ') L ?_
  clear L
  intro L ih Γ Δ hchain hhead hlast hgood
  by_cases hnl : NoLoop Sub L
  · exact ⟨L, Δ, hchain, hhead, hlast, le_refl _, hnl, hgood⟩
  -- the derivation loops: `L = L₁ ++ a :: (L₂ ++ b :: L₃)` with `a` subsuming `b`
  obtain ⟨L₁, L₂, L₃, a, b, rfl, hab⟩ := exists_loop_of_not_noLoop hnl
  obtain ⟨hc₁, hc₂, hjoin⟩ := List.isChain_append.mp hchain
  have hc₃ : List.IsChain Step (b :: L₃) :=
    (List.isChain_append.mp (List.isChain_cons.mp hc₂).2).2.1
  obtain ⟨L₃', hchain', hlen, hsubLast⟩ := exists_replay hlift L₃ a b hab hc₃
  -- the shortened derivation: the prefix up to `a`, and then the replayed tail
  have hMchain : List.IsChain Step (L₁ ++ a :: L₃') := by
    refine hc₁.append hchain' ?_
    intro x hx y hy
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    exact hjoin x hx a (by simp)
  have hMhead : (L₁ ++ a :: L₃').head? = some Γ := by
    rw [List.head?_append, List.head?_cons]
    rw [List.head?_append, List.head?_cons] at hhead
    exact hhead
  have hMlast : (L₁ ++ a :: L₃').getLast? =
      some ((a :: L₃').getLast (List.cons_ne_nil a L₃')) := by
    rw [getLast?_append_cons, List.getLast?_eq_some_getLast]
  -- the end of the replay subsumes the end of the original, so it carries `Good` too
  have hΔ : (b :: L₃).getLast (List.cons_ne_nil b L₃) = Δ := by
    have hdecl : (L₁ ++ a :: (L₂ ++ b :: L₃)).getLast? = (b :: L₃).getLast? := by
      rw [getLast?_append_cons, ← List.cons_append, getLast?_append_cons]
    rw [hdecl, List.getLast?_eq_some_getLast (List.cons_ne_nil b L₃)] at hlast
    exact Option.some_inj.mp hlast
  have hgood' : Good ((a :: L₃').getLast (List.cons_ne_nil a L₃')) :=
    hsub _ _ (hΔ ▸ hsubLast) hgood
  have hlt : (L₁ ++ a :: L₃').length < (L₁ ++ a :: (L₂ ++ b :: L₃)).length := by
    simp only [List.length_append, List.length_cons, hlen]
    omega
  obtain ⟨L'', Δ'', hchain'', hhead'', hlast'', hle'', hnl'', hgood''⟩ :=
    ih (L₁ ++ a :: L₃') hlt Γ _ hMchain hMhead hMlast hgood'
  exact ⟨L'', Δ'', hchain'', hhead'', hlast'', le_trans hle'' hlt.le, hnl'', hgood''⟩

end Std

/-! ## The derivations of the development, written out -/

section Deriv

variable {S : Signature} {α : S.Srt → Type} {ι : Type} [Kinds S] [DecidableEq (Sigma α)]
  {R : Rules S α}

/-- **A derivation written out**: the list of systems it passes through. `XTransStar` is a
reflexive-transitive closure and so forgets them, which is what this argument cannot afford. -/
theorem exists_chain_of_transStar {Γ Δ : XSystem S α ι} (h : XTransStar R Γ Δ) :
    ∃ L : List (XSystem S α ι), List.IsChain (XTrans R) L ∧ L.head? = some Γ ∧
      L.getLast? = some Δ := by
  induction h with
  | refl => exact ⟨[Γ], List.isChain_singleton Γ, rfl, rfl⟩
  | @tail Δ₁ Δ₂ _ hstep ih =>
    obtain ⟨L, hchain, hhead, hlast⟩ := ih
    refine ⟨L ++ [Δ₂], hchain.append (List.isChain_singleton Δ₂) ?_, ?_, ?_⟩
    · intro x hx y hy
      rw [hlast, Option.mem_def, Option.some.injEq] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hx
      subst hy
      exact hstep
    · rw [List.head?_append, hhead]
      rfl
    · rw [List.getLast?_append]
      rfl

/-- **And a list of systems is a derivation.** -/
theorem transStar_of_chain : ∀ (L : List (XSystem S α ι)) (Γ Δ : XSystem S α ι),
    List.IsChain (XTrans R) L → L.head? = some Γ → L.getLast? = some Δ → XTransStar R Γ Δ := by
  intro L
  induction L with
  | nil => exact fun Γ Δ _ hhead _ => absurd hhead (by simp)
  | cons a t ih =>
    intro Γ Δ hchain hhead hlast
    rw [List.head?_cons, Option.some_inj] at hhead
    subst hhead
    rcases t with _ | ⟨b, t⟩
    · simp only [List.getLast?_singleton, Option.some_inj] at hlast
      subst hlast
      exact .refl
    · rw [List.isChain_cons_cons] at hchain
      exact (ih b Δ hchain.2 rfl (by simpa using hlast)).head hchain.1

/-- **The remark §4.1.3 makes of the stopping condition**: "every derivation `Σ₀ ⟹* Σ₁` satisfying
`θ ⊨ Σ₀` and `θ ⊨ Σ₁` can be transformed into a derivation satisfying the same hypotheses and in
which, if `Σ` appears before `Σ'`, then `Σ ≱ Σ'`" (`procedure.tex:1902–1908`). The thesis makes
it before standardness is defined, of *any* derivation, and that is the form here: whatever the end
of the derivation carries and the subsumption order transports — being resolved, and satisfying
`θ` — is carried by the end of a derivation of no greater length that loops nowhere. -/
theorem exists_noLoop_of_transStar {Sub : XSystem S α ι → XSystem S α ι → Prop}
    {Good : XSystem S α ι → Prop} (hsub : ∀ a b, Sub a b → Good b → Good a)
    (hlift : XReplays (XTrans R) Sub) {Γ Δ : XSystem S α ι} (hder : XTransStar R Γ Δ)
    (hgood : Good Δ) :
    ∃ (L : List (XSystem S α ι)) (Δ' : XSystem S α ι), List.IsChain (XTrans R) L ∧
      L.head? = some Γ ∧ L.getLast? = some Δ' ∧ NoLoop Sub L ∧ Good Δ' ∧ XTransStar R Γ Δ' := by
  obtain ⟨L, hchain, hhead, hlast⟩ := exists_chain_of_transStar hder
  obtain ⟨L', Δ', hchain', hhead', hlast', -, hnl, hgood'⟩ :=
    exists_noLoop_of_chain hsub hlift L Γ Δ hchain hhead hlast hgood
  exact ⟨L', Δ', hchain', hhead', hlast', hnl, hgood',
    transStar_of_chain L' Γ Δ' hchain' hhead' hlast'⟩

end Deriv

end Procedure
