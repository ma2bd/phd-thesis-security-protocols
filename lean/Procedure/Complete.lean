import Procedure.Progress
import Procedure.Initial

/-!
# `prop:completude`, from an initial system

`Procedure/Progress.lean` proves `lem:comp_prio` and the induction above it
(`exists_resolved_of_cases`): from a system saturated for the four priority rules, a standard
derivation to a *resolved* one that the same solution satisfies. This file is the entry point the
thesis' `prop:completude` opens with — an **initial** system, that is one of chapter 3's intruder
constraint systems read as an extended one (`ofCSystem`) — and the statement that follows.

The thesis gets there by running `Discard` first: "given an initial (and therefore pre-resolved)
system `Σ₀`, the only priority rule that can apply is `Discard`"
(`procedure.tex:6172`). Since the split of the `pub` item this encoding's frame holds exactly the
rules the thesis' `Φ` does — a published value is a `know` item standing *beside* the parameter it
declares, not inside it — so `Discard` can reach them, and that opening run is taken here too: it is
`XStdStar`'s own base case (`XStdStar.start`), §4.4's priority order putting the priority rules
above the main ones, and `exists_discarded_of_preResolved` runs it.

That leaves **nothing** beside the solution, and the three conventions of §4.1 this encoding had
to state because it has one kind of variable where the thesis has three are each discharged:

* **property (a) at every rule of the frame** — delivered by the opening `Discard` run, and at every
  later system by the one that closes each phase: with the `pub` item split a rule of the frame *is*
  a `know` item, so property (a) is `XPrioResolved.rules`, which every phase re-establishes;
* **the renaming convention** (`XRulesFresh`) — a rewrite rule may be taken with its variables fresh
  for the system. Discharged in `exists_resolved_of_initial_renClosure`: §4.1.2's rules read a
  "règle fraîche issue de `R`", so the set they read is `renClosure R`, over which the convention is
  a theorem;
* **the separation of the kinds of variable** — no value mentions a variable the system introduces.
  This one is *false* of `ofCSystem Γ₀` as it stands, and for a reason the encoding is explicit
  about (`Procedure/Marking.lean`'s `VKind.both`): chapter 3's constraint `X ▷? x` is written with
  one name, `XItem.ded x (fun _ => .var x)`, so `x` is both a variable of its own constraint's value
  and the variable that constraint introduces. Discharged in `exists_resolved_of_initial` by reading
  the initial system with the thesis' **two** names (`ofCSystemW`), which is what §4.1 gives.

`prop:completude` is `prop:completude`.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section Rename

/-! ## The embedding with the thesis' two names

Chapter 3 writes a constraint with one name: `Item.ded x` asks the attacker to produce the value of
the first-order variable `x`, and `ofItem` reads it as `XItem.ded x (fun _ => .var x)`, keeping `x`
on both sides. The thesis writes it with **two**, `Xᵏ ▷? xᵏ` — a second-order variable and the
first-order variable it deduces (`Procedure/Marking.lean`'s header says so) — and that is what
`XPhaseOkBut.sep` needs: no value may mention a variable the system introduces.

So the embedding below takes the second-order names as data, a family `W` fresh for the system and
injective on its constraints. It is the thesis' initial system to the letter, and with it `sep` is a
theorem rather than a hypothesis. -/

variable {W : ∀ τ : S.Srt, α τ → α τ}

/-- Chapter 3's item read with the thesis' two names. -/
def ofItemW (W : ∀ τ : S.Srt, α τ → α τ) : Item S α ι → List (XItem S α ι)
  | .ded (τ := τ) x => [.ded (W τ x) (fun _ => .var x)]
  | it => ofItem it

/-- And the system. -/
def ofCSystemW (W : ∀ τ : S.Srt, α τ → α τ) (Γ : CSystem S α ι) : XSystem S α ι :=
  Γ.flatMap (ofItemW W)

@[simp] theorem ofCSystemW_nil : ofCSystemW W ([] : CSystem S α ι) = [] := rfl

@[simp] theorem ofCSystemW_cons (it : Item S α ι) (Γ : CSystem S α ι) :
    ofCSystemW W (it :: Γ) = ofItemW W it ++ ofCSystemW W Γ := rfl

@[simp] theorem ofCSystemW_append (Γ Δ : CSystem S α ι) :
    ofCSystemW W (Γ ++ Δ) = ofCSystemW W Γ ++ ofCSystemW W Δ := List.flatMap_append ..

@[simp] theorem ofCSystemW_singleton (it : Item S α ι) :
    ofCSystemW W [it] = ofItemW W it := by simp [ofCSystemW]

@[simp] theorem ofItemW_of_ne_ded {it : Item S α ι} (h : ∀ (τ : S.Srt) (x : α τ),
    it ≠ Item.ded x) : ofItemW W it = ofItem it := by
  cases it with
  | ded x => exact absurd rfl (h _ x)
  | _ => rfl

/-! ### What the renaming leaves alone

`ofItemW` differs from `ofItem` only at a constraint, and there only in the *name* of the
second-order variable — so the two lists have the same length and agree, item by item, on
everything but that name. -/

/-- The two readings agree pointwise on every selector but the constraint's own variable. -/
theorem forall₂_ofItemW_agree [DecidableEq (Sigma α)] (it : Item S α ι) :
    List.Forall₂ (fun jt kt : XItem S α ι =>
        XItem.par jt = XItem.par kt ∧ XItem.solvedFo jt = none ∧ XItem.solvedSo jt = none ∧
          XItem.covered jt = XItem.covered kt ∧ XItem.ruleVars jt = XItem.ruleVars kt ∧
          XItem.valVars jt = XItem.valVars kt)
      (ofItemW (ι := ι) W it) (ofItem (ι := ι) it) := by
  cases it with
  | ded x =>
    refine List.Forall₂.cons ⟨rfl, rfl, rfl, ?_, rfl, ?_⟩ List.Forall₂.nil
    · simp [XItem.covered, Val.vars]
    · simp [XItem.valVars, Val.vars]
  | pub w t =>
    exact List.Forall₂.cons ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      (List.Forall₂.cons ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ List.Forall₂.nil)
  | eq u v => exact List.Forall₂.cons ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ List.Forall₂.nil
  | neq u v => exact List.Forall₂.cons ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ List.Forall₂.nil

/-- A `pub` item's images are the same on both sides. -/
@[simp] theorem par_ofItemW (it : Item S α ι) :
    (ofItemW (ι := ι) W it).map XItem.par = (ofItem (ι := ι) it).map XItem.par := by
  cases it <;> rfl

/-- The `⋃`-style selectors split over an append. -/
theorem xValVars_append [DecidableEq (Sigma α)] (A B : XSystem S α ι) :
    xValVars (A ++ B) = xValVars A ∪ xValVars B := by
  ext p
  simp only [xValVars, Set.mem_iUnion, Set.mem_union, exists_prop, List.mem_append]
  constructor
  · rintro ⟨it, hit | hit, hp⟩
    exacts [Or.inl ⟨it, hit, hp⟩, Or.inr ⟨it, hit, hp⟩]
  · rintro (⟨it, hit, hp⟩ | ⟨it, hit, hp⟩)
    exacts [⟨it, Or.inl hit, hp⟩, ⟨it, Or.inr hit, hp⟩]

theorem xSolVals_append (A B : XSystem S α ι) :
    xSolVals (A ++ B) = xSolVals A ∪ xSolVals B := by
  ext p
  constructor
  · rintro ⟨x, hx⟩
    rcases List.mem_append.mp hx with h | h
    exacts [Or.inl ⟨x, h⟩, Or.inr ⟨x, h⟩]
  · rintro (⟨x, hx⟩ | ⟨x, hx⟩)
    exacts [⟨x, List.mem_append_left _ hx⟩, ⟨x, List.mem_append_right _ hx⟩]

/-- Nor the parameters, the values, or the coverings — only the constraint's own name. -/
@[simp] theorem xPars_ofItemW (it : Item S α ι) :
    xPars (ofItemW (ι := ι) W it) = xPars (ofItem (ι := ι) it) := by
  cases it <;> (ext p; simp [ofItemW, ofItem, xPars, XItem.par])

@[simp] theorem xValVars_ofItemW [DecidableEq (Sigma α)] (it : Item S α ι) :
    xValVars (ofItemW (ι := ι) W it) = xValVars (ofItem (ι := ι) it) := by
  cases it <;> (ext p; simp [ofItemW, ofItem, xValVars, XItem.valVars])

@[simp] theorem xCovered_ofItemW [DecidableEq (Sigma α)] (it : Item S α ι) :
    xCovered (ofItemW (ι := ι) W it) = xCovered (ofItem (ι := ι) it) := by
  cases it <;> (ext p; simp [ofItemW, ofItem, xCovered, XItem.covered])

@[simp] theorem xSolVals_ofItemW (it : Item S α ι) :
    xSolVals (ofItemW (ι := ι) W it) = ∅ := by
  cases it <;> (ext p; simp [ofItemW, ofItem, xSolVals])

/-- The renaming changes no parameter, so no level moves. -/
theorem forall₂_ofItemW (Γ : CSystem S α ι) :
    List.Forall₂ (fun it jt => XItem.par it = XItem.par jt) (ofCSystemW W Γ) (ofCSystem Γ) := by
  induction Γ with
  | nil => exact List.Forall₂.nil
  | cons it rest ih =>
    rw [ofCSystemW_cons, ofCSystem_cons]
    refine List.rel_append ?_ ih
    cases it with
    | ded x => exact List.Forall₂.cons rfl List.Forall₂.nil
    | pub w t => exact List.Forall₂.cons rfl (List.Forall₂.cons rfl List.Forall₂.nil)
    | eq u v => exact List.Forall₂.cons rfl List.Forall₂.nil
    | neq u v => exact List.Forall₂.cons rfl List.Forall₂.nil

theorem parLevel_ofCSystemW [DecidableEq (Sigma α)] (Γ : CSystem S α ι) (p : Sigma α) :
    parLevel (ofCSystemW W Γ) p = parLevel (ofCSystem Γ) p :=
  parLevel_forall₂ (forall₂_ofItemW Γ) p

theorem xPars_ofCSystemW' (Γ : CSystem S α ι) :
    xPars (ofCSystemW W Γ) = xPars (ofCSystem Γ) := by
  induction Γ with
  | nil => rfl
  | cons it Δ ih => rw [ofCSystemW_cons, ofCSystem_cons, xPars_append, xPars_append, ih,
      xPars_ofItemW]

@[simp] theorem xPars_ofCSystemW (Γ : CSystem S α ι) : xPars (ofCSystemW W Γ) = csPars Γ := by
  rw [xPars_ofCSystemW', xPars_ofCSystem]

/-! ### What it moves -/

/-- A constraint of the renamed system asks for the variable the chapter-3 one did, under its new
second-order name. -/
theorem ded_ofCSystemW {Γ : CSystem S α ι} {τ : S.Srt} {X : α τ} {t : Val S α ι τ}
    (h : XItem.ded X t ∈ ofCSystemW W Γ) :
    ∃ x : α τ, X = W τ x ∧ t = (fun _ => Term.var x) ∧ Item.ded x ∈ Γ := by
  obtain ⟨jt, hjt, hmem⟩ := List.mem_flatMap.mp h
  cases jt with
  | ded y =>
    have heq : XItem.ded X t = XItem.ded (W _ y) (fun _ => (Term.var y : Term S α _)) := by
      simpa [ofItemW] using hmem
    rw [XItem.ded.injEq] at heq
    obtain ⟨rfl, hX, ht⟩ := heq
    exact ⟨y, eq_of_heq hX, eq_of_heq ht, hjt⟩
  | pub w u =>
    simp only [ofItemW, ofItem, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with heq | heq <;> exact absurd heq (by simp)
  | eq u v => exact absurd hmem (by simp [ofItemW, ofItem])
  | neq u v => exact absurd hmem (by simp [ofItemW, ofItem])

@[simp] theorem xValVars_ofCSystemW [DecidableEq (Sigma α)] (Γ : CSystem S α ι) :
    xValVars (ofCSystemW W Γ) = xValVars (ofCSystem Γ) := by
  induction Γ with
  | nil => rfl
  | cons it Δ ih => rw [ofCSystemW_cons, ofCSystem_cons, xValVars_append, xValVars_append, ih,
      xValVars_ofItemW]

@[simp] theorem xCovered_ofCSystemW [DecidableEq (Sigma α)] [Nonempty ι] (Γ : CSystem S α ι) :
    xCovered (ofCSystemW W Γ) = csDed Γ := by
  have heq : xCovered (ofCSystemW W Γ) = xCovered (ofCSystem Γ) := by
    induction Γ with
    | nil => rfl
    | cons it Δ ih => rw [ofCSystemW_cons, ofCSystem_cons, xCovered_append, xCovered_append,
        ih, xCovered_ofItemW]
  rw [heq, xCovered_ofCSystem]

/-! ### The freshness the two names ask for -/

/-- **What the second-order names must satisfy**: each is fresh for the system chapter 3 gives, and
distinct constraints get distinct names. This is §4.1's convention on the initial system, read at
the embedding. -/
structure WFresh [DecidableEq (Sigma α)] (W : ∀ τ : S.Srt, α τ → α τ)
    (Γ : CSystem S α ι) : Prop where
  /-- Fresh for everything the chapter-3 system mentions. -/
  fresh : ∀ (τ : S.Srt) (x : α τ), (⟨τ, W τ x⟩ : Sigma α) ∉ xVars (ofCSystem Γ)
  /-- And injective, so distinct constraints keep distinct names. -/
  inj : ∀ (τ : S.Srt) (x y : α τ), W τ x = W τ y → x = y

@[simp] theorem xDed_ofItemW (it : Item S α ι) :
    xDed (ofItemW (ι := ι) W it) =
      {p : Sigma α | ∃ q, it.dedVar = some q ∧ p = ⟨q.1, W q.1 q.2⟩} := by
  cases it <;> (ext p; simp [ofItemW, ofItem, xDed, XItem.dedVar, Item.dedVar, eq_comm])

@[simp] theorem xDed_ofCSystemW (Γ : CSystem S α ι) :
    xDed (ofCSystemW W Γ) = {p : Sigma α | ∃ q ∈ csDed Γ, p = ⟨q.1, W q.1 q.2⟩} := by
  induction Γ with
  | nil => ext p; simp [xDed, csDed]
  | cons it Δ ih =>
    rw [ofCSystemW_cons, xDed_append, ih, xDed_ofItemW]
    ext p
    simp only [Set.mem_union, Set.mem_ofPred_eq, csDed, List.map_cons, List.mem_cons]
    constructor
    · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      exacts [⟨q, Or.inl hq.symm, rfl⟩, ⟨q, Or.inr hq, rfl⟩]
    · rintro ⟨q, hq | hq, rfl⟩
      exacts [Or.inl ⟨q, hq.symm, rfl⟩, Or.inr ⟨q, hq, rfl⟩]

@[simp] theorem xIntro_ofItemW (it : Item S α ι) :
    xIntro (ofItemW (ι := ι) W it) =
      {p : Sigma α | it.par = some p} ∪
        {p : Sigma α | ∃ q, it.dedVar = some q ∧ p = ⟨q.1, W q.1 q.2⟩} := by
  cases it <;>
    (ext p; simp [ofItemW, ofItem, xIntro, XItem.intro, XItem.bound, Item.par, Item.dedVar,
      eq_comm])

theorem xIntro_ofCSystemW (Γ : CSystem S α ι) :
    xIntro (ofCSystemW W Γ) = csPars Γ ∪ {p : Sigma α | ∃ q ∈ csDed Γ, p = ⟨q.1, W q.1 q.2⟩} := by
  induction Γ with
  | nil => ext p; simp [xIntro, csPars, csDed]
  | cons it Δ ih =>
    rw [ofCSystemW_cons, xIntro_append, ih, xIntro_ofItemW]
    ext p
    simp only [Set.mem_union, Set.mem_ofPred_eq, csPars, csDed, List.map_cons, List.mem_cons]
    constructor
    · rintro ((hp | ⟨q, hq, rfl⟩) | (hp | ⟨q, hq, rfl⟩))
      exacts [Or.inl (Or.inl hp.symm), Or.inr ⟨q, Or.inl hq.symm, rfl⟩,
        Or.inl (Or.inr hp), Or.inr ⟨q, Or.inr hq, rfl⟩]
    · rintro ((hp | hp) | ⟨q, hq | hq, rfl⟩)
      exacts [Or.inl (Or.inl hp.symm), Or.inr (Or.inl hp),
        Or.inl (Or.inr ⟨q, hq.symm, rfl⟩), Or.inr (Or.inr ⟨q, hq, rfl⟩)]

/-- **An item of the encoding that carries a recipe is one the names do not touch**: the two
encodings differ only at a constraint's item, and a constraint carries no recipe. -/
theorem mem_ofCSystem_of_mem_ofCSystemW {Γ : CSystem S α ι} {it : XItem S α ι}
    (hit : it ∈ ofCSystemW W Γ)
    (hnd : ∀ (υ : S.Srt) (Z : α υ) (t : Val S α ι υ), it ≠ XItem.ded Z t) :
    it ∈ ofCSystem Γ := by
  induction Γ with
  | nil => exact absurd hit (by simp)
  | cons jt Δ ih =>
    rw [ofCSystemW_cons] at hit
    rw [ofCSystem_cons]
    rcases List.mem_append.mp hit with hc | hc
    · refine List.mem_append_left _ ?_
      cases jt with
      | ded x => exact absurd (List.mem_singleton.mp hc) (hnd _ _ _)
      | _ => exact hc
    · exact List.mem_append_right _ (ih hc)

/-- **So the encoding mentions the system's own variables and the names it gives the constraints,
and nothing else.** This is what the freshness §4.1 asks of a name is read against, and what a
caller choosing the test pair of `def:step_inhand` has to beat. -/
theorem xVars_ofCSystemW_subset [DecidableEq (Sigma α)] (Γ : CSystem S α ι) :
    xVars (ofCSystemW W Γ) ⊆
      xVars (ofCSystem Γ) ∪ {p : Sigma α | ∃ q ∈ csDed Γ, p = ⟨q.1, W q.1 q.2⟩} := by
  rintro p ((hp | hp) | hp)
  · rw [xValVars_ofCSystemW] at hp
    exact Or.inl (Or.inl (Or.inl hp))
  · obtain ⟨it, hit, hp'⟩ := Set.mem_iUnion₂.mp hp
    refine Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨it, ?_, hp'⟩)))
    refine mem_ofCSystem_of_mem_ofCSystemW hit fun υ Z t hc => ?_
    rw [hc] at hp'
    exact absurd hp' (by simp [XItem.recipeVars])
  · rw [xIntro_ofCSystemW] at hp
    rcases hp with hp | hp
    · refine Or.inl (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _
        (xPars_subset_xBound _ ?_)))
      rw [xPars_ofCSystem]
      exact hp
    · exact Or.inr hp

@[simp] theorem xSolVals_ofCSystemW (Γ : CSystem S α ι) : xSolVals (ofCSystemW W Γ) = ∅ := by
  ext q
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨x, hx⟩
  obtain ⟨it, -, hmem⟩ := List.mem_flatMap.mp hx
  cases it <;> exact absurd hmem (by simp [ofItemW, ofItem])

/-- **It resolves nothing.** -/
theorem xValsOk_ofCSystemW [DecidableEq (Sigma α)] (Γ : CSystem S α ι) :
    XValsOk (ofCSystemW W Γ) := by
  intro it hit p hp hc
  obtain ⟨jt, hjt, hs⟩ := List.mem_map.mp hc
  obtain ⟨kt, -, hmem⟩ := List.mem_flatMap.mp hjt
  cases kt with
  | pub w t =>
    simp only [ofItemW, ofItem, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> simp [XItem.solvedFo] at hs
  | _ =>
    simp only [ofItemW, ofItem, List.mem_singleton] at hmem
    subst hmem
    simp [XItem.solvedFo] at hs

/-- **And carries no equation.** -/
theorem noEqn_ofCSystemW (Γ : CSystem S α ι) (Zs : List (Sigma α)) (τ : S.Srt)
    (M N : Term S α τ) : XItem.eqn Zs M N ∉ ofCSystemW W Γ := by
  intro h
  obtain ⟨it, -, hmem⟩ := List.mem_flatMap.mp h
  cases it <;> exact absurd hmem (by simp [ofItemW, ofItem])

/-- **A rule of the encoding with the fresh names comes from a `pub` item**, as at the plain
encoding: the two differ only at the constraints. -/
theorem mem_ofCSystemW_know {Γ : CSystem S α ι} {τ : S.Srt} {w : α τ} {t : Val S α ι τ}
    (h : XItem.know (Term.var w) t ∈ ofCSystemW W Γ) : Item.pub w t ∈ Γ := by
  obtain ⟨it, hit, heq⟩ := List.mem_flatMap.mp h
  cases it with
  | pub w' t' =>
    have heq' : XItem.know (Term.var w) t = XItem.know (Term.var w') t' := by
      simpa [ofItemW, ofItem] using heq
    injection heq' with h1 h2 h3
    subst h1
    obtain rfl : w = w' := by simpa using eq_of_heq h2
    obtain rfl : t = t' := eq_of_heq h3
    exact hit
  | _ => exact absurd heq (by simp [ofItemW, ofItem])

/-- **And its rules are a frame**: each one's recipe is the parameter beside it. -/
theorem xIsFrame_ofCSystemW (Γ : CSystem S α ι) : XIsFrame (ofCSystemW W Γ) := by
  intro τ M t h
  obtain ⟨it, -, hmem⟩ := List.mem_flatMap.mp h
  cases it with
  | pub w' t' =>
    simp only [ofItemW, ofItem, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with heq | heq
    · exact absurd heq (by simp)
    · injection heq with h1 h2 h3
      subst h1
      exact ⟨w', eq_of_heq h2⟩
  | _ => exact absurd hmem (by simp [ofItemW, ofItem])

/-- **And its equations are totally stratified**, there being none. -/
theorem xTotStratEqns_ofCSystemW [DecidableEq (Sigma α)] (Γ : CSystem S α ι) :
    XTotStratEqns (ofCSystemW W Γ) := by
  intro it hit
  obtain ⟨jt, -, hmem⟩ := List.mem_flatMap.mp hit
  cases jt with
  | pub w t =>
    simp only [ofItemW, ofItem, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> trivial
  | _ =>
    simp only [ofItemW, ofItem, List.mem_singleton] at hmem
    subst hmem
    trivial

/-- **A value's variable is a constraint's**, which is chapter 3's well-formedness. -/
theorem xValVars_subset_csDed [DecidableEq (Sigma α)] {Γ : CSystem S α ι} (hwf : SysWF Γ) :
    xValVars (ofCSystem Γ) ⊆ csDed Γ := by
  intro p hp
  obtain ⟨it, hit, hp'⟩ := Set.mem_iUnion₂.mp hp
  obtain ⟨jt, hjt, hmem⟩ := List.mem_flatMap.mp hit
  cases jt with
  | ded x =>
    obtain rfl : it = XItem.ded x (fun _ => (Term.var x : Term S α _)) := by
      simpa [ofItem] using hmem
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp'
    simp only [Finset.mem_coe, Term.varFinset_var, Finset.mem_singleton] at hi
    rw [hi]
    exact List.mem_map.mpr ⟨Item.ded x, hjt, rfl⟩
  | pub w t =>
    simp only [ofItem, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact absurd hp' (by simp [XItem.valVars])
    · exact hwf.varSet_subset _ hjt (by simpa [XItem.valVars, Item.varSet] using hp')
  | eq u v =>
    obtain rfl : it = XItem.eq u v := by simpa [ofItem] using hmem
    exact hwf.varSet_subset _ hjt (by simpa [XItem.valVars, Item.varSet] using hp')
  | neq u v =>
    obtain rfl : it = XItem.neq u v := by simpa [ofItem] using hmem
    exact hwf.varSet_subset _ hjt (by simpa [XItem.valVars, Item.varSet] using hp')

/-- **It leaves nothing not pre-resolved**, each constraint asking for the variable it covers. -/
theorem xNpsOk_ofCSystemW (Γ : CSystem S α ι) : XNpsOk (ofCSystemW W Γ) := by
  refine ⟨?_, ?_⟩
  · intro p hp i
    rcases hp with ⟨X, hmem, hvar⟩ | ⟨X, Y, hX, hY, hne⟩
    · obtain ⟨x, -, ht, -⟩ := ded_ofCSystemW hmem
      exact absurd ht (hvar x)
    · obtain ⟨x, rfl, hx, -⟩ := ded_ofCSystemW hX
      obtain ⟨y, rfl, hy, -⟩ := ded_ofCSystemW hY
      have h3 : (Term.var x : Term S α p.1) = Term.var y := congrFun (hx.symm.trans hy) i
      rw [Term.var.injEq] at h3
      exact absurd (congrArg (W p.1) h3) hne
  · rw [xSolVals_ofCSystemW]
    exact ValsIn.of_subset (Set.empty_subset _)

variable [DecidableEq (Sigma α)]

/-- A constraint of the renamed system covers the variable it asks for, under its new name. -/
theorem xCovers_ofCSystemW [Nonempty ι] {Γ : CSystem S α ι} {x : Sigma α} (hx : x ∈ csDed Γ) :
    XCovers (ofCSystemW W Γ) (⟨x.1, W x.1 x.2⟩ : Sigma α) x := by
  obtain ⟨it, hit, hd⟩ := List.mem_map.mp hx
  cases it with
  | ded y =>
    obtain rfl : (⟨_, y⟩ : Sigma α) = x := by simpa [Item.dedVar] using hd
    refine ⟨XItem.ded (W _ y) (fun _ => Term.var y),
      List.mem_flatMap.mpr ⟨_, hit, by simp [ofItemW]⟩, rfl, ?_⟩
    exact Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, by simp⟩
  | pub w t => exact absurd hd (by simp [Item.dedVar])
  | eq u v => exact absurd hd (by simp [Item.dedVar])
  | neq u v => exact absurd hd (by simp [Item.dedVar])

/-! ### The invariant at the renamed system -/

/-- **And so the two names separate the kinds**: no value mentions a variable the renamed system
introduces. A value's variable is a constraint's — chapter 3's own name, which the renaming has
moved out of the way — and a parameter is no constraint's (`SysWF.csDed_not_csPars`). -/
theorem sep_ofCSystemW {Γ : CSystem S α ι} (hW : WFresh W Γ) (hwf : SysWF Γ) :
    ∀ p ∈ xValVars (ofCSystemW W Γ), p ∉ xIntro (ofCSystemW W Γ) := by
  intro p hp hc
  rw [xValVars_ofCSystemW] at hp
  have hpd : p ∈ csDed Γ := xValVars_subset_csDed hwf hp
  rw [xIntro_ofCSystemW] at hc
  rcases hc with hc | ⟨q, -, rfl⟩
  · exact hwf.csDed_not_csPars _ hpd hc
  · exact hW.fresh q.1 q.2 (mem_xVars_of_mem_xValVars hp)

/-- **The renamed system is well formed**: the only thing the renaming changes is which variable a
constraint introduces, and the new one is fresh. -/
theorem xSysWF_append_ofItemW [Kinds S] {Γ : XSystem S α ι} {it : Item S α ι} (h : XSysWF Γ)
    (hbp : ∀ p, it.par = some p → p ∉ xIntro Γ)
    (hbd : ∀ q, it.dedVar = some q → (⟨q.1, W q.1 q.2⟩ : Sigma α) ∉ xIntro Γ)
    (hv : Item.varSet it ⊆ xCovered Γ) : XSysWF (Γ ++ ofItemW W it) := by
  cases it with
  | pub w t =>
    have h₁ : XSysWF (Γ ++ [(XItem.pub w : XItem S α ι)]) :=
      .snoc h (fun p hp => hbp p (by simpa [Item.par, eq_comm] using hp))
        (by simp [XItem.ruleVars]) trivial
    have hgoal : Γ ++ ofItemW W (Item.pub w t) =
        (Γ ++ [(XItem.pub w : XItem S α ι)]) ++ [XItem.know (Term.var w) t] := by
      simp [ofItemW, ofItem]
    rw [hgoal]
    refine .snoc h₁ (by simp [XItem.intro, XItem.bound]) ?_ ⟨pubTerm_var _, ?_⟩
    · rw [xCovered_append]
      exact (hv.trans Set.subset_union_left : Item.varSet (Item.pub w t) ⊆ _)
    · simp only [Term.varFinset_var, Finset.coe_singleton, Set.singleton_subset_iff]
      exact Or.inl (by simp)
  | ded x =>
    have hgoal : Γ ++ ofItemW W (Item.ded x) =
        Γ ++ [XItem.ded (W _ x) (fun _ => (Term.var x : Term S α _))] := rfl
    rw [hgoal]
    refine .snoc h (fun p hp => ?_) (by simp [XItem.ruleVars]) trivial
    obtain rfl : (⟨_, W _ x⟩ : Sigma α) = p := by
      simpa [XItem.intro, XItem.bound, eq_comm] using hp
    exact hbd ⟨_, x⟩ rfl
  | eq u v =>
    have hgoal : Γ ++ ofItemW W (Item.eq u v) = Γ ++ [XItem.eq u v] := by simp [ofItemW, ofItem]
    rw [hgoal]
    exact .snoc h (by simp [XItem.intro, XItem.bound]) (by simp [XItem.ruleVars]) trivial
  | neq u v =>
    have hgoal : Γ ++ ofItemW W (Item.neq u v) = Γ ++ [XItem.neq u v] := by simp [ofItemW, ofItem]
    rw [hgoal]
    exact .snoc h (by simp [XItem.intro, XItem.bound]) (by simp [XItem.ruleVars]) trivial

theorem xSysWF_ofCSystemW [Kinds S] [Nonempty ι] {Γ : CSystem S α ι} (hW : WFresh W Γ)
    (h : SysWF Γ) :
    XSysWF (ofCSystemW W Γ) := by
  induction Γ using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton Δ it ih =>
    obtain ⟨hwf, hb, hv⟩ := h.snoc_inv
    have hWΔ : WFresh W Δ := by
      refine ⟨fun τ x hc => hW.fresh τ x ?_, hW.inj⟩
      exact xVars_mono (by rw [ofCSystem_append]; exact List.subset_append_left ..) hc
    rw [ofCSystemW_append, ofCSystemW_singleton]
    refine xSysWF_append_ofItemW (ih hWΔ hwf) (fun p hp => ?_) (fun q hq => ?_) ?_
    · rw [xIntro_ofCSystemW]
      rintro (hcp | ⟨⟨ν, z⟩, hqd, rfl⟩)
      · refine hb _ ?_ (csPars_subset_csBound _ hcp)
        cases it <;> simp_all [Item.par, Item.bound]
      · refine hW.fresh ν z (mem_xVars_of_mem_xIntro ?_)
        rw [xIntro_ofCSystem, xBound_ofCSystem]
        refine csPars_subset_csBound _ ?_
        rw [csPars_append]
        exact Or.inr (by simp [csPars, ← hp])
    · rw [xIntro_ofCSystemW]
      rintro (hcp | ⟨⟨ν, z⟩, hqd, heq⟩)
      · refine hW.fresh _ q.2 (mem_xVars_of_mem_xIntro ?_)
        rw [xIntro_ofCSystem, xBound_ofCSystem]
        exact csPars_subset_csBound _ (by rw [csPars_append]; exact Or.inl hcp)
      · rw [Sigma.mk.injEq] at heq
        obtain ⟨rfl, heq₂⟩ := heq
        obtain rfl : z = q.2 := (hW.inj _ q.2 z (eq_of_heq heq₂)).symm
        refine hb _ ?_ (csDed_subset_csBound _ hqd)
        cases it <;> simp_all [Item.dedVar, Item.bound]
    · rw [xCovered_ofCSystemW]
      exact hv

/-- **And stratified**, `prop:inv_strat`'s base case: a published value's variables are asked for by
constraints standing *before* the item that publishes them, so their arity is below the parameter's
level. -/
theorem xStrat_ofCSystemW [Kinds S] [Nonempty ι] {Γ : CSystem S α ι} (hW : WFresh W Γ)
    (h : SysWF Γ) :
    XStrat (ofCSystemW W Γ) := by
  induction Γ using List.reverseRecOn with
  | nil =>
    intro it hit
    simp [ofCSystemW] at hit
  | append_singleton Δ it ih =>
    obtain ⟨hwf, hb, hv⟩ := h.snoc_inv
    have hWΔ : WFresh W Δ := by
      refine ⟨fun τ x hc => hW.fresh τ x ?_, hW.inj⟩
      exact xVars_mono (by rw [ofCSystem_append]; exact List.subset_append_left ..) hc
    rw [ofCSystemW_append, ofCSystemW_singleton]
    refine (ih hWΔ hwf).append fun jt hjt => ?_
    cases it with
    | pub w t =>
      have hnotw : (⟨_, w⟩ : Sigma α) ∉ xPars (ofCSystemW W Δ) := by
        rw [xPars_ofCSystemW]
        exact fun hc => hb _ rfl (csPars_subset_csBound _ hc)
      simp only [ofItemW, ofItem, List.mem_cons, List.not_mem_nil, or_false] at hjt
      rcases hjt with rfl | rfl
      · trivial
      refine ⟨fun y hy => ?_, fun x hx => ?_⟩
      · obtain rfl : y = w := by
          rw [Term.var.injEq] at hy
          exact hy.symm
        rw [xPars_append]
        exact Or.inr (by simp [xPars, ofItemW, ofItem, XItem.par])
      · have hxd : x ∈ csDed Δ := hv (by simpa [XItem.ruleVars, Item.varSet] using hx)
        refine ⟨⟨x.1, W x.1 x.2⟩,
          (xCovers_ofCSystemW hxd).mono (List.subset_append_left ..), Or.inr ?_⟩
        rw [maxpar_var, show ofItemW W (Item.pub w t) =
          (XItem.pub w : XItem S α ι) :: [XItem.know (Term.var w) t] from rfl]
        refine dedLevel_lt_parLevel_of_mem (Γ₂ := [XItem.know (Term.var w) t]) hnotw ?_
        rw [xDed_ofCSystemW]
        exact ⟨x, hxd, rfl⟩
    | _ =>
      simp only [ofItemW, ofItem, List.mem_singleton] at hjt
      subst hjt
      trivial

/-- **Its environment rules are its parameters**, which are totally stratified by themselves. -/
theorem xTotStratSys_ofCSystemW [Kinds S] {Γ : CSystem S α ι}
    (hwf : XSysWF (ofCSystemW W Γ)) :
    XTotStratSys (ofCSystemW W Γ) := by
  intro it hit
  obtain ⟨jt, hjt, hmem⟩ := List.mem_flatMap.mp hit
  cases jt with
  | pub w t =>
    simp only [ofItemW, ofItem, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · trivial
    · exact totStratOk_pub hwf (List.mem_flatMap.mpr ⟨_, hjt, by simp [ofItemW, ofItem]⟩)
  | _ =>
    simp only [ofItemW, ofItem, List.mem_singleton] at hmem
    subst hmem
    trivial

end Rename

/-! ## The solution, read at the two names

The renaming changes nothing the solution reads except *where* a constraint's recipe is looked up,
so the assignment is re-indexed along `W` and everything else is untouched: a `pub` item's rule is
the parameter itself, not its image, so the frame is the same set of facts, and the parameters a
prefix publishes are the same. -/

section RenameSol

variable {W : ∀ τ : S.Srt, α τ → α τ} {E R : Rules S α} {rc rc' : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- The facts a system offers do not depend on the second-order names of its constraints: an
initial system's rules are its `pub` items, and their recipes are the parameters themselves. -/
theorem xFacts_ofCSystemW (Γ : CSystem S α ι) (rc rc' : Subst S α α)
    (hrc : ∀ p ∈ csPars Γ, rc p.1 p.2 = Term.var p.2)
    (hrc' : ∀ p ∈ csPars Γ, rc' p.1 p.2 = Term.var p.2)
    (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    xFacts rc' lv (ofCSystemW W Γ) = xFacts rc lv (ofCSystem Γ) := by
  have hmap : ∀ Δ : CSystem S α ι, (∀ p ∈ csPars Δ, rc p.1 p.2 = Term.var p.2) →
      (∀ p ∈ csPars Δ, rc' p.1 p.2 = Term.var p.2) →
      (ofCSystemW W Δ).map (XItem.fact rc' lv) = (ofCSystem Δ).map (XItem.fact rc lv) := by
    intro Δ
    induction Δ with
    | nil => intro _ _; rfl
    | cons it Η ih =>
      intro h1 h2
      have hsub : ∀ p ∈ csPars Η, p ∈ csPars (it :: Η) := fun p hp =>
        List.mem_map.mpr (by
          obtain ⟨jt, hjt, hd⟩ := List.mem_map.mp hp
          exact ⟨jt, List.mem_cons_of_mem _ hjt, hd⟩)
      rw [ofCSystemW_cons, ofCSystem_cons, List.map_append, List.map_append,
        ih (fun p hp => h1 p (hsub p hp)) (fun p hp => h2 p (hsub p hp))]
      congr 1
      cases it with
      | pub w t =>
        have hmem : (⟨_, w⟩ : Sigma α) ∈ csPars (Item.pub w t :: Η) :=
          List.mem_map.mpr ⟨Item.pub w t, List.mem_cons_self .., rfl⟩
        simp only [ofItemW, ofItem, List.map_cons, List.map_nil, XItem.fact, Term.subst_var,
          h1 _ hmem, h2 _ hmem]
      | _ => rfl
  rw [xFacts, xFacts]
  ext F
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hmap Γ hrc hrc']

open scoped Classical in
/-- The assignment read at the second-order names: `W x` gets what `x` had, and everything else is
its own recipe — which is the avoidance convention an equation's binders ask for, so the trimming of
`exists_rcOff_of_satBy` has nothing left to do here. -/
noncomputable def rcW (W : ∀ τ : S.Srt, α τ → α τ) (rc : Subst S α α) : Subst S α α :=
  fun τ y => if h : ∃ x : α τ, y = W τ x then rc τ h.choose else Term.var y

theorem rcW_apply (hinj : ∀ (τ : S.Srt) (x y : α τ), W τ x = W τ y → x = y)
    (rc : Subst S α α) {τ : S.Srt} (x : α τ) : rcW W rc τ (W τ x) = rc τ x := by
  rw [rcW]
  split
  · rename_i h
    exact congrArg (rc τ) (hinj τ h.choose x h.choose_spec.symm)
  · rename_i h
    exact absurd ⟨x, rfl⟩ h

theorem rcW_of_not_mem_range {rc : Subst S α α} {τ : S.Srt} {y : α τ}
    (h : ¬ ∃ x : α τ, y = W τ x) : rcW W rc τ y = Term.var y := by
  rw [rcW]
  split
  · rename_i h'
    exact absurd h' h
  · rfl

/-- **A run over one item's images travels to the two names**: the only thing it reads differently
is the recipe of the constraint, and that is the one place the re-indexed assignment is made to
agree. -/
theorem xRunsFrom_ofItemW [Kinds S] [DecidableEq (Sigma α)] {Γ₀ Γ : CSystem S α ι}
    {it : Item S α ι}
    (hrc : ∀ (τ : S.Srt) (x : α τ), rc' τ (W τ x) = rc τ x)
    (hpar : ∀ p ∈ csPars Γ₀, rc p.1 p.2 = Term.var p.2)
    (hpar' : ∀ p ∈ csPars Γ₀, rc' p.1 p.2 = Term.var p.2)
    (hok : XRunsFrom E R false rc lv (ofCSystem Γ₀) (ofCSystem Γ) (ofItem it)) :
    XRunsFrom E R false rc' lv (ofCSystemW W Γ₀) (ofCSystemW W Γ) (ofItemW W it) := by
  cases it with
  | pub w t => exact ⟨trivial, trivial, trivial⟩
  | @ded τ x =>
    refine ⟨?_, trivial⟩
    have hok' := hok.1
    simp only [XItemOk] at hok' ⊢
    rw [hrc τ x, xFacts_ofCSystemW Γ₀ rc rc' hpar hpar' lv]
    refine ⟨⟨hok'.1.1, ?_⟩, hok'.2⟩
    rw [xPars_ofCSystemW']
    exact hok'.1.2
  | eq u v => exact ⟨hok.1, trivial⟩
  | neq u v => exact ⟨hok.1, trivial⟩

/-- **And so does the run.** -/
theorem xRunsFrom_ofCSystemW [Kinds S] [DecidableEq (Sigma α)] {Γ₀ : CSystem S α ι}
    (hrc : ∀ (τ : S.Srt) (x : α τ), rc' τ (W τ x) = rc τ x)
    (hpar : ∀ p ∈ csPars Γ₀, rc p.1 p.2 = Term.var p.2)
    (hpar' : ∀ p ∈ csPars Γ₀, rc' p.1 p.2 = Term.var p.2) :
    ∀ {Γ Δ : CSystem S α ι},
      XRunsFrom E R false rc lv (ofCSystem Γ₀) (ofCSystem Γ) (ofCSystem Δ) →
      XRunsFrom E R false rc' lv (ofCSystemW W Γ₀) (ofCSystemW W Γ) (ofCSystemW W Δ)
  | _, [], _ => trivial
  | Γ, it :: Δ, hrun => by
    rw [ofCSystem_cons, XRunsFrom_append] at hrun
    rw [ofCSystemW_cons, XRunsFrom_append]
    refine ⟨xRunsFrom_ofItemW hrc hpar hpar' hrun.1, ?_⟩
    have h2 := xRunsFrom_ofCSystemW (Γ₀ := Γ₀) (Γ := Γ ++ [it]) (Δ := Δ) hrc hpar hpar'
      (by rw [ofCSystem_append, ofCSystem_singleton]; exact hrun.2)
    rwa [ofCSystemW_append, ofCSystemW_singleton] at h2

/-- **The solution, at the two names.** -/
theorem xSatBy_ofCSystemW [Kinds S] [DecidableEq (Sigma α)] {Γ : CSystem S α ι}
    (hrc : ∀ (τ : S.Srt) (x : α τ), rc' τ (W τ x) = rc τ x)
    (hpar : ∀ p ∈ csPars Γ, rc p.1 p.2 = Term.var p.2)
    (hpar' : ∀ p ∈ csPars Γ, rc' p.1 p.2 = Term.var p.2)
    (hsat : XSatBy E R false rc lv (ofCSystem Γ)) :
    XSatBy E R false rc' lv (ofCSystemW W Γ) := by
  have h := xRunsFrom_ofCSystemW (Γ₀ := Γ) (Γ := []) (Δ := Γ) (rc' := rc') hrc hpar hpar'
    (by simpa [XSatBy] using hsat)
  simpa [XSatBy] using h

/-- **The frame does not see the constraints' names either**, `xFrame` reading only the published
values — so the two encodings evaluate a recipe the same way. -/
theorem xFrame_ofCSystemW [DecidableEq (Sigma α)] (Γ : CSystem S α ι)
    (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    xFrame (ofCSystemW W Γ) lv = xFrame (ofCSystem Γ) lv := by
  induction Γ with
  | nil => rfl
  | cons it Δ ih =>
    rw [ofCSystemW_cons, ofCSystem_cons]
    cases it with
    | @ded τ x =>
      change xFrame (XItem.ded (W τ x) (fun _ => Term.var x) :: ofCSystemW W Δ) lv
        = xFrame (XItem.ded x (fun _ => Term.var x) :: ofCSystem Δ) lv
      rw [xFrame_cons_of_frameVar_none rfl, xFrame_cons_of_frameVar_none rfl, ih]
    | pub w t =>
      have h1 : xFrame (ofItemW W (Item.pub w t) ++ ofCSystemW W Δ) lv
          = updSubst (xFrame (ofCSystemW W Δ) lv) w (Val.isubst lv t) := by
        change xFrame (XItem.pub w :: XItem.know (Term.var w) t :: ofCSystemW W Δ) lv = _
        rw [xFrame_cons_of_frameVar_none rfl, xFrame_cons_know_var]
      have h2 : xFrame (ofItem (Item.pub w t) ++ ofCSystem Δ) lv
          = updSubst (xFrame (ofCSystem Δ) lv) w (Val.isubst lv t) := by
        change xFrame (XItem.pub w :: XItem.know (Term.var w) t :: ofCSystem Δ) lv = _
        rw [xFrame_cons_of_frameVar_none rfl, xFrame_cons_know_var]
      rw [h1, h2, ih]
    | eq u v =>
      change xFrame (XItem.eq u v :: ofCSystemW W Δ) lv
        = xFrame (XItem.eq u v :: ofCSystem Δ) lv
      rw [xFrame_cons_of_frameVar_none rfl, xFrame_cons_of_frameVar_none rfl, ih]
    | neq u v =>
      change xFrame (XItem.neq u v :: ofCSystemW W Δ) lv
        = xFrame (XItem.neq u v :: ofCSystem Δ) lv
      rw [xFrame_cons_of_frameVar_none rfl, xFrame_cons_of_frameVar_none rfl, ih]

/-! ### And back, which is what §4.6's criterion needs

The construction runs at `ofCSystemW` and the criterion is about the initial system itself, so the
reflection has to go the other way too: a solution of the system read with the fresh second-order
names is one of the system read with the constraints' own. Nothing new is needed — the facts of the
two encodings are *equal* (`xFacts_ofCSystemW`) and so are their parameters (`xPars_ofCSystemW'`) —
but the recipes move: what answers the constraint `W x ▷? x` of the one answers `x ▷? x` of the
other, so the solution read back is `rc' ∘ W` where the constraints are.
-/

/-- **A run over one item's images travels back.** -/
theorem xRunsFrom_ofItemW' [Kinds S] [DecidableEq (Sigma α)] {weak : Bool}
    {Γ₀ Γ : CSystem S α ι} {it : Item S α ι}
    (hrc : ∀ (τ : S.Srt) (x : α τ), it = (Item.ded x : Item S α ι) → rc' τ (W τ x) = rc τ x)
    (hpar : ∀ p ∈ csPars Γ₀, rc p.1 p.2 = Term.var p.2)
    (hpar' : ∀ p ∈ csPars Γ₀, rc' p.1 p.2 = Term.var p.2)
    (hok : XRunsFrom E R weak rc' lv (ofCSystemW W Γ₀) (ofCSystemW W Γ) (ofItemW W it)) :
    XRunsFrom E R weak rc lv (ofCSystem Γ₀) (ofCSystem Γ) (ofItem it) := by
  cases it with
  | pub w t => exact ⟨trivial, trivial, trivial⟩
  | @ded τ x =>
    refine ⟨?_, trivial⟩
    have hok' := hok.1
    simp only [XItemOk] at hok' ⊢
    rw [hrc τ x rfl, xFacts_ofCSystemW Γ₀ rc rc' hpar hpar' lv] at hok'
    refine ⟨⟨hok'.1.1, ?_⟩, hok'.2⟩
    rw [← xPars_ofCSystemW' (W := W)]
    exact hok'.1.2
  | eq u v => exact ⟨hok.1, trivial⟩
  | neq u v => exact ⟨hok.1, trivial⟩

/-- **And so does the run.** -/
theorem xRunsFrom_ofCSystemW' [Kinds S] [DecidableEq (Sigma α)] {weak : Bool}
    {Γ₀ : CSystem S α ι}
    (hpar : ∀ p ∈ csPars Γ₀, rc p.1 p.2 = Term.var p.2)
    (hpar' : ∀ p ∈ csPars Γ₀, rc' p.1 p.2 = Term.var p.2) :
    ∀ {Γ Δ : CSystem S α ι},
      (∀ (τ : S.Srt) (x : α τ), (⟨τ, x⟩ : Sigma α) ∈ csDed Δ → rc' τ (W τ x) = rc τ x) →
      XRunsFrom E R weak rc' lv (ofCSystemW W Γ₀) (ofCSystemW W Γ) (ofCSystemW W Δ) →
      XRunsFrom E R weak rc lv (ofCSystem Γ₀) (ofCSystem Γ) (ofCSystem Δ)
  | _, [], _, _ => trivial
  | Γ, it :: Δ, hrc, hrun => by
    rw [ofCSystemW_cons, XRunsFrom_append] at hrun
    rw [ofCSystem_cons, XRunsFrom_append]
    refine ⟨xRunsFrom_ofItemW' (fun τ x hx => hrc τ x ?_) hpar hpar' hrun.1, ?_⟩
    · subst hx
      simp [csDed, Item.dedVar]
    · have h2 := xRunsFrom_ofCSystemW' (Γ₀ := Γ₀) (Γ := Γ ++ [it]) (Δ := Δ) hpar hpar'
        (fun τ x hx => hrc τ x (by
          simp only [csDed, Set.mem_ofPred_eq, List.map_cons] at hx ⊢
          exact List.mem_cons_of_mem _ hx))
        (by rw [ofCSystemW_append, ofCSystemW_singleton]; exact hrun.2)
      rwa [ofCSystem_append, ofCSystem_singleton] at h2

/-- **The solution, read back at the constraints' own names.** -/
theorem xSatBy_ofCSystem_of_W [Kinds S] [DecidableEq (Sigma α)] {weak : Bool}
    {Γ : CSystem S α ι}
    (hrc : ∀ (τ : S.Srt) (x : α τ), (⟨τ, x⟩ : Sigma α) ∈ csDed Γ → rc' τ (W τ x) = rc τ x)
    (hpar : ∀ p ∈ csPars Γ, rc p.1 p.2 = Term.var p.2)
    (hpar' : ∀ p ∈ csPars Γ, rc' p.1 p.2 = Term.var p.2)
    (hsat : XSatBy E R weak rc' lv (ofCSystemW W Γ)) :
    XSatBy E R weak rc lv (ofCSystem Γ) := by
  have h := xRunsFrom_ofCSystemW' (Γ₀ := Γ) (Γ := []) (Δ := Γ) hpar hpar' hrc
    (by simpa [XSatBy] using hsat)
  simpa [XSatBy] using h

/-- **The encoding with the fresh names meets `prop:correction`'s invariant**, which is the base the
criterion's backward half runs from: its rules are the frame's, computed in itself, and it has no
equation. Both halves come from the plain encoding's (`xReach_ofCSystem`), the facts and the frame
of the two being the same (`xFacts_ofCSystemW`, `xFrame_ofCSystemW`). -/
theorem xReach_ofCSystemW [Kinds S] [DecidableEq (Sigma α)] [Nonempty ι] {Γ₀ : CSystem S α ι}
    (hwf : SysWF Γ₀) : XReach E R (ofCSystemW W Γ₀) (ofCSystemW W Γ₀) where
  phiOk := by
    intro rc lv hrc hsat
    have hpar : ∀ p ∈ csPars Γ₀, rc p.1 p.2 = Term.var p.2 := by
      intro p hp
      exact hrc p (by rw [xPars_ofCSystemW]; exact hp)
    have hrc' : RcOk rc (ofCSystem Γ₀) := by
      intro p hp
      rw [xPars_ofCSystem] at hp
      exact hpar p hp
    have hfacts : xFacts rc lv (ofCSystemW W Γ₀) = xFacts rc lv (ofCSystem Γ₀) :=
      xFacts_ofCSystemW Γ₀ rc rc hpar hpar lv
    refine ⟨fun F hF => ?_, fun Zs υ M N hmem => ?_⟩
    · obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hF
      cases it with
      | know M t =>
        obtain ⟨w, rfl⟩ := xIsFrame_ofCSystemW Γ₀ _ M t hit
        have hf : some (⟨_, ((Term.var w).subst rc, Val.isubst lv t)⟩ : XFact S α ι) = some F :=
          hfact
        cases Option.some.inj hf
        have hpub : Item.pub w t ∈ Γ₀ := mem_ofCSystemW_know hit
        have hparW : (⟨_, w⟩ : Sigma α) ∈ xPars (ofCSystemW W Γ₀) := by
          rw [xPars_ofCSystemW]
          exact mem_csPars_iff.mpr ⟨t, hpub⟩
        have hit' : XItem.know (Term.var w) t ∈ ofCSystem Γ₀ :=
          List.mem_flatMap.mpr ⟨Item.pub w t, hpub, by simp [ofItem]⟩
        rw [Term.subst_var, hrc _ hparW, xEval, xFrame_ofCSystemW, dsubst_var,
          xFrame_know (xFrameFun_ofCSystem hwf) hit']
        exact Val.Eqv.refl _
      | _ => exact absurd hfact (by simp [XItem.fact])
    · obtain ⟨it, hit, heq⟩ := List.mem_map.mp hmem
      cases it with
      | eqn Zs' M' N' => exact absurd hit (noEqn_ofCSystemW Γ₀ Zs' _ M' N')
      | _ => exact absurd heq (by simp [XItem.substSo])
  sound := fun _ _ _ hsat => hsat

/-- **And it is the identity on the parameters**, the new names being fresh. -/
theorem rcOk_rcW [DecidableEq (Sigma α)] {Γ : CSystem S α ι} (hW : WFresh W Γ)
    (rc : Subst S α α) : RcOk (rcW W rc) (ofCSystemW W Γ) := by
  intro p hp
  rw [xPars_ofCSystemW] at hp
  refine rcW_of_not_mem_range fun ⟨x, hx⟩ => hW.fresh p.1 x ?_
  refine mem_xVars_of_mem_xIntro ?_
  rw [xIntro_ofCSystem, xBound_ofCSystem]
  refine csPars_subset_csBound _ ?_
  rw [← hx]
  exact hp

/-! ### Pre-resolvedness and the invariant at the two names -/

section RenameInv

variable {W : ∀ τ : S.Srt, α τ → α τ} [Kinds S] [DecidableEq (Sigma α)] [Nonempty ι]
  {E R : Rules S α} {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The renamed system is pre-resolved.** Every constraint asks for a variable, and two
constraints asking for the *same* variable would carry the same second-order name — the renaming
being injective — which a well-formed system forbids. -/
theorem xPreResolved_ofCSystemW {Γ : CSystem S α ι} (hW : WFresh W Γ) (hwf : SysWF Γ) :
    XPreResolved (ofCSystemW W Γ) := by
  have hwfX : XSysWF (ofCSystemW W Γ) := xSysWF_ofCSystemW hW hwf
  refine ⟨fun it hit => ?_, fun Γ₁ Γ₂ Γ₃ it it' hdec => Set.disjoint_left.mpr fun p hp hp' => ?_⟩
  · obtain ⟨jt, -, hmem⟩ := List.mem_flatMap.mp hit
    cases jt with
    | ded x =>
      obtain rfl : it = XItem.ded (W _ x) (fun _ => (Term.var x : Term S α _)) := by
        simpa [ofItemW] using hmem
      exact ⟨x, rfl⟩
    | pub w t =>
      simp only [ofItemW, ofItem, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> trivial
    | _ =>
      simp only [ofItemW, ofItem, List.mem_singleton] at hmem
      subst hmem
      trivial
  -- the two items cover something, so both are constraints, and then they are the same one
  have hit : it ∈ ofCSystemW W Γ := by
    rw [hdec]; exact List.mem_append_right _ (List.mem_cons_self ..)
  have hit' : it' ∈ ofCSystemW W Γ := by
    rw [hdec]
    exact List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..)))
  obtain ⟨jt, hjt, hmem⟩ := List.mem_flatMap.mp hit
  obtain ⟨jt', hjt', hmem'⟩ := List.mem_flatMap.mp hit'
  have hded : ∀ {kt : Item S α ι} {ut : XItem S α ι}, ut ∈ ofItemW (ι := ι) W kt →
      (XItem.covered ut).Nonempty → ∃ (ν : S.Srt) (x : α ν), kt = Item.ded x ∧
        ut = XItem.ded (W ν x) (fun _ => (Term.var x : Term S α ν)) := by
    intro kt ut hu ⟨q, hq⟩
    cases kt with
    | ded x =>
      obtain rfl : ut = XItem.ded (W _ x) (fun _ => (Term.var x : Term S α _)) := by
        simpa [ofItemW] using hu
      exact ⟨_, x, rfl, rfl⟩
    | pub w t =>
      simp only [ofItemW, ofItem, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> exact absurd hq (by simp [XItem.covered])
    | _ =>
      simp only [ofItemW, ofItem, List.mem_singleton] at hu
      subst hu
      exact absurd hq (by simp [XItem.covered])
  obtain ⟨ν, x, rfl, rfl⟩ := hded hmem ⟨p, hp⟩
  obtain ⟨ν', x', rfl, rfl⟩ := hded hmem' ⟨p, hp'⟩
  have hdec' : ofCSystemW W Γ =
      (Γ₁ ++ XItem.ded (W _ x) (fun _ => (Term.var x : Term S α _)) :: Γ₂) ++
        XItem.ded (W _ x') (fun _ => (Term.var x' : Term S α _)) :: Γ₃ := by
    rw [hdec]; simp
  obtain ⟨hb, -, -⟩ := hwfX.at_pos hdec'
  -- the two constraints cover the same variable, so they carry the same name
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
  obtain ⟨i', hi'⟩ := Set.mem_iUnion.mp hp'
  simp only [Finset.mem_coe, Term.varFinset_var, Finset.mem_singleton] at hi hi'
  rw [hi] at hi'
  rw [Sigma.mk.injEq] at hi'
  obtain ⟨rfl, hx⟩ := hi'
  obtain rfl : x = x' := eq_of_heq hx
  refine hb (⟨_, W _ x⟩ : Sigma α) (by simp [XItem.intro, XItem.bound]) ?_
  exact mem_xIntro_of_mem (List.mem_append_right _ (List.mem_cons_self ..))
    (by simp [XItem.intro, XItem.bound])

/-- **And the whole of the invariant `lem:comp_prio` reads** — `sep` included, which is the point of
the two names. -/
theorem xPhaseOk_ofCSystemW {Γ : CSystem S α ι} (hW : WFresh W Γ) (hwf : SysWF Γ)
    (hsat : XSatBy E R false rc lv (ofCSystemW W Γ)) : XPhaseOk (ofCSystemW W Γ) rc :=
  ⟨⟨xSysWF_ofCSystemW hW hwf, xStrat_ofCSystemW hW hwf, sep_ofCSystemW hW hwf,
      xNpsOk_ofCSystemW Γ, xValsOk_ofCSystemW Γ,
      fun _ hp => maxpar_le_dedLevel_of_xSatBy (xSysWF_ofCSystemW hW hwf) hsat hp,
      fun Zs υ A B hmem => absurd hmem (noEqn_ofCSystemW Γ Zs υ A B)⟩,
    xTotStratSys_ofCSystemW (xSysWF_ofCSystemW hW hwf), xTotStratEqns_ofCSystemW Γ⟩

end RenameInv

end RenameSol



section Initial

variable [DecidableEq (Sigma α)]

/-- **An initial system resolves nothing**, so no value can mention a resolved variable. -/
theorem xValsOk_ofCSystem (Γ : CSystem S α ι) : XValsOk (ofCSystem Γ) := by
  intro it hit p hp hc
  obtain ⟨jt, hjt, hs⟩ := List.mem_map.mp hc
  obtain ⟨kt, -, hmem⟩ := List.mem_flatMap.mp hjt
  cases kt with
  | pub w t =>
    simp only [ofItem, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> simp [XItem.solvedFo] at hs
  | _ =>
    simp only [ofItem, List.mem_singleton] at hmem
    subst hmem
    simp [XItem.solvedFo] at hs

variable [Kinds S]

/-- **A system whose constraints cover exactly what they introduce is pre-resolved**, given that
each asks for a variable: the `covered` sets are then inside the `intro` sets, which a well-formed
system keeps disjoint. -/
theorem xPreResolved_of_covered_subset_intro {Γ : XSystem S α ι} (hwf : XSysWF Γ)
    (hvar : ∀ it ∈ Γ, XItem.VarRhs it)
    (hcov : ∀ it ∈ Γ, XItem.covered it ⊆ XItem.intro it) : XPreResolved Γ := by
  refine ⟨hvar, fun Γ₁ Γ₂ Γ₃ it it' hdec => Set.disjoint_left.mpr fun p hp hp' => ?_⟩
  have hit : it ∈ Γ := by
    rw [hdec]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  have hit' : it' ∈ Γ := by
    rw [hdec]
    exact List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..)))
  have hdec' : Γ = (Γ₁ ++ it :: Γ₂) ++ it' :: Γ₃ := by rw [hdec]; simp
  obtain ⟨hb, -, -⟩ := hwf.at_pos hdec'
  exact hb p (hcov it' hit' hp') (mem_xIntro_of_mem
    (List.mem_append_right _ (List.mem_cons_self ..)) (hcov it hit hp))

variable [Nonempty ι] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **An initial system is pre-resolved**: each of its constraints asks for the variable it
introduces, and nothing else is a constraint. -/
theorem xPreResolved_ofCSystem {Γ : CSystem S α ι} (hwf : SysWF Γ) :
    XPreResolved (ofCSystem Γ) := by
  refine xPreResolved_of_covered_subset_intro (xSysWF_ofCSystem hwf) (fun it hit => ?_)
    (fun it hit => ?_)
  · obtain ⟨jt, -, hmem⟩ := List.mem_flatMap.mp hit
    cases jt with
    | ded x =>
      obtain rfl : it = XItem.ded x (fun _ => (Term.var x : Term S α _)) := by
        simpa [ofItem] using hmem
      exact ⟨x, rfl⟩
    | pub w t =>
      simp only [ofItem, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> trivial
    | _ =>
      simp only [ofItem, List.mem_singleton] at hmem
      subst hmem
      trivial
  · obtain ⟨jt, -, hmem⟩ := List.mem_flatMap.mp hit
    cases jt with
    | ded x =>
      obtain rfl : it = XItem.ded x (fun _ => (Term.var x : Term S α _)) := by
        simpa [ofItem] using hmem
      intro p hp
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
      simp only [Finset.mem_coe, Term.varFinset_var, Finset.mem_singleton] at hi
      rw [hi]
      simp [XItem.intro, XItem.bound]
    | pub w t =>
      simp only [ofItem, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;>
        exact fun p hp => absurd hp (by simp [XItem.covered])
    | _ =>
      simp only [ofItem, List.mem_singleton] at hmem
      subst hmem
      exact fun p hp => absurd hp (by simp [XItem.covered])

/-- **The whole of the invariant `lem:comp_prio` reads, at an initial system** — bar the separation
of the kinds, which is taken as a hypothesis. Everything else is a theorem: the system is well
formed and stratified (§4.3), it resolves nothing, it carries no equation, and the recipes of a
solution are legal where they stand, which is the arity bound. -/
theorem xPhaseOk_ofCSystem {Γ : CSystem S α ι} (hwf : SysWF Γ)
    (hsat : XSatBy E R false rc lv (ofCSystem Γ))
    (hsep : ∀ p ∈ xValVars (ofCSystem Γ), p ∉ xIntro (ofCSystem Γ)) :
    XPhaseOk (ofCSystem Γ) rc :=
  ⟨⟨xSysWF_ofCSystem hwf, xStrat_ofCSystem hwf, hsep, xNpsOk_ofCSystem Γ,
      xValsOk_ofCSystem Γ,
      fun _ hp => maxpar_le_dedLevel_of_xSatBy (xSysWF_ofCSystem hwf) hsat hp,
      fun Zs υ A B hmem => absurd hmem (noEqn_ofCSystem Γ Zs υ A B)⟩,
    xTotStratSys_ofCSystem (xSysWF_ofCSystem hwf), xTotStratEqns_ofCSystem⟩

end Initial

/-! ## `prop:completude` -/

section Completeness

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {E R : Rules S α} {θ : Subst S α α}

set_option linter.unusedFintypeInType false in

/-- **`prop:completude` (completeness of standard derivations)**: let `R` be subterm-convergent,
`Σ₀` an initial system and `θ` a solution of it; then there is a **resolved** system `Σ` with `θ ⊨
Σ` and `Σ₀ ⟹* Σ` by a standard derivation.

Standard is read as §4.3.5 and §4.4 need it — a main rule on a pre-resolved system, then the
priority rules to the end (`XStdStar`). The thesis' `lem:comp_std`, which adds the *stopping
condition* on top of that, belongs with §4.5's termination, the only place that needs it.

The three hypotheses beside the solution are the conventions of §4.1 this encoding has to state;
the file's header says what each is and why. -/
theorem exists_resolved_of_initial_of_sep (i₀ : ι) {Γ₀ : CSystem S α ι}
    (hsub : SubtermProperty R)
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hER : ∀ p ∈ E, Conv R p.lhs p.rhs)
    (hconf : Confluent R) (hterm : Terminating R)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ))
    (hwf : SysWF Γ₀) (hsol : Sol E Γ₀ θ)
    (hsep : ∀ p ∈ xValVars (ofCSystem Γ₀), p ∉ xIntro (ofCSystem Γ₀))
    (hfresh : ∀ Θ : XSystem S α ι, XStdStar R (ofCSystem Γ₀) Θ → XRulesFresh R Θ) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XStdStar R (ofCSystem Γ₀) Λ ∧ XResolved E R Λ ∧ RcOk rc' Λ ∧
      XSatBy E R false rc' lv' Λ ∧ XLinkStep (rcOfSol Γ₀ θ) (ofCSystem Γ₀) rc' Λ := by
  -- the solution's recipes, with the parameters keeping themselves (`rcOfSol`)
  have hagree : ∀ (τ : S.Srt) (x : α τ), (⟨τ, x⟩ : Sigma α) ∈ csDed Γ₀ →
      θ τ x = rcOfSol Γ₀ θ τ x := fun τ x hx => (rcOfSol_of_mem_csDed hwf hx).symm
  have hsat : XSatBy E R false (rcOfSol Γ₀ θ) (fo (rcOfSol Γ₀ θ) Γ₀) (ofCSystem Γ₀) :=
    xSatBy_ofCSystem hwf rcOk_rcOfSol ((Sol_congr hagree).mp hsol)
  -- the opening run of the priority rules, which at an initial system is `Discard` alone
  obtain ⟨Λ₀, rc₀, hdisc, hres₀, hinv₀, hrc₀, hsat₀, -, hlink₀⟩ :=
    exists_discarded_of_preResolved i₀ (ofCSystem Γ₀) (rcOfSol Γ₀ θ)
      (xPhaseOk_ofCSystem hwf hsat hsep) (xPreResolved_ofCSystem hwf) rcOk_rcOfSol hsat
  obtain ⟨Λ, rc', lv', hrun, hresΛ, hrcΛ, hsatΛ, hlink⟩ :=
    exists_resolved_of_cases i₀ hsub hRE hER hconf hterm hRvar
      (fun Θ h => hfresh Θ ((XStdStar.start hdisc).trans h)) hcst hinv₀ hres₀ hrc₀ hsat₀
  exact ⟨Λ, rc', lv', (XStdStar.start hdisc).trans hrun, hresΛ, hrcΛ, hsatΛ, hlink₀.trans hlink⟩

set_option linter.unusedFintypeInType false in
/-- **`prop:completude` from an initial system, with what the derivation reports**: the same
statement as below, run at `exists_resolved_of_cases_cov` so that the derivation it builds carries
whatever the bundle says a phase buys. The opening `Discard` run is reported by `stdStart` and the
rest by the induction, so the two compose by `stdTrans`.

What the `Context` branch is given is the same hypothesis `exists_resolved_of_cases_cov` takes,
read at every system the derivation reaches — the opening run included, since the branch fires at
whatever system the phase starts from. -/
theorem exists_resolved_of_initial_cov (i₀ : ι) {Γ₀ : CSystem S α ι}
    {W : ∀ τ : S.Srt, α τ → α τ} (hsub : SubtermProperty R)
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hER : ∀ p ∈ E, Conv R p.lhs p.rhs)
    (hconf : Confluent R) (hterm : Terminating R)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hW : WFresh W Γ₀) (hwf : SysWF Γ₀) (hsol : Sol E Γ₀ θ)
    (hfresh : ∀ Θ : XSystem S α ι, XStdStar R (ofCSystemW W Γ₀) Θ → XRulesFresh R Θ)
    {QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop}
    {PCov : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {nextP : XSystem S α ι → XSystem S α ι → Finset (Sigma α) → Finset (Sigma α)}
    {MCov : XSystem S α ι → XSystem S α ι → Prop}
    {PRun : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {Std : XSystem S α ι → XSystem S α ι → Prop}
    (hspec : XStdSpec E R QP PCov nextP MCov PRun Std)
    (hcontext : ∀ (rc₀ : Subst S α α) (lv₀ : ∀ τ : S.Srt, α τ → Val S α ι τ)
      (Θ : XSystem S α ι), XStdStar R (ofCSystemW W Γ₀) Θ → XPhaseOk Θ rc₀ →
      XPrioResolved Θ → RcOk rc₀ Θ → XSatBy E R false rc₀ lv₀ Θ →
      (∀ q : SVal S α ι, (∀ i, Normal R (q.2 i)) → rSet Θ rc₀ lv₀ q.2 = ∅) →
      XContextPhase E R i₀ Θ rc₀ lv₀ Std) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XStdStar R (ofCSystemW W Γ₀) Λ ∧ Std (ofCSystemW W Γ₀) Λ ∧ XResolved E R Λ ∧
      RcOk rc' Λ ∧ XSatBy E R false rc' lv' Λ ∧
      XLinkStep (rcW W (rcOfSol Γ₀ θ)) (ofCSystemW W Γ₀) rc' Λ ∧ XPhaseOk Λ rc' := by
  -- the solution's recipes, with the parameters keeping themselves, re-indexed along `W`
  have hagree : ∀ (τ : S.Srt) (x : α τ), (⟨τ, x⟩ : Sigma α) ∈ csDed Γ₀ →
      θ τ x = rcOfSol Γ₀ θ τ x := fun τ x hx => (rcOfSol_of_mem_csDed hwf hx).symm
  have hpar : ∀ p ∈ csPars Γ₀, rcOfSol Γ₀ θ p.1 p.2 = Term.var p.2 := by
    intro p hp
    exact rcOk_rcOfSol p (by rw [xPars_ofCSystem]; exact hp)
  have hpar' : ∀ p ∈ csPars Γ₀, rcW W (rcOfSol Γ₀ θ) p.1 p.2 = Term.var p.2 := by
    intro p hp
    exact rcOk_rcW hW (rcOfSol Γ₀ θ) p (by rw [xPars_ofCSystemW]; exact hp)
  have hsat₀ : XSatBy E R false (rcOfSol Γ₀ θ) (fo (rcOfSol Γ₀ θ) Γ₀) (ofCSystem Γ₀) :=
    xSatBy_ofCSystem hwf rcOk_rcOfSol ((Sol_congr hagree).mp hsol)
  have hsat : XSatBy E R false (rcW W (rcOfSol Γ₀ θ)) (fo (rcOfSol Γ₀ θ) Γ₀)
      (ofCSystemW W Γ₀) :=
    xSatBy_ofCSystemW (fun τ x => rcW_apply hW.inj _ x) hpar hpar' hsat₀
  -- the opening run of the priority rules, which at an initial system is `Discard` alone
  obtain ⟨Λ₀, rc₀, hdisc, hres₀, hinv₀, hrc₀, hsat₀, -, hlink₀⟩ :=
    exists_discarded_of_preResolved i₀ (ofCSystemW W Γ₀) (rcW W (rcOfSol Γ₀ θ))
      (xPhaseOk_ofCSystemW hW hwf hsat) (xPreResolved_ofCSystemW hW hwf)
      (rcOk_rcW hW (rcOfSol Γ₀ θ)) hsat
  obtain ⟨Λ, rc', lv', hrun, hstd, hresΛ, hrcΛ, hsatΛ, hlink, hinvΛ⟩ :=
    exists_resolved_of_cases_cov i₀ hsub hRE hER hconf hterm hRvar
      (fun Θ h => hfresh Θ ((XStdStar.start hdisc).trans h)) hinv₀ hres₀ hrc₀ hsat₀ hspec
      (fun rc₁ lv₁ Θ h => hcontext rc₁ lv₁ Θ ((XStdStar.start hdisc).trans h))
  exact ⟨Λ, rc', lv', (XStdStar.start hdisc).trans hrun,
    hspec.stdTrans (hspec.stdStart hdisc) hstd, hresΛ, hrcΛ, hsatΛ, hlink₀.trans hlink, hinvΛ⟩

set_option linter.unusedFintypeInType false in
/-- **`prop:completude` (completeness of standard derivations)**: let `R` be subterm-convergent,
`Σ₀` an initial system and `θ` a solution of it; then there is a **resolved** system `Σ` with `θ ⊨
Σ` and `Σ₀ ⟹* Σ` by a standard derivation.

The initial system is read with the thesis' two names (`ofCSystemW`), `W` being the second-order
variables its constraints carry — fresh for the system and distinct from one another, which is what
`WFresh` says and what §4.1 gives. (Such a `W` exists whenever the supply of variables of each sort
is infinite; the thesis does not construct it either, its initial system simply comes with the two
names.) With them `XPhaseOkBut.sep` is a theorem, so what is left beside the solution is §4.1's
renaming convention for rewrite rules.

The derivation opens with the priority rules, which at an initial system is a run of `Discard`
alone — the step the thesis takes to get property (a), and `XStdStar`'s base case here.

Standard is read as §4.3.5 and §4.4 need it — a main rule on a pre-resolved system, then the
priority rules to the end (`XStdStar`). The thesis' `lem:comp_std`, which adds the *stopping
condition* on top of that, belongs with §4.5's termination, the only place that needs it. -/
theorem exists_resolved_of_initial (i₀ : ι) {Γ₀ : CSystem S α ι}
    {W : ∀ τ : S.Srt, α τ → α τ} (hsub : SubtermProperty R)
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hER : ∀ p ∈ E, Conv R p.lhs p.rhs)
    (hconf : Confluent R) (hterm : Terminating R)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ))
    (hW : WFresh W Γ₀) (hwf : SysWF Γ₀) (hsol : Sol E Γ₀ θ)
    (hfresh : ∀ Θ : XSystem S α ι, XStdStar R (ofCSystemW W Γ₀) Θ → XRulesFresh R Θ) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XStdStar R (ofCSystemW W Γ₀) Λ ∧ XResolved E R Λ ∧ RcOk rc' Λ ∧
      XSatBy E R false rc' lv' Λ ∧ XLinkStep (rcW W (rcOfSol Γ₀ θ)) (ofCSystemW W Γ₀) rc' Λ := by
  -- the solution's recipes, with the parameters keeping themselves, re-indexed along `W`
  have hagree : ∀ (τ : S.Srt) (x : α τ), (⟨τ, x⟩ : Sigma α) ∈ csDed Γ₀ →
      θ τ x = rcOfSol Γ₀ θ τ x := fun τ x hx => (rcOfSol_of_mem_csDed hwf hx).symm
  have hpar : ∀ p ∈ csPars Γ₀, rcOfSol Γ₀ θ p.1 p.2 = Term.var p.2 := by
    intro p hp
    exact rcOk_rcOfSol p (by rw [xPars_ofCSystem]; exact hp)
  have hpar' : ∀ p ∈ csPars Γ₀, rcW W (rcOfSol Γ₀ θ) p.1 p.2 = Term.var p.2 := by
    intro p hp
    exact rcOk_rcW hW (rcOfSol Γ₀ θ) p (by rw [xPars_ofCSystemW]; exact hp)
  have hsat₀ : XSatBy E R false (rcOfSol Γ₀ θ) (fo (rcOfSol Γ₀ θ) Γ₀) (ofCSystem Γ₀) :=
    xSatBy_ofCSystem hwf rcOk_rcOfSol ((Sol_congr hagree).mp hsol)
  have hsat : XSatBy E R false (rcW W (rcOfSol Γ₀ θ)) (fo (rcOfSol Γ₀ θ) Γ₀)
      (ofCSystemW W Γ₀) :=
    xSatBy_ofCSystemW (fun τ x => rcW_apply hW.inj _ x) hpar hpar' hsat₀
  -- the opening run of the priority rules, which at an initial system is `Discard` alone
  obtain ⟨Λ₀, rc₀, hdisc, hres₀, hinv₀, hrc₀, hsat₀, -, hlink₀⟩ :=
    exists_discarded_of_preResolved i₀ (ofCSystemW W Γ₀) (rcW W (rcOfSol Γ₀ θ))
      (xPhaseOk_ofCSystemW hW hwf hsat) (xPreResolved_ofCSystemW hW hwf)
      (rcOk_rcW hW (rcOfSol Γ₀ θ)) hsat
  obtain ⟨Λ, rc', lv', hrun, hresΛ, hrcΛ, hsatΛ, hlink⟩ :=
    exists_resolved_of_cases i₀ hsub hRE hER hconf hterm hRvar
      (fun Θ h => hfresh Θ ((XStdStar.start hdisc).trans h)) hcst hinv₀ hres₀ hrc₀ hsat₀
  exact ⟨Λ, rc', lv', (XStdStar.start hdisc).trans hrun, hresΛ, hrcΛ, hsatΛ, hlink₀.trans hlink⟩

set_option linter.unusedFintypeInType false in

/-- **`prop:completude` with §4.1's renaming convention discharged**, and so with no hypothesis left
about `R` beyond subterm-convergence — in particular **`R` may be finite**.

§4.1.2's `Narrowing` and `Context` rules do not read a rule of `R`: each asks for a "fresh rule
drawn from `R`", a renaming of a rule of `R` with fresh variables. So the system the rules read is
`renClosure R`, and a derivation over it is exactly the thesis' derivation over `R`. Over the
closure the convention is a theorem (`xRulesFresh_renClosure_of_subtermProperty`), and the closure
costs nothing: `→_{renClosure R}` is literally `→_R`, so each hypothesis below is asked of `R`
itself and transported.

Read against `R` the convention was not merely unproved but **false** for a finite `R` with a rule
that has a variable — a derivation plants a renamed copy of that rule's variables into the system
it reaches, after which no rule of `R` is fresh for it. That is why the thesis puts the renaming in
the rules and asks finiteness only of §4.5's termination and §4.6's conclusion, never of §4.4:
"sound for every rewrite system `R`, complete for every subterm-convergent system `R`, and
terminating for every subterm-convergent *and* finite system `R`".

**Nothing is left beside the solution**: property (a) comes from the opening `Discard` run, the
separation of the kinds of variable from the two names, and the renaming convention from the
closure. The hypotheses are subterm-convergence of `R` (with `E` and `R` mutually convertible, a
public closed constant at each sort, and no rule of `R` with a variable for its left-hand side),
the two names fresh for the system, well-formedness, and the solution. -/
theorem exists_resolved_of_initial_renClosure (i₀ : ι) {Γ₀ : CSystem S α ι}
    {W : ∀ τ : S.Srt, α τ → α τ} (hsub : SubtermProperty R)
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hER : ∀ p ∈ E, Conv R p.lhs p.rhs)
    (hconf : Confluent R) (hterm : Terminating R)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ))
    (hW : WFresh W Γ₀) (hwf : SysWF Γ₀) (hsol : Sol E Γ₀ θ) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XStdStar (renClosure R) (ofCSystemW W Γ₀) Λ ∧ XResolved E (renClosure R) Λ ∧
        RcOk rc' Λ ∧ XSatBy E (renClosure R) false rc' lv' Λ ∧
        XLinkStep (rcW W (rcOfSol Γ₀ θ)) (ofCSystemW W Γ₀) rc' Λ :=
  exists_resolved_of_initial i₀ (subtermProperty_renClosure hsub)
    (conv_of_mem_renClosure hRE) (fun p hp => conv_renClosure_iff.mpr (hER p hp))
    (confluent_renClosure_iff.mpr hconf) (terminating_renClosure_iff.mpr hterm)
    (lhs_ne_var_renClosure hRvar) hcst hW hwf hsol
    (fun Θ _ => xRulesFresh_renClosure_of_subtermProperty hsub Θ)

end Completeness

section CompletenessInj

variable [Kinds S] [DecidableEq (Sigma α)] [Finite ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {E R : Rules S α} {θ : Subst S α α}

/-- **And over the closure the thesis means**, whose copies identify none of a rule's variables:
the convention holds there too (`xRulesFresh_renClosureInj_of_subtermProperty`), every condition on
the rules restricts to it, and it rewrites exactly as they do. This is the rule set the
*enumerators* produce steps over, so it is the one both halves of the criterion should speak of. -/
theorem exists_resolved_of_initial_renClosureInj (i₀ : ι) {Γ₀ : CSystem S α ι}
    {W : ∀ τ : S.Srt, α τ → α τ} (hsub : SubtermProperty R)
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hER : ∀ p ∈ E, Conv R p.lhs p.rhs)
    (hconf : Confluent R) (hterm : Terminating R)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ))
    (hW : WFresh W Γ₀) (hwf : SysWF Γ₀) (hsol : Sol E Γ₀ θ) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XStdStar (renClosureInj R) (ofCSystemW W Γ₀) Λ ∧
        XResolved E (renClosureInj R) Λ ∧
        RcOk rc' Λ ∧ XSatBy E (renClosureInj R) false rc' lv' Λ ∧
        XLinkStep (rcW W (rcOfSol Γ₀ θ)) (ofCSystemW W Γ₀) rc' Λ := by
  have : Fintype ι := Fintype.ofFinite ι
  exact exists_resolved_of_initial i₀ (subtermProperty_renClosureInj hsub)
    (conv_of_mem_renClosureInj hRE) (fun p hp => conv_renClosureInj_iff.mpr (hER p hp))
    (confluent_renClosureInj_iff.mpr hconf) (terminating_renClosureInj_iff.mpr hterm)
    (lhs_ne_var_renClosureInj hRvar) hcst hW hwf hsol
    (fun Θ _ => xRulesFresh_renClosureInj_of_subtermProperty hsub Θ)

end CompletenessInj

section CompletenessInjCov

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {E R : Rules S α} {θ : Subst S α α}

/-- **And the same with what the derivation reports**, which is the form the search's completeness
reads: the rules are the closure's, so every condition on them transports as above, and the bundle
and the `Context` branch come from the caller. -/
theorem exists_resolved_of_initial_renClosureInj_cov (i₀ : ι) {Γ₀ : CSystem S α ι}
    {W : ∀ τ : S.Srt, α τ → α τ} (hsub : SubtermProperty R)
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hER : ∀ p ∈ E, Conv R p.lhs p.rhs)
    (hconf : Confluent R) (hterm : Terminating R)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hW : WFresh W Γ₀) (hwf : SysWF Γ₀) (hsol : Sol E Γ₀ θ)
    {QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop}
    {PCov : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {nextP : XSystem S α ι → XSystem S α ι → Finset (Sigma α) → Finset (Sigma α)}
    {MCov : XSystem S α ι → XSystem S α ι → Prop}
    {PRun : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {Std : XSystem S α ι → XSystem S α ι → Prop}
    (hspec : XStdSpec E (renClosureInj R) QP PCov nextP MCov PRun Std)
    (hcontext : ∀ (rc₀ : Subst S α α) (lv₀ : ∀ τ : S.Srt, α τ → Val S α ι τ)
      (Θ : XSystem S α ι), XStdStar (renClosureInj R) (ofCSystemW W Γ₀) Θ → XPhaseOk Θ rc₀ →
      XPrioResolved Θ → RcOk rc₀ Θ → XSatBy E (renClosureInj R) false rc₀ lv₀ Θ →
      (∀ q : SVal S α ι, (∀ i, Normal (renClosureInj R) (q.2 i)) → rSet Θ rc₀ lv₀ q.2 = ∅) →
      XContextPhase E (renClosureInj R) i₀ Θ rc₀ lv₀ Std) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XStdStar (renClosureInj R) (ofCSystemW W Γ₀) Λ ∧ Std (ofCSystemW W Γ₀) Λ ∧
        XResolved E (renClosureInj R) Λ ∧
        RcOk rc' Λ ∧ XSatBy E (renClosureInj R) false rc' lv' Λ ∧
        XLinkStep (rcW W (rcOfSol Γ₀ θ)) (ofCSystemW W Γ₀) rc' Λ ∧ XPhaseOk Λ rc' := by
  exact exists_resolved_of_initial_cov i₀ (subtermProperty_renClosureInj hsub)
    (conv_of_mem_renClosureInj hRE) (fun p hp => conv_renClosureInj_iff.mpr (hER p hp))
    (confluent_renClosureInj_iff.mpr hconf) (terminating_renClosureInj_iff.mpr hterm)
    (lhs_ne_var_renClosureInj hRvar) hW hwf hsol
    (fun Θ _ => xRulesFresh_renClosureInj_of_subtermProperty hsub Θ) hspec hcontext

end CompletenessInjCov


end Procedure
