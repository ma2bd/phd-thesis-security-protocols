import Preliminaires.JointFree
import Preliminaires.Size
import Preliminaires.Unification

/-!
# Term lemmas chapter 4 needs and chapter 2 did not

Three of them.

The first is the one line §4.1.1 spends on the normalisation constraints of a resolved system:
"pour chaque `t ∈ 𝒩`, comme `t` est en forme `R`-normale, `tλ` l'est également car par hypothèse
les règles de `R` ne comportent pas de symbole libre". Formally, a rewrite step survives the
*replacement* of constants no rule mentions (`Step.replaceConsts`), so a step out of `tσ` maps back
to a step out of `t` when `σ` substitutes such constants for the variables — whence `normal_subst`.

The second is local: a substitution fixing the variables of a term fixes the term, which the
global lemmas of chapter 2 do not give.

The third is what the soundness of `Narrowing` needs of the replacement `Φ{t₀ ↦ r}` of §4.1.2:
replacing `t₀` by an `E`-equal term changes a term only up to `=_E` (`conv_replaces`). §2.5's
elementary replacements are exactly that notation — with the arguments matched *modulo `E`*,
where §4.1.2 matches them syntactically, which is the empty theory (`SynReplaces`).
-/

namespace Procedure

open Preliminaires

variable {S : Signature} {α : S.Srt → Type}

/-- **Substituting `E`-equal terms gives `E`-equal terms.** -/
theorem conv_subst_congr [DecidableEq (Sigma α)] {E : Rules S α} {σ σ' : Subst S α α} :
    ∀ {τ : S.Srt} {t : Term S α τ},
      (∀ p ∈ t.varFinset, Conv E (σ p.1 p.2) (σ' p.1 p.2)) → Conv E (t.subst σ) (t.subst σ')
  | _, .var x, h => h ⟨_, x⟩ (by simp)
  | _, .app f hf ts, h => by
    rw [Term.subst_app, Term.subst_app]
    exact conv_congr fun i => conv_subst_congr fun p hp =>
      h p (by
        rw [Term.varFinset_app]
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩)

/-! ## The symbols of a term -/

/-- The symbols occurring in a term. -/
def opFinset [DecidableEq S.Op] : ∀ {τ : S.Srt}, Term S α τ → Finset S.Op
  | _, .var _ => ∅
  | _, .app f _ ts => insert f (Finset.univ.biUnion fun i => opFinset (ts i))

@[simp] theorem mem_opFinset [DecidableEq S.Op] :
    ∀ {τ : S.Srt} {t : Term S α τ} {f : S.Op}, f ∈ opFinset t ↔ Occurs f t
  | _, .var x, f => by
    rw [opFinset]
    constructor
    · intro hc
      exact absurd hc (by simp)
    · intro hc
      cases hc
  | _, .app g hg ts, f => by
    simp only [opFinset, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨i, hi⟩)
      · exact Occurs.head hg ts
      · exact Occurs.arg ts i (mem_opFinset.mp hi)
    · intro h
      rcases h.app_inv with rfl | ⟨i, hi⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i, mem_opFinset.mpr hi⟩

/-! ## Rewriting survives the replacement of constants the rules avoid -/

/-- **A rewrite step survives the replacement of constants no rule mentions.** The replaced
symbols being constants, they can only match a variable of a left-hand side, so the step is the
same one under the substitution the replacement composes with. -/
theorem step_replaceConsts {R : Rules S α} {g : ∀ f : S.Op, Option (Term S α (S.resSort f))}
    (harity : ∀ f, Replaced g f → S.arity f = 0)
    (hR : ∀ p ∈ R, ¬ OccursAny (Replaced g) p.lhs ∧ ¬ OccursAny (Replaced g) p.rhs)
    {τ : S.Srt} {a b : Term S α τ} (h : Step R a b) :
    Step R (replaceConsts g a) (replaceConsts g b) := by
  induction h with
  | @rule υ l r σ hmem =>
    obtain ⟨hl, hr⟩ := hR ⟨υ, l, r⟩ hmem
    rw [replaceConsts_subst hl, replaceConsts_subst hr]
    exact .rule _ hmem
  | @congr υ f hf ts us i hstep hj ih =>
    have hfn : g f = none := eq_none_of_not_replaced fun hc => by
      have h0 := harity f hc
      have hpos := i.pos
      omega
    rw [replaceConsts_app_none hfn, replaceConsts_app_none hfn]
    exact .congr i ih fun j hj' => by rw [hj j hj']

/-- Replacing back the constants a substitution introduced returns the term. -/
theorem replaceConsts_subst_inv [DecidableEq (Sigma α)] {σ : Subst S α α}
    {g : ∀ f : S.Op, Option (Term S α (S.resSort f))} {τ : S.Srt} {t : Term S α τ}
    (ht : ¬ OccursAny (Replaced g) t)
    (hσ : ∀ p ∈ t.varFinset, replaceConsts g (σ p.1 p.2) = .var p.2) :
    replaceConsts g (t.subst σ) = t := by
  rw [replaceConsts_subst ht]
  exact Term.subst_eq_self_of_eq_var hσ

/-- **Two substitutions whose instances of a term agree, agree at the term's variables.** This is
the converse of `subst_congr_of_vars`, and it is what reads the strict decrease of the measure's
first component off a variable the assignment moves. -/
theorem subst_eq_of_subst_eq [DecidableEq (Sigma α)] {σ σ' : Subst S α α} :
    ∀ {τ : S.Srt} {t : Term S α τ}, t.subst σ = t.subst σ' →
      ∀ p ∈ t.varFinset, σ p.1 p.2 = σ' p.1 p.2
  | _, .var x, h, p, hp => by
    rw [Term.varFinset_var, Finset.mem_singleton] at hp
    subst hp
    exact h
  | _, .app f hf ts, h, p, hp => by
    rw [Term.varFinset_app] at hp
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hp
    have h' : (fun j => (ts j).subst σ) = fun j => (ts j).subst σ' := by
      have h'' : Term.app f hf (fun j => (ts j).subst σ)
          = Term.app f hf (fun j => (ts j).subst σ') := by
        simpa only [Term.subst_app] using h
      simp only [Term.app.injEq, heq_eq_eq, true_and] at h''
      exact h''
    exact subst_eq_of_subst_eq (congrFun h' i) p hi

/-! ## Replacing a subterm by an `E`-equal one -/

/-- A sound set of axioms only proves `E`-equalities: the `Conv` form of `conv_of_step_sound`. -/
theorem conv_of_conv_sound {E E₀ : Rules S α} (hsound : ∀ p ∈ E₀, Conv E p.lhs p.rhs)
    {τ : S.Srt} {a b : Term S α τ} (h : Conv E₀ a b) : Conv E a b := by
  induction h with
  | rel x y hxy => exact conv_of_step_sound hsound hxy
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- **A reduction by a sound set of rules is an `E`-equality**: the `ReflTransGen` form, which is
how the reductions a `Narrowing` step realises satisfy the equations and disequations. -/
theorem conv_of_reflTransGen_sound {E R : Rules S α} (hsound : ∀ p ∈ R, Conv E p.lhs p.rhs)
    {τ : S.Srt} {a b : Term S α τ} (h : Relation.ReflTransGen (Step R) a b) : Conv E a b := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | tail _ hst ih => exact Relation.EqvGen.trans _ _ _ ih (conv_of_step_sound hsound hst)

/-- **Convertible terms that are reduced are equal**, when `R` proves `E`'s axioms and is
confluent — the direction of "`R` is a convergent presentation of `E`" that the procedure needs to
turn an equality constraint its solution satisfies into a *unification* problem. The other
direction, that a reduction is an `E`-equality, is `conv_of_reflTransGen_sound` above. -/
theorem eq_of_conv_of_normal {E R : Rules S α} (hER : ∀ p ∈ E, Conv R p.lhs p.rhs)
    (hconf : Confluent R) {τ : S.Srt} {s t : Term S α τ} (h : Conv E s t) (hs : Normal R s)
    (ht : Normal R t) : s = t :=
  ARS.eq_of_eqvGen_of_normal (hconf τ) hs ht (conv_of_conv_sound hER h)

/-- Nothing rewrites under no rule. -/
theorem not_step_empty {τ : S.Srt} {a b : Term S α τ} : ¬ Step (∅ : Rules S α) a b := by
  intro h
  induction h with
  | rule σ hmem => exact absurd hmem (by simp)
  | congr i _ _ ih => exact ih

/-- So `=_R` for no rule is equality: this is the *syntactic* reading of a replacement. -/
theorem conv_empty_iff {τ : S.Srt} {a b : Term S α τ} :
    Conv (∅ : Rules S α) a b ↔ a = b := by
  constructor
  · intro h
    induction h with
    | rel x y hxy => exact absurd hxy not_step_empty
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  · rintro rfl
    exact Relation.EqvGen.refl _

/-- The `{t₀ ↦ r}` of §4.1.2, where `t₀ = f(t₁,…,tₙ)`: §2.5's elementary replacement with its
arguments matched syntactically. -/
abbrev SynReplaces (ρ : ElemRepl S α) {τ : S.Srt} (t u : Term S α τ) : Prop :=
  Replaces (∅ : Rules S α) ρ t u

/-- **A replacement changes a term only up to `=_E`** as soon as what it replaces is `E`-equal to
what it puts there. The replacement's own theory `E₀` need only be sound for `E`, so this covers
both the syntactic replacement of §4.1.2 (`E₀ = ∅`) and §2.5's replacement modulo `E`. -/
theorem conv_replaces {E E₀ : Rules S α} (hsound : ∀ p ∈ E₀, Conv E p.lhs p.rhs)
    {ρ : ElemRepl S α} {σ : Subst S α α}
    (hkey : Conv E ((Term.app ρ.head rfl ρ.args).subst σ) (ρ.target.subst σ))
    {τ : S.Srt} {t u : Term S α τ} (h : Replaces E₀ ρ t u) :
    Conv E (t.subst σ) (u.subst σ) := by
  induction h with
  | var x => exact Relation.EqvGen.refl _
  | @hit υ t hτ hm =>
    cases hτ
    obtain ⟨hτ', ws, rfl, hall⟩ := hm
    refine Relation.EqvGen.trans _ _ _ ?_ hkey
    simp only [Term.subst_app]
    exact conv_congr fun i => conv_subst (conv_of_conv_sound hsound (hall i)) σ
  | miss _ _ ih =>
    simp only [Term.subst_app]
    exact conv_congr ih

/-! ## A replacement, read as a reduction

§4.3.4 needs the *directed* form of `conv_replaces`: along `Narrowing` the values of the system are
not merely `=ᴱ`-equal to the old ones, they are what the old ones **reduce to**, which is what makes
the lemma usable for termination. The replacement being syntactic, the term it matches is the rule's
left-hand side on the nose, so each replaced occurrence is one rewrite step and the rest is
congruence. -/

section Reduce

/-- Rewriting one argument of an application, in any number of steps. -/
theorem Step.reflTransGen_congr_update {R : Rules S α} {τ : S.Srt} {f : S.Op}
    (hf : S.resSort f = τ) (ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i))
    (i : Fin (S.arity f)) {v w : Term S α (S.argSort f i)}
    (h : Relation.ReflTransGen (Step R) v w) :
    Relation.ReflTransGen (Step R) (.app f hf (Function.update ts i v))
      (.app f hf (Function.update ts i w)) := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hstep ih =>
    refine ih.tail ?_
    have h1 := Step.congr_update hf (Function.update ts i b) i hstep
    simp only [Function.update_idem] at h1
    exact h1

/-- **Rewriting every argument at once**, each in any number of steps. -/
theorem Step.reflTransGen_congr_all {R : Rules S α} {τ : S.Srt} {f : S.Op}
    {hf : S.resSort f = τ} {ts us : (i : Fin (S.arity f)) → Term S α (S.argSort f i)}
    (h : ∀ i, Relation.ReflTransGen (Step R) (ts i) (us i)) :
    Relation.ReflTransGen (Step R) (.app f hf ts) (.app f hf us) := by
  classical
  have key : ∀ n : ℕ, Relation.ReflTransGen (Step R) (.app f hf ts)
      (.app f hf fun i : Fin (S.arity f) => if (i : ℕ) < n then us i else ts i) := by
    intro n
    induction n with
    | zero => simpa using Relation.ReflTransGen.refl
    | succ n ih =>
      by_cases hn : n < S.arity f
      · refine ih.trans ?_
        have hupd : (fun i : Fin (S.arity f) => if (i : ℕ) < n + 1 then us i else ts i)
            = Function.update (fun i : Fin (S.arity f) => if (i : ℕ) < n then us i else ts i)
              (⟨n, hn⟩ : Fin (S.arity f)) (us ⟨n, hn⟩) := by
          funext i
          by_cases hi : i = (⟨n, hn⟩ : Fin (S.arity f))
          · subst hi
            simp
          · have hine : (i : ℕ) ≠ n := fun hc => hi (Fin.ext hc)
            rw [Function.update_of_ne hi]
            by_cases h2 : (i : ℕ) < n
            · simp [h2, Nat.lt_succ_of_lt h2]
            · simp [h2, show ¬ (i : ℕ) < n + 1 from by omega]
        have hbase : (fun i : Fin (S.arity f) => if (i : ℕ) < n then us i else ts i)
            = Function.update (fun i : Fin (S.arity f) => if (i : ℕ) < n then us i else ts i)
              (⟨n, hn⟩ : Fin (S.arity f)) (ts ⟨n, hn⟩) := by
          funext i
          by_cases hi : i = (⟨n, hn⟩ : Fin (S.arity f))
          · subst hi
            simp
          · rw [Function.update_of_ne hi]
        have hcongr := Step.reflTransGen_congr_update hf
          (fun i : Fin (S.arity f) => if (i : ℕ) < n then us i else ts i)
          (⟨n, hn⟩ : Fin (S.arity f)) (h (⟨n, hn⟩ : Fin (S.arity f)))
        rw [← hbase, ← hupd] at hcongr
        exact hcongr
      · have heq : (fun i : Fin (S.arity f) => if (i : ℕ) < n + 1 then us i else ts i)
            = (fun i : Fin (S.arity f) => if (i : ℕ) < n then us i else ts i) := by
          funext i
          have h2 := i.isLt
          have h1 : (i : ℕ) < n := by omega
          simp [h1, Nat.lt_succ_of_lt h1]
        rw [heq]
        exact ih
  have h1 := key (S.arity f)
  simpa using h1

/-- **Reducing the assignment reduces every instance**: a term under one assignment reduces to the
same term under a pointwise reduct of it. This is what §4.4's `Context` rules need, their `λ'`
reducing the values the old assignment gave. -/
theorem Step.reflTransGen_subst_pointwise {R : Rules S α} {σ σ' : Subst S α α}
    (h : ∀ (υ : S.Srt) (y : α υ), Relation.ReflTransGen (Step R) (σ υ y) (σ' υ y)) :
    ∀ {τ : S.Srt} (t : Term S α τ), Relation.ReflTransGen (Step R) (t.subst σ) (t.subst σ')
  | _, .var x => h _ x
  | _, .app f hf ts => by
    rw [Term.subst_app, Term.subst_app]
    exact Step.reflTransGen_congr_all fun i => Step.reflTransGen_subst_pointwise h (ts i)

/-- The same, asking the reductions only at the variables the term mentions. -/
theorem Step.reflTransGen_subst_of_varFinset [DecidableEq (Sigma α)] {R : Rules S α}
    {σ σ' : Subst S α α} :
    ∀ {τ : S.Srt} (t : Term S α τ),
      (∀ p ∈ t.varFinset, Relation.ReflTransGen (Step R) (σ p.1 p.2) (σ' p.1 p.2)) →
      Relation.ReflTransGen (Step R) (t.subst σ) (t.subst σ')
  | _, .var x, h => h ⟨_, x⟩ (by rw [Term.varFinset_var]; exact Finset.mem_singleton_self _)
  | _, .app f hf ts, h => by
    rw [Term.subst_app, Term.subst_app]
    refine Step.reflTransGen_congr_all fun i =>
      Step.reflTransGen_subst_of_varFinset (ts i) fun p hp => h p ?_
    rw [Term.varFinset_app, Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i, hp⟩

/-- **A syntactic replacement is a reduction**, as soon as what it replaces reduces, under the
substitution, to what it puts there. This is `conv_replaces` read in one direction, which is how
`Narrowing` changes the values of a system: `tσ ⟶*_R uσ`. -/
theorem reflTransGen_synReplaces {R : Rules S α} {ρ : ElemRepl S α} {σ : Subst S α α}
    (hkey : Relation.ReflTransGen (Step R) ((Term.app ρ.head rfl ρ.args).subst σ)
      (ρ.target.subst σ)) {τ : S.Srt} {t u : Term S α τ} (h : SynReplaces ρ t u) :
    Relation.ReflTransGen (Step R) (t.subst σ) (u.subst σ) := by
  induction h with
  | var x => exact .refl
  | @hit υ t hτ hm =>
    cases hτ
    obtain ⟨hτ', ws, rfl, hall⟩ := hm
    have hws : ws = ρ.args := funext fun i => conv_empty_iff.mp (hall i)
    subst hws
    exact hkey
  | miss _ _ ih =>
    simp only [Term.subst_app]
    exact Step.reflTransGen_congr_all ih

/-- **The same, asking the key reduction only where the replacement can fire.** A replacement fires
at a syntactic occurrence of `f(t₁,…,tₙ)`, so every variable of that term is a variable of the term
being rewritten; asking the reduction only then is what lets `Narrowing` build its assignment, where
the reduction at the *new* assignment is only available at the variables the construction has
already settled. -/
theorem reflTransGen_synReplaces' [DecidableEq (Sigma α)] {R : Rules S α} {ρ : ElemRepl S α}
    {σ : Subst S α α} :
    ∀ {τ : S.Srt} {t u : Term S α τ}, SynReplaces ρ t u →
      ((Term.app ρ.head rfl ρ.args).varFinset ⊆ t.varFinset →
        Relation.ReflTransGen (Step R) ((Term.app ρ.head rfl ρ.args).subst σ)
          (ρ.target.subst σ)) →
      Relation.ReflTransGen (Step R) (t.subst σ) (u.subst σ)
  | _, _, _, .var x, _ => .refl
  | _, _, _, .hit hτ hm, hkey => by
    cases hτ
    obtain ⟨hτ', ws, rfl, hall⟩ := hm
    have hws : ws = ρ.args := funext fun i => conv_empty_iff.mp (hall i)
    subst hws
    exact hkey (le_refl _)
  | _, _, _, .miss hm hall, hkey => by
    simp only [Term.subst_app]
    refine Step.reflTransGen_congr_all fun i =>
      reflTransGen_synReplaces' (hall i) fun hsub => hkey (hsub.trans fun p hp => ?_)
    rw [Term.varFinset_app, Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i, hp⟩

/-- **A replacement that fires is a *strict* reduction.** The occurrence it replaces is rewritten,
and what the replacement does elsewhere only adds steps. This is the witness `Narrowing`'s measure
decrease needs: the multiset order drops when a reducible term is replaced by a *different* term
below it, and "different" is exactly what a reduction in *some* steps does not give. -/
theorem transGen_synReplaces {R : Rules S α} {ρ : ElemRepl S α} {σ : Subst S α α}
    (hkey : Relation.TransGen (Step R) ((Term.app ρ.head rfl ρ.args).subst σ)
      (ρ.target.subst σ)) {τ : S.Srt} {t u : Term S α τ} (h : SynReplaces ρ t u) :
    HasMatch (∅ : Rules S α) ρ t → Relation.TransGen (Step R) (t.subst σ) (u.subst σ) := by
  induction h with
  | var x => exact fun hm => absurd hm HasMatch.var_inv
  | @hit υ s hτ hm =>
    cases hτ
    obtain ⟨hτ', ws, rfl, hall⟩ := hm
    have hws : ws = ρ.args := funext fun i => conv_empty_iff.mp (hall i)
    subst hws
    exact fun _ => hkey
  | @miss υ f hf ts us hmiss hall ih =>
    classical
    intro hm
    rcases HasMatch.app_inv hm with hc | ⟨i, hi⟩
    · exact absurd hc hmiss
    -- the argument the replacement fires in takes a step, the others only follow
    simp only [Term.subst_app]
    refine Relation.TransGen.trans_left
      (b := Term.app f hf (Function.update (fun j => (ts j).subst σ) i ((us i).subst σ))) ?_
      (Step.reflTransGen_congr_all fun j => ?_)
    · have h1 := Step.transGen_congr_update hf (fun j => (ts j).subst σ) i (ih i hi)
      rwa [Function.update_eq_self] at h1
    · by_cases hji : j = i
      · subst hji
        rw [Function.update_self]
      · rw [Function.update_of_ne hji]
        exact reflTransGen_synReplaces hkey.to_reflTransGen (hall j)

end Reduce

/-- **Substituting constants the rules do not mention keeps a term normal.** This is the line
§4.1.1 spends on the normalisation constraints of a resolved system. -/
theorem normal_subst {R : Rules S α} {σ : Subst S α α}
    {g : ∀ f : S.Op, Option (Term S α (S.resSort f))}
    (harity : ∀ f, Replaced g f → S.arity f = 0)
    (hR : ∀ p ∈ R, ¬ OccursAny (Replaced g) p.lhs ∧ ¬ OccursAny (Replaced g) p.rhs)
    {τ : S.Srt} {t : Term S α τ} (ht : Normal R t)
    (hinv : replaceConsts g (t.subst σ) = t) : Normal R (t.subst σ) := fun u hstep => by
  have h1 := step_replaceConsts harity hR hstep
  rw [hinv] at h1
  exact ht _ h1

end Procedure
