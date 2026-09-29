import Procedure.Extended

/-!
# The arities the list carries

§4.3.2 and §4.4 are written in the arity arithmetic: `ar(X)` for a second-order variable,
`maxpar(M)` and `maxar(M)` for a recipe, and the pre-order `M ⪯ N` of Definition 4.7. In this
encoding a system is a list and those numbers are *positions*: `ar(X)` is the number of `pub` items
before `X`'s constraint, `maxpar(M)` the least number of published parameters that covers `M`, and
`maxar(M)` the greatest arity of a second-order variable `M` mentions.

So the conditions the rules state positionally — `RecipeIn (xPars Γ₁) M`, "legal at this position" —
and the thesis' inequalities are two readings of one thing, and the bridge between them is
`mem_xPars_iff_level`. The numbers are what §4.4's invariants compare and what §4.5's measure adds
up; the list is what defines them.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## How many parameters a frame publishes -/

section Pars

/-- The number of parameters a frame publishes: the thesis' maximal arity `k₀`. -/
def nPars (Γ : XSystem S α ι) : ℕ := (Γ.filter fun it => (XItem.par it).isSome).length

@[simp] theorem nPars_nil : nPars ([] : XSystem S α ι) = 0 := rfl

@[simp] theorem nPars_cons_of_par_none {it : XItem S α ι} (h : XItem.par it = none)
    (Γ : XSystem S α ι) : nPars (it :: Γ) = nPars Γ := by
  simp [nPars, h]

@[simp] theorem nPars_cons_pub {τ : S.Srt} (w : α τ) (t : Val S α ι τ) (Γ : XSystem S α ι) :
    nPars (XItem.pub w t :: Γ) = nPars Γ + 1 := by
  simp [nPars, XItem.par]

@[simp] theorem nPars_append (Γ Δ : XSystem S α ι) : nPars (Γ ++ Δ) = nPars Γ + nPars Δ := by
  simp [nPars, List.filter_append]

end Pars

/-! ## The level of a variable -/

section Levels

variable [DecidableEq (Sigma α)]

/-- The number of parameters published up to and including the `pub` item that binds `p`, when the
frame publishes it: `p`'s own arity plus one. -/
def parLevel? : XSystem S α ι → Sigma α → Option ℕ
  | [], _ => none
  | it :: rest, p =>
    match XItem.par it with
    | some q => if q = p then some 1 else (parLevel? rest p).map (· + 1)
    | none => parLevel? rest p

/-- The same as a number, `0` standing for "the frame does not publish it". -/
def parLevel (Γ : XSystem S α ι) (p : Sigma α) : ℕ := (parLevel? Γ p).getD 0

/-- The number of parameters published before the constraint that binds `p`, when there is one:
the thesis' `ar(X)`. -/
def dedLevel? : XSystem S α ι → Sigma α → Option ℕ
  | [], _ => none
  | it :: rest, p =>
    if XItem.dedVar it = some p then some 0
    else match XItem.par it with
      | some _ => (dedLevel? rest p).map (· + 1)
      | none => dedLevel? rest p

/-- `ar(X)`, with `0` for a variable no constraint introduces. -/
def dedLevel (Γ : XSystem S α ι) (p : Sigma α) : ℕ := (dedLevel? Γ p).getD 0

/-! ### Reading the levels off the list -/

@[simp] theorem parLevel_nil (p : Sigma α) : parLevel ([] : XSystem S α ι) p = 0 := rfl

@[simp] theorem dedLevel_nil (p : Sigma α) : dedLevel ([] : XSystem S α ι) p = 0 := rfl

theorem parLevel?_cons_of_par_none {it : XItem S α ι} (h : XItem.par it = none)
    (Γ : XSystem S α ι) (p : Sigma α) : parLevel? (it :: Γ) p = parLevel? Γ p := by
  rw [parLevel?, h]

theorem parLevel?_cons_pub_self {τ : S.Srt} (w : α τ) (t : Val S α ι τ) (Γ : XSystem S α ι) :
    parLevel? (XItem.pub w t :: Γ) (⟨τ, w⟩ : Sigma α) = some 1 := by
  rw [parLevel?, XItem.par]
  simp

theorem parLevel?_cons_pub_of_ne {τ : S.Srt} {w : α τ} {t : Val S α ι τ} {p : Sigma α}
    (h : (⟨τ, w⟩ : Sigma α) ≠ p) (Γ : XSystem S α ι) :
    parLevel? (XItem.pub w t :: Γ) p = (parLevel? Γ p).map (· + 1) := by
  rw [parLevel?, XItem.par]
  simp [h]

theorem dedLevel?_cons_of_dedVar {it : XItem S α ι} {p : Sigma α} (h : XItem.dedVar it = some p)
    (Γ : XSystem S α ι) : dedLevel? (it :: Γ) p = some 0 := by
  rw [dedLevel?]
  simp [h]

theorem dedLevel?_cons_of_none {it : XItem S α ι} {p : Sigma α} (hd : XItem.dedVar it ≠ some p)
    (hp : XItem.par it = none) (Γ : XSystem S α ι) : dedLevel? (it :: Γ) p = dedLevel? Γ p := by
  rw [dedLevel?]
  simp [hd, hp]

theorem dedLevel?_cons_pub {τ : S.Srt} (w : α τ) (t : Val S α ι τ) {p : Sigma α}
    (Γ : XSystem S α ι) :
    dedLevel? (XItem.pub w t :: Γ) p = (dedLevel? Γ p).map (· + 1) := by
  rw [dedLevel?]
  simp [XItem.dedVar, XItem.par]

end Levels

/-! ## `maxpar`, `maxar` and the pre-order -/

section Prec

variable [DecidableEq (Sigma α)] {Γ : XSystem S α ι}

/-- `maxpar(M)`: how many parameters the frame must publish for `M` to be legal. -/
def maxpar (Γ : XSystem S α ι) {τ : S.Srt} (M : Term S α τ) : ℕ :=
  M.varFinset.sup (parLevel Γ)

/-- `maxar(M)`: the greatest arity of a second-order variable `M` mentions. -/
def maxar (Γ : XSystem S α ι) {τ : S.Srt} (M : Term S α τ) : ℕ :=
  M.varFinset.sup (dedLevel Γ)

@[simp] theorem maxpar_var {τ : S.Srt} (x : α τ) :
    maxpar Γ (Term.var x : Term S α τ) = parLevel Γ ⟨τ, x⟩ := by
  rw [maxpar, Term.varFinset_var, Finset.sup_singleton]

@[simp] theorem maxar_var {τ : S.Srt} (x : α τ) :
    maxar Γ (Term.var x : Term S α τ) = dedLevel Γ ⟨τ, x⟩ := by
  rw [maxar, Term.varFinset_var, Finset.sup_singleton]

theorem maxpar_app {τ : S.Srt} (f : S.Op) (hf : S.resSort f = τ)
    (Ms : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) :
    maxpar Γ (Term.app f hf Ms) = Finset.univ.sup fun i => maxpar Γ (Ms i) := by
  rw [maxpar, Term.varFinset_app, Finset.sup_biUnion]
  rfl

theorem maxar_app {τ : S.Srt} (f : S.Op) (hf : S.resSort f = τ)
    (Ms : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) :
    maxar Γ (Term.app f hf Ms) = Finset.univ.sup fun i => maxar Γ (Ms i) := by
  rw [maxar, Term.varFinset_app, Finset.sup_biUnion]
  rfl

/-- A variable of a term has level at most the term's. -/
theorem parLevel_le_maxpar {τ : S.Srt} {M : Term S α τ} {p : Sigma α} (hp : p ∈ M.varFinset) :
    parLevel Γ p ≤ maxpar Γ M := Finset.le_sup hp

theorem dedLevel_le_maxar {τ : S.Srt} {M : Term S α τ} {p : Sigma α} (hp : p ∈ M.varFinset) :
    dedLevel Γ p ≤ maxar Γ M := Finset.le_sup hp

/-- **Definition 4.7**: the stratification pre-order on recipes, read on the list. `M ⪯ N` when `M`
needs no more parameters than `N` and every second-order variable it mentions is one of `N`'s or has
its constraint before `N`'s last parameter. -/
def XPrec (Γ : XSystem S α ι) {τ τ' : S.Srt} (M : Term S α τ) (N : Term S α τ') : Prop :=
  maxpar Γ M ≤ maxpar Γ N ∧
    ∀ p ∈ M.varFinset, p ∈ N.varFinset ∨ dedLevel Γ p < maxpar Γ N

theorem XPrec.refl {τ : S.Srt} (M : Term S α τ) : XPrec Γ M M :=
  ⟨le_rfl, fun _ hp => Or.inl hp⟩

theorem XPrec.trans {τ₁ τ₂ τ₃ : S.Srt} {M : Term S α τ₁} {N : Term S α τ₂} {P : Term S α τ₃}
    (h : XPrec Γ M N) (h' : XPrec Γ N P) : XPrec Γ M P := by
  refine ⟨h.1.trans h'.1, fun p hp => ?_⟩
  rcases h.2 p hp with hq | hq
  · exact h'.2 p hq
  · exact Or.inr (lt_of_lt_of_le hq h'.1)

/-- A term is `⪯` any term whose variables include its own. -/
theorem xPrec_of_subset {τ τ' : S.Srt} {M : Term S α τ} {N : Term S α τ'}
    (h : M.varFinset ⊆ N.varFinset) : XPrec Γ M N :=
  ⟨Finset.sup_mono h, fun _ hp => Or.inl (h hp)⟩

end Prec

/-! ## The bridge to the positional conditions -/

section Bridge

variable [DecidableEq (Sigma α)] {Γ : XSystem S α ι} {p : Sigma α}

@[simp] theorem parLevel?_nil (p : Sigma α) : parLevel? ([] : XSystem S α ι) p = none := rfl

@[simp] theorem dedLevel?_nil (p : Sigma α) : dedLevel? ([] : XSystem S α ι) p = none := rfl

/-- A level, when there is one, counts at least the item that gives it. -/
theorem parLevel?_pos : ∀ (Γ : XSystem S α ι) (p : Sigma α) (k : ℕ),
    parLevel? Γ p = some k → 0 < k
  | [], _, _, h => by simp at h
  | it :: rest, p, k, h => by
    cases hpar : XItem.par it with
    | none =>
      rw [parLevel?_cons_of_par_none hpar] at h
      exact parLevel?_pos rest p k h
    | some q =>
      cases it with
      | pub w t =>
        rw [XItem.par, Option.some.injEq] at hpar
        subst hpar
        by_cases hq : (⟨_, w⟩ : Sigma α) = p
        · subst hq
          rw [parLevel?_cons_pub_self, Option.some.injEq] at h
          omega
        · rw [parLevel?_cons_pub_of_ne hq] at h
          cases hrest : parLevel? rest p with
          | none => rw [hrest] at h; simp at h
          | some k' =>
            rw [hrest] at h
            simp only [Option.map_some, Option.some.injEq] at h
            omega
      | _ => exact absurd hpar (by simp [XItem.par])

theorem parLevel_eq_zero_iff (Γ : XSystem S α ι) (p : Sigma α) :
    parLevel Γ p = 0 ↔ parLevel? Γ p = none := by
  rw [parLevel]
  cases h : parLevel? Γ p with
  | none => simp
  | some k =>
    have hk := parLevel?_pos Γ p k h
    simp only [Option.getD_some, Option.some_ne_none, iff_false]
    omega

theorem parLevel_cons_of_par_none {it : XItem S α ι} (h : XItem.par it = none)
    (Γ : XSystem S α ι) (p : Sigma α) : parLevel (it :: Γ) p = parLevel Γ p := by
  rw [parLevel, parLevel?_cons_of_par_none h, parLevel]

@[simp] theorem parLevel_cons_pub_self {τ : S.Srt} (w : α τ) (t : Val S α ι τ)
    (Γ : XSystem S α ι) : parLevel (XItem.pub w t :: Γ) (⟨τ, w⟩ : Sigma α) = 1 := by
  rw [parLevel, parLevel?_cons_pub_self]
  rfl

theorem parLevel_cons_pub_of_ne_none {τ : S.Srt} {w : α τ} {t : Val S α ι τ} {p : Sigma α}
    (h : (⟨τ, w⟩ : Sigma α) ≠ p) {Γ : XSystem S α ι} (hp : parLevel? Γ p = none) :
    parLevel (XItem.pub w t :: Γ) p = 0 := by
  rw [parLevel, parLevel?_cons_pub_of_ne h, hp]
  rfl

theorem parLevel_cons_pub_of_ne_some {τ : S.Srt} {w : α τ} {t : Val S α ι τ} {p : Sigma α}
    (h : (⟨τ, w⟩ : Sigma α) ≠ p) {Γ : XSystem S α ι} {k : ℕ} (hp : parLevel? Γ p = some k) :
    parLevel (XItem.pub w t :: Γ) p = parLevel Γ p + 1 := by
  rw [parLevel, parLevel?_cons_pub_of_ne h, hp, parLevel, hp]
  rfl

/-- **A variable has a level exactly when the frame publishes it.** -/
theorem parLevel_pos_iff : ∀ (Γ : XSystem S α ι) (p : Sigma α), 0 < parLevel Γ p ↔ p ∈ xPars Γ
  | [], p => by simp [parLevel]
  | it :: rest, p => by
    cases hpar : XItem.par it with
    | none =>
      rw [parLevel_cons_of_par_none hpar, xPars_cons,
        xPars_eq_empty (by simpa using hpar), Set.empty_union]
      exact parLevel_pos_iff rest p
    | some q =>
      cases it with
      | pub w t =>
        rw [XItem.par, Option.some.injEq] at hpar
        subst hpar
        by_cases hq : (⟨_, w⟩ : Sigma α) = p
        · subst hq
          rw [parLevel_cons_pub_self, xPars_cons, xPars_pub]
          simp
        · rw [xPars_cons, xPars_pub]
          have h1 := parLevel_pos_iff rest p
          cases hrest : parLevel? rest p with
          | none =>
            rw [parLevel_cons_pub_of_ne_none hq hrest]
            rw [(parLevel_eq_zero_iff rest p).mpr hrest] at h1
            simp only [lt_self_iff_false, false_iff, Set.mem_union, Set.mem_singleton_iff, not_or]
            refine ⟨fun hc => hq hc.symm, ?_⟩
            simpa using h1
          | some k =>
            have hk : 0 < k := parLevel?_pos rest p k hrest
            have h2 : parLevel rest p = k := by rw [parLevel, hrest]; rfl
            rw [parLevel_cons_pub_of_ne_some hq hrest, h2]
            rw [h2] at h1
            simp only [Set.mem_union, Set.mem_singleton_iff]
            exact ⟨fun _ => Or.inr (h1.mp hk), fun _ => by omega⟩
      | _ => exact absurd hpar (by simp [XItem.par])

/-- A level never exceeds what the frame publishes. -/
theorem parLevel_le_nPars : ∀ (Γ : XSystem S α ι) (p : Sigma α), parLevel Γ p ≤ nPars Γ
  | [], p => by simp [parLevel]
  | it :: rest, p => by
    cases hpar : XItem.par it with
    | none =>
      rw [parLevel_cons_of_par_none hpar, nPars_cons_of_par_none hpar]
      exact parLevel_le_nPars rest p
    | some q =>
      cases it with
      | pub w t =>
        rw [XItem.par, Option.some.injEq] at hpar
        subst hpar
        by_cases hq : (⟨_, w⟩ : Sigma α) = p
        · subst hq
          rw [parLevel_cons_pub_self, nPars_cons_pub]
          omega
        · rw [nPars_cons_pub]
          have h1 := parLevel_le_nPars rest p
          cases hrest : parLevel? rest p with
          | none =>
            rw [parLevel_cons_pub_of_ne_none hq hrest]
            omega
          | some k =>
            rw [parLevel_cons_pub_of_ne_some hq hrest]
            omega
      | _ => exact absurd hpar (by simp [XItem.par])

/-- What comes after a prefix does not change the level of what the prefix publishes. -/
theorem parLevel_append_of_mem : ∀ (Γ₁ Γ₂ : XSystem S α ι) (p : Sigma α), p ∈ xPars Γ₁ →
    parLevel (Γ₁ ++ Γ₂) p = parLevel Γ₁ p
  | [], _, p, h => absurd h (by simp)
  | it :: rest, Γ₂, p, h => by
    cases hpar : XItem.par it with
    | none =>
      have hrest : p ∈ xPars rest := by
        rw [xPars_cons, xPars_eq_empty (by simpa using hpar), Set.empty_union] at h
        exact h
      rw [List.cons_append, parLevel_cons_of_par_none hpar, parLevel_cons_of_par_none hpar,
        parLevel_append_of_mem rest Γ₂ p hrest]
    | some q =>
      cases it with
      | pub w t =>
        rw [XItem.par, Option.some.injEq] at hpar
        subst hpar
        by_cases hq : (⟨_, w⟩ : Sigma α) = p
        · subst hq
          rw [List.cons_append, parLevel_cons_pub_self, parLevel_cons_pub_self]
        · have hrest : p ∈ xPars rest := by
            rw [xPars_cons, xPars_pub, Set.mem_union, Set.mem_singleton_iff] at h
            rcases h with hc | hc
            · exact absurd hc.symm hq
            · exact hc
          have hpos : parLevel? rest p ≠ none := by
            intro hc
            have h2 := (parLevel_pos_iff rest p).mpr hrest
            rw [(parLevel_eq_zero_iff rest p).mpr hc] at h2
            omega
          have hpos' : parLevel? (rest ++ Γ₂) p ≠ none := by
            intro hc
            have h2 := (parLevel_pos_iff (rest ++ Γ₂) p).mpr (by
              rw [xPars_append]
              exact Or.inl hrest)
            rw [(parLevel_eq_zero_iff (rest ++ Γ₂) p).mpr hc] at h2
            omega
          obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hpos
          obtain ⟨k', hk'⟩ := Option.ne_none_iff_exists'.mp hpos'
          rw [List.cons_append, parLevel_cons_pub_of_ne_some hq hk',
            parLevel_cons_pub_of_ne_some hq hk, parLevel_append_of_mem rest Γ₂ p hrest]
      | _ => exact absurd hpar (by simp [XItem.par])

/-- And a parameter the prefix does not publish has its level beyond what the prefix publishes. -/
theorem nPars_lt_parLevel_of_not_mem : ∀ (Γ₁ Γ₂ : XSystem S α ι) (p : Sigma α), p ∉ xPars Γ₁ →
    p ∈ xPars (Γ₁ ++ Γ₂) → nPars Γ₁ < parLevel (Γ₁ ++ Γ₂) p
  | [], Γ₂, p, _, h => by
    rw [List.nil_append, nPars_nil]
    exact (parLevel_pos_iff Γ₂ p).mpr (by rwa [List.nil_append] at h)
  | it :: rest, Γ₂, p, hnot, h => by
    have hnotrest : p ∉ xPars rest := fun hc => hnot (by rw [xPars_cons]; exact Or.inr hc)
    have hmem : p ∈ xPars (rest ++ Γ₂) := by
      rw [List.cons_append, xPars_cons, Set.mem_union] at h
      rcases h with hc | hc
      · exact absurd (by rw [xPars_cons]; exact Or.inl hc : p ∈ xPars (it :: rest)) hnot
      · exact hc
    cases hpar : XItem.par it with
    | none =>
      rw [List.cons_append, parLevel_cons_of_par_none hpar, nPars_cons_of_par_none hpar]
      exact nPars_lt_parLevel_of_not_mem rest Γ₂ p hnotrest hmem
    | some q =>
      cases it with
      | pub w t =>
        rw [XItem.par, Option.some.injEq] at hpar
        subst hpar
        have hq : (⟨_, w⟩ : Sigma α) ≠ p := by
          intro hc
          exact hnot (by rw [xPars_cons, xPars_pub, hc]; exact Or.inl rfl)
        have hpos : parLevel? (rest ++ Γ₂) p ≠ none := by
          intro hc
          have h2 := (parLevel_pos_iff (rest ++ Γ₂) p).mpr hmem
          rw [(parLevel_eq_zero_iff (rest ++ Γ₂) p).mpr hc] at h2
          omega
        obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hpos
        rw [List.cons_append, parLevel_cons_pub_of_ne_some hq hk, nPars_cons_pub]
        have := nPars_lt_parLevel_of_not_mem rest Γ₂ p hnotrest hmem
        omega
      | _ => exact absurd hpar (by simp [XItem.par])

/-- **The two readings of "legal at this position" agree.** For a recipe the whole frame covers,
being covered by a prefix is `maxpar(M) ≤ k`, where `k` is the number of parameters that prefix
publishes — the thesis' `maxpar(M) ≤ ar(X)`. -/
theorem subset_xPars_iff_maxpar_le {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M : Term S α τ}
    (hM : ↑M.varFinset ⊆ xPars (Γ₁ ++ Γ₂)) :
    ↑M.varFinset ⊆ xPars Γ₁ ↔ maxpar (Γ₁ ++ Γ₂) M ≤ nPars Γ₁ := by
  constructor
  · intro h
    refine Finset.sup_le fun q hq => ?_
    rw [parLevel_append_of_mem Γ₁ Γ₂ q (h hq)]
    exact parLevel_le_nPars Γ₁ q
  · intro h q hq
    by_contra hc
    have h1 := nPars_lt_parLevel_of_not_mem Γ₁ Γ₂ q hc (hM hq)
    have h2 : parLevel (Γ₁ ++ Γ₂) q ≤ nPars Γ₁ := le_trans (parLevel_le_maxpar hq) h
    omega

end Bridge

end Procedure
