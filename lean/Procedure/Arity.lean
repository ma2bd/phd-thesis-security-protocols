import Procedure.Extended

/-!
# The arities the list carries

§4.3.2 and §4.4 are written in the arity arithmetic: `ar(X)` for a second-order variable,
`maxpar(M)` and `maxar(M)` for a recipe, and the pre-order `M ⪯ N` of Definition 4.6. In this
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

@[simp] theorem nPars_cons_pub {τ : S.Srt} (w : α τ) (Γ : XSystem S α ι) :
    nPars (XItem.pub w :: Γ) = nPars Γ + 1 := by
  simp [nPars, XItem.par]

@[simp] theorem nPars_append (Γ Δ : XSystem S α ι) : nPars (Γ ++ Δ) = nPars Γ + nPars Δ := by
  simp [nPars, List.filter_append]

/-- A block that publishes nothing counts for nothing. -/
theorem nPars_eq_zero_of_par_none {Γ : XSystem S α ι} (h : ∀ it ∈ Γ, XItem.par it = none) :
    nPars Γ = 0 := by
  simp only [nPars, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro jt hjt
  simp [h jt hjt]

/-- Substituting the values publishes no parameter and withdraws none. -/
@[simp] theorem nPars_substFo (μ : Subst S α α) (Γ : XSystem S α ι) :
    nPars (xSubstFo μ Γ) = nPars Γ := by
  simp only [nPars, xSubstFo, List.filter_map, Function.comp_def, XItem.par_substFo,
    List.length_map]

/-- Nor does substituting the recipes. -/
@[simp] theorem nPars_substSo (ρ : Subst S α α) (Γ : XSystem S α ι) :
    nPars (xSubstSo ρ Γ) = nPars Γ := by
  simp only [nPars, xSubstSo, List.filter_map, Function.comp_def, XItem.par_substSo,
    List.length_map]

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

theorem parLevel?_cons_pub_self {τ : S.Srt} (w : α τ) (Γ : XSystem S α ι) :
    parLevel? (XItem.pub w :: Γ) (⟨τ, w⟩ : Sigma α) = some 1 := by
  rw [parLevel?, XItem.par]
  simp

theorem parLevel?_cons_pub_of_ne {τ : S.Srt} {w : α τ} {p : Sigma α}
    (h : (⟨τ, w⟩ : Sigma α) ≠ p) (Γ : XSystem S α ι) :
    parLevel? (XItem.pub w :: Γ) p = (parLevel? Γ p).map (· + 1) := by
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

theorem dedLevel?_cons_pub {τ : S.Srt} (w : α τ) {p : Sigma α}
    (Γ : XSystem S α ι) :
    dedLevel? (XItem.pub w :: Γ) p = (dedLevel? Γ p).map (· + 1) := by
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

/-- **Definition 4.6**: the stratification pre-order on recipes, read on the list. `M ⪯ N` when `M`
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

/-! ## What the pre-order keeps out of a derivation -/

section PrecDed

variable [Kinds S] [DecidableEq (Sigma α)] {Γ : XSystem S α ι}

/-- **A derivation stays below the recipe it builds**: a recipe is built from the recipes of the
facts it reads, so every one of those is bounded by `maxpar` of the result, and a fact whose recipe
reaches a parameter beyond that bound is out of the derivation's reach. Stated as a restriction of
the fact set, which is the form `Discard`'s `N ⪯ M` is spent in: the rules the step may use are the
ones whose recipes `maxpar` does not place above the one it removes. -/
theorem XDed.restrict_maxpar {F : Set (XFact S α ι)} {k : ℕ} :
    ∀ {τ : S.Srt} {N : Term S α τ} {t : Val S α ι τ}, XDed F N t → maxpar Γ N ≤ k →
      XDed {G ∈ F | maxpar Γ G.2.1 ≤ k} N t := by
  intro τ N t h
  induction h with
  | fact hmem => exact fun hk => .fact ⟨hmem, hk⟩
  | app hf hpub Ms ts _ ih =>
    intro hk
    refine .app hf hpub Ms ts fun i => ih i (le_trans ?_ hk)
    rw [maxpar_app]
    exact Finset.le_sup (f := fun i => maxpar Γ (Ms i)) (Finset.mem_univ i)

end PrecDed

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
      | pub w =>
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

@[simp] theorem parLevel_cons_pub_self {τ : S.Srt} (w : α τ)
    (Γ : XSystem S α ι) : parLevel (XItem.pub w :: Γ) (⟨τ, w⟩ : Sigma α) = 1 := by
  rw [parLevel, parLevel?_cons_pub_self]
  rfl

theorem parLevel_cons_pub_of_ne_none {τ : S.Srt} {w : α τ} {p : Sigma α}
    (h : (⟨τ, w⟩ : Sigma α) ≠ p) {Γ : XSystem S α ι} (hp : parLevel? Γ p = none) :
    parLevel (XItem.pub w :: Γ) p = 0 := by
  rw [parLevel, parLevel?_cons_pub_of_ne h, hp]
  rfl

theorem parLevel_cons_pub_of_ne_some {τ : S.Srt} {w : α τ} {p : Sigma α}
    (h : (⟨τ, w⟩ : Sigma α) ≠ p) {Γ : XSystem S α ι} {k : ℕ} (hp : parLevel? Γ p = some k) :
    parLevel (XItem.pub w :: Γ) p = parLevel Γ p + 1 := by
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
      | pub w =>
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
      | pub w =>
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
      | pub w =>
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
      | pub w =>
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

/-! ### The arity of a constraint -/

section Ar

variable [DecidableEq (Sigma α)]

theorem dedLevel_cons_of_dedVar {it : XItem S α ι} {p : Sigma α} (h : XItem.dedVar it = some p)
    (Γ : XSystem S α ι) : dedLevel (it :: Γ) p = 0 := by
  rw [dedLevel, dedLevel?_cons_of_dedVar h]
  rfl

theorem dedLevel_cons_of_none {it : XItem S α ι} {p : Sigma α} (hd : XItem.dedVar it ≠ some p)
    (hp : XItem.par it = none) (Γ : XSystem S α ι) : dedLevel (it :: Γ) p = dedLevel Γ p := by
  rw [dedLevel, dedLevel?_cons_of_none hd hp, dedLevel]

theorem dedLevel_cons_pub_of_some {τ : S.Srt} (w : α τ) {p : Sigma α}
    {Γ : XSystem S α ι} {k : ℕ} (h : dedLevel? Γ p = some k) :
    dedLevel (XItem.pub w :: Γ) p = dedLevel Γ p + 1 := by
  rw [dedLevel, dedLevel?_cons_pub, h, dedLevel, h]
  rfl

/-- A constraint's variable has an arity. -/
theorem dedLevel?_isSome_of_mem : ∀ (Γ : XSystem S α ι) (p : Sigma α), p ∈ xDed Γ →
    ∃ k : ℕ, dedLevel? Γ p = some k
  | [], p, h => absurd h (by simp [xDed])
  | it :: rest, p, h => by
    by_cases hd : XItem.dedVar it = some p
    · exact ⟨0, dedLevel?_cons_of_dedVar hd rest⟩
    have hrest : p ∈ xDed rest := by
      rw [xDed, Set.mem_ofPred_eq, List.map_cons, List.mem_cons] at h
      rcases h with hc | hc
      · exact absurd hc.symm hd
      · exact hc
    obtain ⟨k, hk⟩ := dedLevel?_isSome_of_mem rest p hrest
    cases hpar : XItem.par it with
    | none => exact ⟨k, by rw [dedLevel?_cons_of_none hd hpar, hk]⟩
    | some q =>
      cases it with
      | pub w => exact ⟨k + 1, by rw [dedLevel?_cons_pub, hk]; rfl⟩
      | _ => exact absurd hpar (by simp [XItem.par])

/-- **`ar(X)` is the number of parameters published before `X`'s constraint.** -/
theorem dedLevel_eq_nPars : ∀ (Γ₁ : XSystem S α ι) {Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ}
    {t : Val S α ι τ}, (∀ (υ : S.Srt) (Y : α υ) (u : Val S α ι υ), XItem.ded Y u ∈ Γ₁ →
      (⟨υ, Y⟩ : Sigma α) ≠ ⟨τ, X⟩) →
    dedLevel (Γ₁ ++ XItem.ded X t :: Γ₂) (⟨τ, X⟩ : Sigma α) = nPars Γ₁
  | [], Γ₂, τ, X, t, _ => by
    rw [List.nil_append, dedLevel_cons_of_dedVar rfl, nPars_nil]
  | it :: rest, Γ₂, τ, X, t, h => by
    have hrest : ∀ (υ : S.Srt) (Y : α υ) (u : Val S α ι υ), XItem.ded Y u ∈ rest →
        (⟨υ, Y⟩ : Sigma α) ≠ ⟨τ, X⟩ :=
      fun υ Y u hmem => h υ Y u (List.mem_cons_of_mem _ hmem)
    have hd : XItem.dedVar it ≠ some (⟨τ, X⟩ : Sigma α) := by
      cases it with
      | ded Y u =>
        intro hc
        rw [XItem.dedVar, Option.some.injEq] at hc
        exact h _ Y u (List.mem_cons_self ..) hc
      | _ => simp [XItem.dedVar]
    cases hpar : XItem.par it with
    | none =>
      rw [List.cons_append, dedLevel_cons_of_none hd hpar, nPars_cons_of_par_none hpar,
        dedLevel_eq_nPars rest hrest]
    | some q =>
      cases it with
      | pub w =>
        obtain ⟨k, hk⟩ := dedLevel?_isSome_of_mem (rest ++ XItem.ded X t :: Γ₂) ⟨τ, X⟩
          (List.mem_map.mpr ⟨XItem.ded X t,
            List.mem_append_right _ (List.mem_cons_self ..), rfl⟩)
        rw [List.cons_append, dedLevel_cons_pub_of_some w hk, nPars_cons_pub,
          dedLevel_eq_nPars rest hrest]
      | _ => exact absurd hpar (by simp [XItem.par])

end Ar

/-! ## Lemma 4.17: what the pre-order survives -/

section Ordering

variable [DecidableEq (Sigma α)] {Γ : XSystem S α ι} {σ : Subst S α α}

/-- **A substituted term needs the parameters its variables' images need.** -/
theorem maxpar_subst : ∀ {τ : S.Srt} (M : Term S α τ),
    maxpar Γ (M.subst σ) = M.varFinset.sup fun p => maxpar Γ (σ p.1 p.2)
  | _, .var x => by rw [Term.subst_var, Term.varFinset_var, Finset.sup_singleton]
  | _, .app f hf Ms => by
    rw [Term.subst_app, maxpar_app, Term.varFinset_app, Finset.sup_biUnion]
    exact Finset.sup_congr rfl fun i _ => maxpar_subst (Ms i)

/-- The same for the arities of the second-order variables. -/
theorem maxar_subst : ∀ {τ : S.Srt} (M : Term S α τ),
    maxar Γ (M.subst σ) = M.varFinset.sup fun p => maxar Γ (σ p.1 p.2)
  | _, .var x => by rw [Term.subst_var, Term.varFinset_var, Finset.sup_singleton]
  | _, .app f hf Ms => by
    rw [Term.subst_app, maxar_app, Term.varFinset_app, Finset.sup_biUnion]
    exact Finset.sup_congr rfl fun i _ => maxar_subst (Ms i)

/-- Comparing two substitutions variable by variable compares the terms they build. -/
theorem maxpar_subst_le_subst {σ₁ σ₂ : Subst S α α} {τ : S.Srt} {M : Term S α τ}
    (h : ∀ p ∈ M.varFinset, maxpar Γ (σ₁ p.1 p.2) ≤ maxpar Γ (σ₂ p.1 p.2)) :
    maxpar Γ (M.subst σ₁) ≤ maxpar Γ (M.subst σ₂) := by
  rw [maxpar_subst, maxpar_subst]
  refine Finset.sup_le fun p hp => le_trans (h p hp) ?_
  exact Finset.le_sup (f := fun q => maxpar Γ (σ₂ q.1 q.2)) hp

/-- A substitution that leaves the parameters alone can only add parameters. -/
theorem maxpar_le_maxpar_subst (hpars : ∀ p ∈ xPars Γ, σ p.1 p.2 = Term.var p.2) {τ : S.Srt}
    (M : Term S α τ) : maxpar Γ M ≤ maxpar Γ (M.subst σ) := by
  rw [maxpar_subst, maxpar]
  refine Finset.sup_le fun p hp => ?_
  by_cases hmem : p ∈ xPars Γ
  · have h1 : maxpar Γ (σ p.1 p.2) = parLevel Γ p := by rw [hpars p hmem, maxpar_var]
    have h2 : maxpar Γ (σ p.1 p.2) ≤ M.varFinset.sup fun q => maxpar Γ (σ q.1 q.2) :=
      Finset.le_sup (f := fun q => maxpar Γ (σ q.1 q.2)) hp
    omega
  · have h1 : parLevel Γ p = 0 := by
      by_contra hc
      exact hmem ((parLevel_pos_iff Γ p).mp (by omega))
    rw [h1]
    exact Nat.zero_le _

/-- A subterm needs no more parameters than the term it sits in. -/
theorem maxpar_le_of_mem_subterms {τ : S.Srt} {t : Term S α τ}
    {q : (υ : S.Srt) × Term S α υ} (hq : q ∈ t.subterms) : maxpar Γ q.2 ≤ maxpar Γ t :=
  Finset.sup_mono (Term.varFinset_subset_of_mem_subterms hq)

/-- **Lemma 4.17(2)**: the pre-order survives a public context, which here is an application. -/
theorem XPrec.app {τ : S.Srt} {f : S.Op} (hf : S.resSort f = τ)
    {Ms Ns : (i : Fin (S.arity f)) → Term S α (S.argSort f i)}
    (h : ∀ i, XPrec Γ (Ms i) (Ns i)) :
    XPrec Γ (Term.app f hf Ms) (Term.app f hf Ns) := by
  refine ⟨?_, fun p hp => ?_⟩
  · rw [maxpar_app, maxpar_app]
    exact Finset.sup_mono_fun fun i _ => (h i).1
  · rw [Term.varFinset_app, Finset.mem_biUnion] at hp
    obtain ⟨i, -, hp⟩ := hp
    rcases (h i).2 p hp with hq | hq
    · refine Or.inl ?_
      rw [Term.varFinset_app, Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ i, hq⟩
    · refine Or.inr ?_
      have h1 : maxpar Γ (Ns i) ≤ Finset.univ.sup fun j => maxpar Γ (Ns j) :=
        Finset.le_sup (f := fun j => maxpar Γ (Ns j)) (Finset.mem_univ i)
      rw [maxpar_app]
      omega

/-- **Lemma 4.17(3)**: and a well-formed substitution — one that leaves the parameters alone and
gives every *second-order* variable a recipe legal at that variable's own arity. A parameter needs
no clause of its own: its image being itself, the first half of `M₁ ⪯ M₂` already bounds the
parameters `M₁` names by what `M₂` asks for. The thesis states the condition for every variable of
`M₁`, which for a parameter would read `parlevel(w) ≤ 0` (finding 46 of `PLAN-CH4.md`). -/
theorem XPrec.subst {τ₁ τ₂ : S.Srt} {M₁ : Term S α τ₁} {M₂ : Term S α τ₂} (h : XPrec Γ M₁ M₂)
    (hpars : ∀ p ∈ xPars Γ, σ p.1 p.2 = Term.var p.2)
    (hlevel : ∀ p ∈ M₁.varFinset, p ∉ xPars Γ → maxpar Γ (σ p.1 p.2) ≤ dedLevel Γ p)
    (harity : ∀ p ∈ M₁.varFinset, p ∉ xPars Γ → maxar Γ (σ p.1 p.2) ≤ dedLevel Γ p) :
    XPrec Γ (M₁.subst σ) (M₂.subst σ) := by
  classical
  have hM₂ : maxpar Γ M₂ ≤ maxpar Γ (M₂.subst σ) := maxpar_le_maxpar_subst hpars M₂
  refine ⟨?_, fun q hq => ?_⟩
  · rw [maxpar_subst]
    refine Finset.sup_le fun p hp => ?_
    rcases h.2 p hp with hmem | hlt
    · rw [maxpar_subst]
      exact Finset.le_sup (f := fun q => maxpar Γ (σ q.1 q.2)) hmem
    · by_cases hppar : p ∈ xPars Γ
      · have h1 : parLevel Γ (⟨p.1, p.2⟩ : Sigma α) ≤ maxpar Γ M₁ := parLevel_le_maxpar hp
        have h2 := h.1
        rw [hpars p hppar, maxpar_var]
        omega
      · exact le_trans (le_trans (hlevel p hp hppar) (Nat.le_of_lt hlt)) hM₂
  · -- a variable of the substituted term comes from one of the variables
    rw [Term.varFinset_subst, Finset.mem_biUnion] at hq
    obtain ⟨p, hp, hq⟩ := hq
    rcases h.2 p hp with hmem | hlt
    · refine Or.inl ?_
      rw [Term.varFinset_subst, Finset.mem_biUnion]
      exact ⟨p, hmem, hq⟩
    · refine Or.inr ?_
      by_cases hppar : p ∈ xPars Γ
      · rw [hpars p hppar, Term.varFinset_var, Finset.mem_singleton] at hq
        subst hq
        have hlt' : dedLevel Γ (⟨p.1, p.2⟩ : Sigma α) < maxpar Γ M₂ := hlt
        omega
      · have h1 : dedLevel Γ q ≤ maxar Γ (σ p.1 p.2) := dedLevel_le_maxar hq
        have h2 : maxar Γ (σ p.1 p.2) ≤ dedLevel Γ p := harity p hp hppar
        omega

/-- **Lemma 4.17(4)(i)**: what `X ⪯ M` says. -/
theorem xPrec_var_iff {τ : S.Srt} {x : α τ} {τ' : S.Srt} {M : Term S α τ'} :
    XPrec Γ (Term.var x) M ↔
      ((⟨τ, x⟩ : Sigma α) ∈ M.varFinset ∨ dedLevel Γ ⟨τ, x⟩ < maxpar Γ M) ∧
        parLevel Γ ⟨τ, x⟩ ≤ maxpar Γ M := by
  constructor
  · intro h
    exact ⟨h.2 ⟨τ, x⟩ (by simp), by rw [← maxpar_var (Γ := Γ) x]; exact h.1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [maxpar_var]; exact h2, fun p hp => ?_⟩
    rw [Term.varFinset_var, Finset.mem_singleton] at hp
    subst hp
    exact h1

end Ordering

end Procedure
