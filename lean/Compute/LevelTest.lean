import Compute.NarrTest
import Compute.Deduce
import Procedure.ParFree

/-!
# The third component of §4.5's measure, computed

`ℓ(Σ) = ∑_{t ∈ Secr(Σ)} ℓ(Σ,t)` (procedure.tex:6089–6130): the secrets of a system are the closed
reduced subterms of the rules' right-hand sides and the strict subterms of a rule's value that no
constraint below the rule asks for and no recipe below the rule derives, and the level of a term is
the least `k` some recipe `N` derives it at from `Φ^𝒩, 𝒞` with `maxar(N) < k` and `maxpar(N) ≤ k`,
`k₀ + 1` when none does (`xSecrSet`, `xLevel`, `xLevelSum`). The decision needs the number: the
`Context-1` case of `lem:term_princ` asks its two further readings only when the first three
components have not moved across the phase, and on `examples/decrypt.txt` it is this one that
drops — `n1` was a secret and the rule `dec(w0,w1) ▷ n1` makes it visible.

Everything here is finite and decidable. The recipes `deduce` lists for a value from a list of facts
are **all** of them (`deduce_complete`), so a level is a minimum over that list and the two
quantifiers over recipes in the secrets' clauses are finite checks; the facts of `Φ^𝒩, 𝒞` are a
list (`factListNorm`), a value being in `st(𝒩) ∪ 𝓕[∅]↓_R` a test (`normBasedTest`); and the
candidate secrets are the subterms the lists give. The subterm property's test lives here as well,
being the same vocabulary.
-/

namespace Compute

open Preliminaires Specification Procedure

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## The subterm property, decided

The chapter assumes it of `ℛ` (Definition 2.2); a tool can check it, each right-hand side being
either a node of the left-hand side's dag other than the root, or closed and irreducible. -/

section SubtermLemmas

/-- **A node of the dag other than the root is a proper subterm.** -/
theorem isProperSubterm_of_mem_subterms {τ : S.Srt} {a : Term S α τ} :
    ∀ {τ' : S.Srt} {b : Term S α τ'}, (⟨τ, a⟩ : STerm S α) ∈ b.subterms →
      (⟨τ, a⟩ : STerm S α) ≠ ⟨τ', b⟩ → IsProperSubterm a b
  | _, .var x, h, hne => by
    rw [Term.subterms_var, Set.mem_singleton_iff] at h
    exact absurd h hne
  | _, .app f hf ts, h, hne => by
    rw [Term.subterms_app, Set.mem_insert_iff] at h
    rcases h with h | h
    · exact absurd h hne
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      by_cases heq : (⟨τ, a⟩ : STerm S α) = ⟨_, ts i⟩
      · obtain ⟨rfl, h₂⟩ := Sigma.mk.inj_iff.mp heq
        rw [heq_iff_eq] at h₂
        subst h₂
        exact IsProperSubterm.direct hf ts i
      · exact IsProperSubterm.nested hf ts i (isProperSubterm_of_mem_subterms hi heq)

end SubtermLemmas

section Ground

variable [DecidableEq (Sigma α)]

/-- **A term without variables is closed**: no substitution moves it. -/
theorem isGround_of_varFinset_eq_empty : ∀ {τ : S.Srt} {t : Term S α τ}, t.varFinset = ∅ →
    IsGround t
  | _, .var x, h => by
    rw [Term.varFinset_var] at h
    exact absurd h (Finset.singleton_ne_empty _)
  | _, .app f hf ts, h => by
    intro σ
    rw [Term.subst_app]
    congr 1
    funext i
    refine isGround_of_varFinset_eq_empty ?_ σ
    rw [Term.varFinset_app] at h
    have hsub := Finset.subset_biUnion_of_mem (s := Finset.univ) (fun j => (ts j).varFinset)
      (Finset.mem_univ i)
    rw [h] at hsub
    exact Finset.subset_empty.mp hsub

end Ground

section PubRhsTest

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Op]
  [DecidableEq (Sigma α)]

/-- **Whether every closed right-hand side is a public term** (`PubRhs`): the hypothesis under which
the rule a `Context-1` step adds is discardable at the phase's end (`PLAN-CH4.md`, finding 164). -/
def pubRhsTest (R : RuleList S α) : Bool :=
  R.all fun p => !decide (p.rhs.varFinset = ∅) || decide (PubTerm p.rhs)

theorem pubRhs_of_test {R : RuleList S α} (h : pubRhsTest R = true) : PubRhs R.toRules := by
  intro p hp hcl
  have h := List.all_eq_true.mp h p (RuleList.mem_toRules.mp hp)
  rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h
  exact h.resolve_left (not_not.mpr hcl)

end PubRhsTest

section SubtermTest

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)]

/-- Whether `a` is a proper subterm of `b`. -/
def properSubtermTest {τ τ' : S.Srt} (a : Term S α τ) (b : Term S α τ') : Bool :=
  decide ((⟨τ, a⟩ : STerm S α) ∈ Term.subtermsFinset b ∧ (⟨τ, a⟩ : STerm S α) ≠ ⟨τ', b⟩)

/-- **Whether the rules have the subterm property**, each right-hand side a proper subterm of its
left-hand side or closed and irreducible — the latter by the oracle `step?`, which is complete for
irreducibility (`step?_eq_none`). -/
def subtermPropertyTest (R : RuleList S α) : Bool :=
  R.all fun p => properSubtermTest p.rhs p.lhs ||
    (decide (p.rhs.varFinset = ∅) && (step? R p.rhs).isNone)

theorem subtermProperty_of_test {R : RuleList S α} (h : subtermPropertyTest R = true) :
    SubtermProperty R.toRules := by
  intro p hp
  have h := List.all_eq_true.mp h p (RuleList.mem_toRules.mp hp)
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [properSubtermTest, decide_eq_true_eq] at h
    exact Or.inl (isProperSubterm_of_mem_subterms (Term.mem_subtermsFinset.mp h.1) h.2)
  · rw [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
    exact Or.inr ⟨isGround_of_varFinset_eq_empty h.1, step?_eq_none h.2⟩

end SubtermTest

/-- **A proper subterm is not the term**, its size being smaller. -/
theorem ne_of_isProperSubterm {τ τ' : S.Srt} {a : Term S α τ} {b : Term S α τ'}
    (h : IsProperSubterm a b) : (⟨τ, a⟩ : STerm S α) ≠ ⟨τ', b⟩ := by
  intro heq
  obtain ⟨rfl, hab⟩ := Sigma.mk.inj_iff.mp heq
  rw [heq_iff_eq] at hab
  subst hab
  exact absurd (Term.size_lt_of_isProperSubterm h) (lt_irrefl _)

/-- **The test decides the relation.** -/
theorem properSubtermTest_iff [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)]
    {τ τ' : S.Srt} {a : Term S α τ} {b : Term S α τ'} :
    properSubtermTest a b = true ↔ IsProperSubterm a b := by
  rw [properSubtermTest, decide_eq_true_eq, Term.mem_subtermsFinset]
  exact ⟨fun h => isProperSubterm_of_mem_subterms h.1 h.2,
    fun h => ⟨mem_subterms_of_subOrSelf (SubOrSelf.proper h), ne_of_isProperSubterm h⟩⟩

/-! ## The facts of `Φ^𝒩, 𝒞`, as a list -/

section NormFacts

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Inhabited ι]
  [Subsingleton ι]

/-- **Whether a value is one `Φ^𝒩` keeps**: under a normality condition, or closed and reduced. -/
def normBasedTest (R₀ : RuleList S α) (Γ : XSystem S α ι) {τ : S.Srt} (t : Val S α ι τ) :
    Bool :=
  decide ((⟨τ, t default⟩ : STerm S α) ∈ normSubList Γ default) ||
    (decide ((t default).varFinset = ∅) && (step? R₀ (t default)).isNone)

theorem normBasedTest_iff {R₀ : RuleList S α} {Γ : XSystem S α ι} {τ : S.Srt}
    {t : Val S α ι τ} : normBasedTest R₀ Γ t = true ↔ XNormBased R₀.toRules Γ t := by
  rw [normBasedTest, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_eq,
    Option.isNone_iff_eq_none, mem_normSubList_iff, XNormBased]
  refine or_congr ⟨fun h p hp i => ?_, fun h => ?_⟩ (and_congr ⟨fun h i => ?_, fun h => h default⟩
    ⟨fun h i => ?_, fun h => ?_⟩)
  · rw [Set.mem_singleton_iff] at hp
    subst hp
    change (⟨τ, t i⟩ : STerm S α) ∈ termSubs (xNormVals Γ)
    rw [val_apply_eq t i default]
    obtain ⟨p', hp', hq⟩ := Set.mem_iUnion₂.mp h
    exact ⟨p', hp', default, hq⟩
  · obtain ⟨p', hp', i, hq⟩ := h ⟨τ, t⟩ rfl default
    rw [val_apply_eq (p'.2) i default] at hq
    exact Set.mem_biUnion hp' hq
  · rw [val_apply_eq t i default]
    exact h
  · rw [val_apply_eq t i default]
    exact step?_eq_none h
  · cases hs : step? R₀ (t default) with
    | none => rfl
    | some u => exact absurd (step?_sound hs) (h default u)

/-- The fact an item of `Φ^𝒩, 𝒞` offers. -/
def normFact? (R₀ : RuleList S α) (Γ : XSystem S α ι) : XItem S α ι → Option (XFact S α ι)
  | .ded (τ := τ) X t => some ⟨τ, Term.var X, t⟩
  | .know (τ := τ) M t => if normBasedTest R₀ Γ t then some ⟨τ, M, t⟩ else none
  | _ => none

/-- **`Φ^𝒩, 𝒞` as a list of facts**: `xFactsNorm`'s twin. -/
def factListNorm (R₀ : RuleList S α) (Γ : XSystem S α ι) : List (XFact S α ι) :=
  Γ.filterMap (normFact? R₀ Γ)

theorem mem_factListNorm_iff {R₀ : RuleList S α} {Γ : XSystem S α ι} {F : XFact S α ι} :
    F ∈ factListNorm R₀ Γ ↔ F ∈ xFactsNorm R₀.toRules Γ := by
  rw [factListNorm, List.mem_filterMap]
  constructor
  · rintro ⟨it, hit, hF⟩
    cases it with
    | ded X t =>
      rw [normFact?, Option.some.injEq] at hF
      subst hF
      exact Or.inl ⟨X, rfl, hit⟩
    | know M t =>
      rw [normFact?] at hF
      split at hF
      case isFalse => exact absurd hF (by simp)
      case isTrue hnb =>
        rw [Option.some.injEq] at hF
        subst hF
        exact Or.inr ⟨hit, normBasedTest_iff.mp hnb⟩
    | _ => exact absurd hF (by simp [normFact?])
  · rintro (⟨X, hM, hit⟩ | ⟨hrule, hnb⟩)
    · refine ⟨XItem.ded X F.2.2, hit, ?_⟩
      obtain ⟨τ, M, t⟩ := F
      dsimp only at hM X hit ⊢
      rw [hM]
      rfl
    · refine ⟨XItem.know F.2.1 F.2.2, hrule, ?_⟩
      obtain ⟨τ, M, t⟩ := F
      rw [normFact?]
      split
      case isTrue => rfl
      case isFalse hc => exact absurd (normBasedTest_iff.mpr hnb) hc

theorem setOf_mem_factListNorm (R₀ : RuleList S α) (Γ : XSystem S α ι) :
    {G : XFact S α ι | G ∈ factListNorm R₀ Γ} = xFactsNorm R₀.toRules Γ :=
  Set.ext fun _ => mem_factListNorm_iff

end NormFacts

/-! ## The levels -/

section Levels

/-- **The least of a list of levels, or the fallback**: `foldr min`, with its three readings. -/
theorem foldr_min_le_init (l : List ℕ) (a : ℕ) : l.foldr min a ≤ a := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih => exact le_trans (min_le_right _ _) ih

theorem foldr_min_le_mem {l : List ℕ} {x : ℕ} (h : x ∈ l) (a : ℕ) : l.foldr min a ≤ x := by
  induction l with
  | nil => exact absurd h (by simp)
  | cons y l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih h)

theorem foldr_min_eq_init_or_mem (l : List ℕ) (a : ℕ) :
    l.foldr min a = a ∨ l.foldr min a ∈ l := by
  induction l with
  | nil => exact Or.inl rfl
  | cons x l ih =>
    rcases min_choice x (l.foldr min a) with h | h
    · exact Or.inr (by rw [List.foldr_cons, h]; exact List.mem_cons_self ..)
    · rw [List.foldr_cons, h]
      exact ih.imp id (List.mem_cons_of_mem x)

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fintype ι] [Inhabited ι] [Subsingleton ι]

/-- **The level a recipe makes a term visible at**: `max (maxar N + 1) (maxpar N)`, the least `k`
with `maxar N < k` and `maxpar N ≤ k`. -/
def recipeLevel (Γ : XSystem S α ι) {τ : S.Srt} (N : Term S α τ) : ℕ :=
  max (maxar Γ N + 1) (maxpar Γ N)

/-- **The level of a term**, `xLevel`'s twin: the least level over the recipes `deduce` lists,
`k₀ + 1` when it lists none. -/
def levelTest (R₀ : RuleList S α) (Γ : XSystem S α ι) (q : STerm S α) : ℕ :=
  ((deduce (factListNorm R₀ Γ) (fun _ : ι => q.2)).map (recipeLevel Γ)).foldr min (nPars Γ + 1)

theorem levelTest_eq (R₀ : RuleList S α) (Γ : XSystem S α ι) (q : STerm S α) :
    levelTest R₀ Γ q = xLevel R₀.toRules Γ q := by
  have hded : ∀ N : Term S α q.1, XDed (xFactsNorm R₀.toRules Γ) N (fun _ => q.2) ↔
      N ∈ deduce (factListNorm R₀ Γ) (fun _ : ι => q.2) := by
    intro N
    rw [← setOf_mem_factListNorm]
    exact ⟨deduce_complete, deduce_sound⟩
  refine le_antisymm (le_csInf ⟨_, Or.inr rfl⟩ fun b hb => ?_) ?_
  · rcases hb with ⟨N, hN, har, hpar⟩ | hb
    · refine le_trans (foldr_min_le_mem (List.mem_map_of_mem ((hded N).mp hN)) _) ?_
      exact max_le har hpar
    · rw [Set.mem_singleton_iff] at hb
      rw [hb]
      exact foldr_min_le_init _ _
  · rcases foldr_min_eq_init_or_mem ((deduce (factListNorm R₀ Γ) (fun _ : ι => q.2)).map
        (recipeLevel Γ)) (nPars Γ + 1) with h | h
    · rw [levelTest, h]
      exact Nat.sInf_le (Or.inr rfl)
    · obtain ⟨N, hN, hval⟩ := List.mem_map.mp h
      rw [levelTest, ← hval]
      exact Nat.sInf_le (Or.inl ⟨N, (hded N).mpr hN,
        lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _), le_max_right _ _⟩)

end Levels

/-! ## The secrets -/

section ClosedSub

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)]

/-- **The closed reduced subterms of the rules' right-hand sides**: `xRulesClosedSub`'s twin. -/
def closedSubList (R₀ : RuleList S α) : List (STerm S α) :=
  (R₀.flatMap fun p => Term.subtermsList p.rhs).filter (closedRedTest R₀)

theorem mem_closedSubList_iff {R₀ : RuleList S α} {q : STerm S α} :
    q ∈ closedSubList R₀ ↔ q ∈ xRulesClosedSub R₀.toRules := by
  rw [closedSubList, List.mem_filter, List.mem_flatMap, closedRedTest_iff]
  refine and_congr ⟨fun ⟨p, hp, hq⟩ => ⟨p, RuleList.mem_toRules.mpr hp, ?_⟩,
    fun ⟨p, hp, hq⟩ => ⟨p, RuleList.mem_toRules.mp hp, ?_⟩⟩ Iff.rfl
  · exact Term.mem_subtermsList.mp hq
  · exact Term.mem_subtermsList.mpr hq

end ClosedSub

section Secrets

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fintype ι] [Inhabited ι] [Subsingleton ι]

/-- **The secrets one rule's value carries**: its strict subterms that no constraint below the
rule asks for and no recipe below the rule derives — when the value is one `Φ^𝒩` keeps. -/
def ruleSecrets (R₀ : RuleList S α) (Γ : XSystem S α ι) {τ₀ : S.Srt} (M₀ : Term S α τ₀)
    (t₀ : Val S α ι τ₀) : List (STerm S α) :=
  if normBasedTest R₀ Γ t₀ then
    (Term.subtermsList (t₀ default)).filter fun q =>
      properSubtermTest q.2 (t₀ default) &&
      Γ.all (fun it =>
        match it with
        | .ded X s => !(decide (XPrec Γ (Term.var X) M₀) && properSubtermTest q.2 (s default))
        | _ => true) &&
      (deduce (factListNorm R₀ Γ) (fun _ : ι => q.2)).all fun N => !decide (XPrec Γ N M₀)
  else []

/-- **The secrets of a system, as a list.** -/
def secrList (R₀ : RuleList S α) (Γ : XSystem S α ι) : List (STerm S α) :=
  closedSubList R₀ ++ Γ.flatMap fun it =>
    match it with
    | .know M₀ t₀ => ruleSecrets R₀ Γ M₀ t₀
    | _ => []

/-- **And as a finite set**, `xSecrSet`'s twin. -/
def secrFinset (R₀ : RuleList S α) (Γ : XSystem S α ι) : Finset (STerm S α) :=
  (secrList R₀ Γ).toFinset

theorem mem_ruleSecrets_iff {R₀ : RuleList S α} {Γ : XSystem S α ι} {τ₀ : S.Srt}
    {M₀ : Term S α τ₀} {t₀ : Val S α ι τ₀} {q : STerm S α} :
    q ∈ ruleSecrets R₀ Γ M₀ t₀ ↔
      XNormBased R₀.toRules Γ t₀ ∧ (∃ i : ι, IsProperSubterm q.2 (t₀ i)) ∧
      (∀ (υ : S.Srt) (X : α υ) (s : Val S α ι υ), XItem.ded X s ∈ Γ →
        XPrec Γ (Term.var X : Term S α υ) M₀ → ∀ i : ι, ¬ IsProperSubterm q.2 (s i)) ∧
      ∀ N : Term S α q.1, XPrec Γ N M₀ → ¬ XDed (xFactsNorm R₀.toRules Γ) N (fun _ => q.2) := by
  rw [ruleSecrets]
  split
  case isFalse hnb =>
    simp only [List.not_mem_nil, false_iff, not_and]
    exact fun hc => absurd (normBasedTest_iff.mpr hc) hnb
  case isTrue hnb =>
    rw [List.mem_filter, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
    constructor
    · rintro ⟨-, ⟨hsub, hded⟩, hrec⟩
      refine ⟨normBasedTest_iff.mp hnb, ⟨default, properSubtermTest_iff.mp hsub⟩, ?_, ?_⟩
      · intro υ X s hit hprec i hc
        have h := hded (XItem.ded X s) hit
        rw [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
        rcases h with h | h
        · exact h hprec
        · rw [val_apply_eq s default i] at h
          exact absurd (properSubtermTest_iff.mpr hc) (by rw [h]; simp)
      · intro N hprec hc
        rw [← setOf_mem_factListNorm] at hc
        have h := hrec N (deduce_complete hc)
        rw [Bool.not_eq_true', decide_eq_false_iff_not] at h
        exact h hprec
    · rintro ⟨-, ⟨i, hsub⟩, hded, hrec⟩
      rw [val_apply_eq t₀ i default] at hsub
      refine ⟨Term.mem_subtermsList.mpr (mem_subterms_of_subOrSelf (SubOrSelf.proper hsub)),
        ⟨properSubtermTest_iff.mpr hsub, fun it hit => ?_⟩, fun N hN => ?_⟩
      · cases it with
        | ded X s =>
          rw [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
          by_cases hprec : XPrec Γ (Term.var X) M₀
          · exact Or.inr (Bool.eq_false_iff.mpr fun hc =>
              hded _ X s hit hprec default (properSubtermTest_iff.mp hc))
          · exact Or.inl hprec
        | _ => rfl
      · rw [Bool.not_eq_true', decide_eq_false_iff_not]
        intro hprec
        refine hrec N hprec ?_
        rw [← setOf_mem_factListNorm]
        exact deduce_sound hN

theorem coe_secrFinset (R₀ : RuleList S α) (Γ : XSystem S α ι) :
    (secrFinset R₀ Γ : Set (STerm S α)) = xSecrSet R₀.toRules Γ := by
  ext q
  rw [secrFinset, Finset.mem_coe, List.mem_toFinset, secrList, List.mem_append,
    mem_closedSubList_iff, List.mem_flatMap, xSecrSet, Set.mem_union]
  refine or_congr Iff.rfl ⟨fun ⟨it, hit, hq⟩ => ?_,
    fun ⟨τ₀, M₀, t₀, hrule, hnb, hsub, hded, hrec⟩ => ?_⟩
  · cases it with
    | know M₀ t₀ =>
      obtain ⟨hnb, hsub, hded, hrec⟩ := mem_ruleSecrets_iff.mp hq
      exact ⟨_, M₀, t₀, hit, hnb, hsub, hded, hrec⟩
    | _ => exact absurd hq (by simp)
  · exact ⟨XItem.know M₀ t₀, hrule, mem_ruleSecrets_iff.mpr ⟨hnb, hsub, hded, hrec⟩⟩

/-- **The third component**, `xLevelSum`'s twin. -/
def levelSumTest (R₀ : RuleList S α) (Γ : XSystem S α ι) : ℕ :=
  ∑ q ∈ secrFinset R₀ Γ, levelTest R₀ Γ q

theorem levelSumTest_eq (R₀ : RuleList S α) (Γ : XSystem S α ι) :
    levelSumTest R₀ Γ = xLevelSum R₀.toRules Γ := by
  rw [xLevelSum, ← coe_secrFinset, finsum_mem_coe_finset, levelSumTest]
  exact Finset.sum_congr rfl fun q _ => levelTest_eq R₀ Γ q

end Secrets

end Compute
