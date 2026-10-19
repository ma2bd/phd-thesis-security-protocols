import Procedure.TermPrinc

/-!
# The thesis' size, and what a phase does to it (§4.5)

§4.5 opens by fixing a representation of a constraint system and a size for it: the first-order
subterms of `Σ` are a dag, and the thesis' third bullet gives **every value of `σ`** a vertex of it,
the second **every term of `𝒩`** (procedure.tex:5939–5963). So `|Σ|¹_st = card {t ∈ st(Σ)}` counts
the frame, the constraints, the normality conditions and the records.

`xSt` counts the first two, which is the right reading for the *components* — the thesis defines
`Narr(Σ)` over `st¹(Φ;𝒞)` and `Nres(Σ)` over `var¹(Φ;𝒞)` — but `lem:term_princ`'s second and third
conclusions are stated at the whole dag, and §4.6 reads its witness there: `λ` on `var¹(Σ₀)` is the
records, the initial system's variables having been substituted away along the derivation.

This file is that reading, `xStSys`, with the same structure as `xSt`'s and the same per-rule
hypotheses. The recurrence closes on the wide set for the same reason it closes on the narrow one:
what a step writes into the values is the old values substituted, the block's own terms, and the
unifier's images — and the images' nodes are instances of the problem's nodes, which is all
`XMguClosed` — and, at the rules that unify against a rewrite rule, `MguClosed` at the step's own
problem — say.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section Structural

/-- **A substitution of the values acts on all of them**, the records and the normality conditions
included. -/
theorem XItem.sysVals_substFo (μ : Subst S α α) (it : XItem S α ι) :
    XItem.sysVals (XItem.substFo μ it)
      = (XItem.sysVals it).map fun q => (⟨q.1, Val.isubst (diag μ) q.2⟩ : XVal S α ι) := by
  cases it <;> rfl

/-- **And a substitution of the recipes acts on none.** -/
theorem XItem.sysVals_substSo (θ : Subst S α α) (it : XItem S α ι) :
    XItem.sysVals (XItem.substSo θ it) = XItem.sysVals it := by
  cases it <;> rfl

theorem flatMap_sysVals_xSubstFo (μ : Subst S α α) (Γ : XSystem S α ι) :
    (xSubstFo μ Γ).flatMap XItem.sysVals
      = (Γ.flatMap XItem.sysVals).map
          fun q => (⟨q.1, Val.isubst (diag μ) q.2⟩ : XVal S α ι) := by
  rw [xSubstFo, List.flatMap_map, List.map_flatMap]
  exact List.flatMap_congr fun it _ => XItem.sysVals_substFo μ it

theorem flatMap_sysVals_xSubstSo (θ : Subst S α α) (Γ : XSystem S α ι) :
    (xSubstSo θ Γ).flatMap XItem.sysVals = Γ.flatMap XItem.sysVals := by
  rw [xSubstSo, List.flatMap_map]
  exact List.flatMap_congr fun it _ => XItem.sysVals_substSo θ it

theorem xStSys_append (Γ Δ : XSystem S α ι) (i : ι) :
    xStSys (Γ ++ Δ) i = xStSys Γ i ∪ xStSys Δ i := by
  rw [xStSys, xStSys, xStSys, List.flatMap_append]
  ext q
  simp only [Set.mem_iUnion₂, Set.mem_union]
  constructor
  · rintro ⟨w, hw, hqw⟩
    exact (List.mem_append.mp hw).imp (fun hc => ⟨w, hc, hqw⟩) fun hc => ⟨w, hc, hqw⟩
  · rintro (⟨w, hw, hqw⟩ | ⟨w, hw, hqw⟩)
    · exact ⟨w, List.mem_append_left _ hw, hqw⟩
    · exact ⟨w, List.mem_append_right _ hw, hqw⟩

@[simp] theorem xStSys_xSubstSo (θ : Subst S α α) (Γ : XSystem S α ι) (i : ι) :
    xStSys (xSubstSo θ Γ) i = xStSys Γ i := by
  rw [xStSys, xStSys, flatMap_sysVals_xSubstSo]

theorem xStSys_finite (Γ : XSystem S α ι) (i : ι) : (xStSys Γ i).Finite := by
  rw [xStSys]
  exact Set.Finite.biUnion (List.finite_toSet _)
    fun (q : (τ : S.Srt) × Val S α ι τ) _ => Term.subterms_finite (q.2 i)

theorem mem_xStSys_of_mem_flatMap {Γ : XSystem S α ι} {q : XVal S α ι}
    (hq : q ∈ Γ.flatMap XItem.sysVals) (i : ι) : (⟨q.1, q.2 i⟩ : STerm S α) ∈ xStSys Γ i :=
  Set.mem_biUnion hq (Term.self_mem_subterms _)

theorem mem_xStSys_of_mem_subterms {Γ : XSystem S α ι} {i : ι} {q w : STerm S α}
    (hq : q ∈ xStSys Γ i) (hw : w ∈ q.2.subterms) : w ∈ xStSys Γ i := by
  obtain ⟨p, hp, hqp⟩ := Set.mem_iUnion₂.mp hq
  exact Set.mem_biUnion hp (Term.subterms_subset hqp hw)

/-- **The narrow reading is inside the wide one.** -/
theorem xSt_subset_xStSys (Γ : XSystem S α ι) (i : ι) : xSt Γ i ⊆ xStSys Γ i := by
  intro q hq
  obtain ⟨w, hw, hqw⟩ := Set.mem_iUnion₂.mp hq
  obtain ⟨it, hit, hwit⟩ := List.mem_flatMap.mp hw
  exact Set.mem_biUnion (List.mem_flatMap.mpr ⟨it, hit, measVals_subset_sysVals it w hwit⟩) hqw

theorem xStSys_mono_of_mem {L Γ : XSystem S α ι} {i : ι}
    (h : ∀ q ∈ L.flatMap XItem.sysVals, (⟨q.1, q.2 i⟩ : STerm S α) ∈ xStSys Γ i) :
    xStSys L i ⊆ xStSys Γ i := by
  intro w hw
  obtain ⟨q, hq, hwq⟩ := Set.mem_iUnion₂.mp hw
  exact mem_xStSys_of_mem_subterms (h q hq) hwq

theorem xStSys_mono_of_items {L Γ : XSystem S α ι} {i : ι}
    (h : ∀ it ∈ L, it ∈ Γ ∨ XItem.sysVals it = ([] : List (XVal S α ι))) :
    xStSys L i ⊆ xStSys Γ i := by
  refine xStSys_mono_of_mem fun q hq => ?_
  obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp hq
  rcases h it hit with hc | hc
  · exact mem_xStSys_of_mem_flatMap (List.mem_flatMap.mpr ⟨it, hc, hqit⟩) i
  · rw [hc] at hqit
    exact absurd hqit (by simp)

/-- **The nodes of a substituted system are substituted old nodes, or nodes of what the
substitution puts at an old variable** — the one computation the bound rests on, read at the wide
set. -/
theorem mem_xStSys_substFo {μ : Subst S α α} {Γ : XSystem S α ι} {i : ι}
    {q : STerm S α} (hq : q ∈ xStSys (xSubstFo μ Γ) i) :
    (∃ p ∈ xStSys Γ i, q = ⟨p.1, p.2.subst μ⟩) ∨
      ∃ x : Sigma α, (⟨x.1, Term.var x.2⟩ : STerm S α) ∈ xStSys Γ i ∧
        q ∈ (μ x.1 x.2).subterms := by
  classical
  obtain ⟨w, hw, hqw⟩ := Set.mem_iUnion₂.mp hq
  obtain ⟨it, hit, hwit⟩ := List.mem_flatMap.mp (by simpa using hw)
  obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
  rw [XItem.sysVals_substFo] at hwit
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hwit
  have hjtv : (v : XVal S α ι) ∈ Γ.flatMap XItem.sysVals :=
    List.mem_flatMap.mpr ⟨jt, hjt, hv⟩
  have hqw' : q ∈ ((v.2 i).subst μ).subterms := hqw
  rcases Term.subterms_subst (v.2 i) μ hqw' with hc | hc
  · obtain ⟨p, hp, rfl⟩ := hc
    exact Or.inl ⟨p, Set.mem_biUnion hjtv hp, rfl⟩
  · rw [Set.mem_iUnion₂] at hc
    obtain ⟨x, hx, hc⟩ := hc
    exact Or.inr ⟨x, Set.mem_biUnion hjtv (Term.var_mem_subterms (Finset.mem_coe.mp hx)), hc⟩

theorem xStSys_substFo_subset_image_of_mem {μ : Subst S α α} {Γ : XSystem S α ι} {i : ι}
    {W : Set (STerm S α)} (hst : xStSys Γ i ⊆ W)
    (hcl : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 → ∀ q ∈ (μ x.1 x.2).subterms,
      q ∈ (fun w : STerm S α => (⟨w.1, w.2.subst μ⟩ : STerm S α)) '' W) :
    xStSys (xSubstFo μ Γ) i ⊆
      (fun q : STerm S α => (⟨q.1, q.2.subst μ⟩ : STerm S α)) '' W := by
  intro q hq
  rcases mem_xStSys_substFo hq with ⟨p, hp, rfl⟩ | ⟨x, hx, hc⟩
  · exact ⟨p, hst hp, rfl⟩
  · by_cases hfix : μ x.1 x.2 = Term.var x.2
    · rw [hfix, Term.subterms_var, Set.mem_singleton_iff] at hc
      subst hc
      refine ⟨⟨x.1, Term.var x.2⟩, hst hx, ?_⟩
      change (⟨x.1, (Term.var x.2).subst μ⟩ : STerm S α) = ⟨x.1, Term.var x.2⟩
      rw [Term.subst_var, hfix]
    · exact hcl x hfix q hc

/-- **The records a step appends carry the unifier's images** — which at this reading is the whole
difference from `xSt`, where they carry nothing (`xSt_xRecordsFo`). -/
theorem xStSys_xRecordsFo_subset {μ : Subst S α α} {xs : List (Sigma α)} {i : ι}
    {W : Set (STerm S α)}
    (hcl : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 → ∀ q ∈ (μ x.1 x.2).subterms,
      q ∈ (fun w : STerm S α => (⟨w.1, w.2.subst μ⟩ : STerm S α)) '' W)
    (hvar : ∀ p ∈ xs, μ p.1 p.2 = Term.var p.2 → (⟨p.1, Term.var p.2⟩ : STerm S α) ∈ W) :
    xStSys (xRecordsFo (ι := ι) xs μ) i ⊆
      (fun q : STerm S α => (⟨q.1, q.2.subst μ⟩ : STerm S α)) '' W := by
  intro q hq
  obtain ⟨w, hw, hqw⟩ := Set.mem_iUnion₂.mp hq
  obtain ⟨it, hit, hwit⟩ := List.mem_flatMap.mp hw
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hit
  obtain rfl : w = ⟨p.1, fun _ => μ p.1 p.2⟩ := by
    simpa [XItem.sysVals] using hwit
  by_cases hfix : μ p.1 p.2 = Term.var p.2
  · have hqw' : q ∈ (μ p.1 p.2).subterms := hqw
    rw [hfix, Term.subterms_var, Set.mem_singleton_iff] at hqw'
    subst hqw'
    refine ⟨⟨p.1, Term.var p.2⟩, hvar p hp hfix, ?_⟩
    change (⟨p.1, (Term.var p.2).subst μ⟩ : STerm S α) = ⟨p.1, Term.var p.2⟩
    rw [Term.subst_var, hfix]
  · exact hcl p hfix q hqw

end Structural

/-! ## The three readings, and `prop:inv_calN`

`st(Σ)` splits into the three parts the thesis' representation lists: the frame's and the
constraints' terms (`xSt`, the second bullet's first half), the normality conditions (`xStNorm`,
its second half) and the records (`xStSol`, the third bullet). The split is what the bounds below
are read through, and `prop:inv_calN` collapses it: **every term `σ` binds is a subterm of a
normalised one** — `XNpsOk.sol`, which §4.3.1 proves along every derivation — so the records
contribute nothing the normality conditions do not already have.

That is also the one thing `lem:term_princ`'s size clause needs and does not say. `Narrowing`
replaces `t₀` by `r` in `Φ` and `𝒞` but **not** in `𝒩` and **not** in `σ`
(procedure.tex:6918–6922, 2621–2628), so a node the two halves share is counted once before the
step and twice after it, and the bound `|Σ₁|¹_st ≤ |Σ|¹_st + |ℛ|_st` would fail outright — take
`ℛ = {g(a) → b}`, `Φ = {w ▷ hᵏ(g(a))}`, `σ = {x ↦ hᵏ(g(a))}`: the old dag has `k+3` nodes, the new
one `2k+4`, and `|ℛ|_st = 3`. What rules that system out is `prop:inv_calN`: `st(σ) ⊆ st(𝒩)`, and
the rule's own side condition puts `t₀` outside `st(𝒩)`, so the replacement is the identity on both
halves and the sharing survives the step. The thesis' proof of the clause is the one line "comme par
convention `var(mgu(t₀,l)) ⊆ var(t₀,l)`", which the author marks with a query of his own
(procedure.tex:6953); the invariant it is missing is the one he proved two sections earlier.
-/

section Split

/-- **`st(σ)`, at the index the values are read at**: the nodes of the terms the records bind. The
thesis' representation gives each of them a vertex of `Σ¹` (procedure.tex:5963), and §4.6 reads its
witness off them. -/
def xStSol (Γ : XSystem S α ι) (i : ι) : Set (STerm S α) :=
  ⋃ q ∈ xSolVals Γ, Term.subterms (q.2 i)

theorem mem_xStSol_of_mem_xSolVals {Γ : XSystem S α ι} {q : XVal S α ι}
    (hq : q ∈ xSolVals Γ) (i : ι) : (⟨q.1, q.2 i⟩ : STerm S α) ∈ xStSol Γ i :=
  Set.mem_biUnion hq (Term.self_mem_subterms _)

theorem mem_xStSol_of_mem_subterms {Γ : XSystem S α ι} {i : ι} {q w : STerm S α}
    (hq : q ∈ xStSol Γ i) (hw : w ∈ q.2.subterms) : w ∈ xStSol Γ i := by
  obtain ⟨p, hp, hqp⟩ := Set.mem_iUnion₂.mp hq
  exact Set.mem_biUnion hp (Term.subterms_subset hqp hw)

/-- **`st(Σ) = st¹(Φ;𝒞) ∪ st(𝒩) ∪ st(σ)`**, the three bullets of the representation. -/
theorem xStSys_eq_union (Γ : XSystem S α ι) (i : ι) :
    xStSys Γ i = xSt Γ i ∪ xStNorm Γ i ∪ xStSol Γ i := by
  ext w
  simp only [Set.mem_union]
  constructor
  · intro hw
    obtain ⟨q, hq, hwq⟩ := Set.mem_iUnion₂.mp hw
    obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp hq
    have hmeas : q ∈ XItem.measVals it → (⟨q.1, q.2 i⟩ : STerm S α) ∈ xSt Γ i := fun hc =>
      mem_xSt_of_mem_flatMap (List.mem_flatMap.mpr ⟨it, hit, hc⟩) i
    cases it with
    | ded X t => exact Or.inl (Or.inl (mem_xSt_of_mem_subterms (hmeas hqit) hwq))
    | know M t => exact Or.inl (Or.inl (mem_xSt_of_mem_subterms (hmeas hqit) hwq))
    | eq u v => exact Or.inl (Or.inl (mem_xSt_of_mem_subterms (hmeas hqit) hwq))
    | neq u v => exact Or.inl (Or.inl (mem_xSt_of_mem_subterms (hmeas hqit) hwq))
    | @norm τ t =>
      obtain rfl : q = (⟨τ, t⟩ : XVal S α ι) := by simpa [XItem.sysVals] using hqit
      exact Or.inl (Or.inr (mem_xStNorm_of_mem_subterms
        (mem_xStNorm_of_mem_xNormVals (Γ := Γ) (q := (⟨τ, t⟩ : XVal S α ι)) hit i) hwq))
    | @solFo τ x t =>
      obtain rfl : q = (⟨τ, t⟩ : XVal S α ι) := by simpa [XItem.sysVals] using hqit
      exact Or.inr (mem_xStSol_of_mem_subterms
        (mem_xStSol_of_mem_xSolVals (Γ := Γ) (q := (⟨τ, t⟩ : XVal S α ι)) ⟨x, hit⟩ i) hwq)
    | _ => exact absurd hqit (by simp [XItem.sysVals])
  · rintro ((hw | hw) | hw)
    · exact xSt_subset_xStSys Γ i hw
    · obtain ⟨q, hq, hwq⟩ := Set.mem_iUnion₂.mp hw
      exact Set.mem_biUnion (List.mem_flatMap.mpr
        ⟨XItem.norm q.2, mem_xNormVals.mp hq, by simp [XItem.sysVals]⟩) hwq
    · obtain ⟨q, hq, hwq⟩ := Set.mem_iUnion₂.mp hw
      obtain ⟨x, hx⟩ := hq
      exact Set.mem_biUnion (List.mem_flatMap.mpr
        ⟨XItem.solFo x q.2, hx, by simp [XItem.sysVals]⟩) hwq

theorem xStSol_subset_xStSys (Γ : XSystem S α ι) (i : ι) : xStSol Γ i ⊆ xStSys Γ i := by
  rw [xStSys_eq_union]
  exact fun w hw => Or.inr hw

theorem xStSol_finite (Γ : XSystem S α ι) (i : ι) : (xStSol Γ i).Finite :=
  (xStSys_finite Γ i).subset (xStSol_subset_xStSys Γ i)

/-- **`prop:inv_calN`'s second half, read at the nodes**: the records bind nothing the normality
conditions do not already carry. -/
theorem xStSol_subset_xStNorm [Subsingleton ι] {Γ : XSystem S α ι} {i : ι} (hok : XNpsOk Γ) :
    xStSol Γ i ⊆ xStNorm Γ i := by
  intro w hw
  obtain ⟨q, hq, hwq⟩ := Set.mem_iUnion₂.mp hw
  obtain ⟨p, hp, i', hi'⟩ := hok.sol q hq i
  rw [Subsingleton.elim i' i] at hi'
  exact mem_xStNorm_of_mem_subterms (mem_xStNorm_of_mem_subterms
    (mem_xStNorm_of_mem_xNormVals hp i) hi') hwq

/-- **So the thesis' dag is the frame, the constraints and the normality conditions**, along every
derivation. -/
theorem xStSys_eq_of_npsOk [Subsingleton ι] {Γ : XSystem S α ι} {i : ι} (hok : XNpsOk Γ) :
    xStSys Γ i = xSt Γ i ∪ xStNorm Γ i := by
  rw [xStSys_eq_union]
  exact Set.union_eq_self_of_subset_right fun w hw => Or.inr (xStSol_subset_xStNorm hok hw)

/-- **And a term outside `st(𝒩)` is outside `st(σ)`** — which is what `Narrowing` needs of the
invariant: its redex is not in `st(𝒩)` by the rule's own side condition, so it is in neither of the
two halves the replacement leaves alone. -/
theorem not_mem_xStSol_of_not_mem_xStNorm [Subsingleton ι] {Γ : XSystem S α ι} {i : ι}
    {w : STerm S α} (hok : XNpsOk Γ) (hw : w ∉ xStNorm Γ i) : w ∉ xStSol Γ i :=
  fun hc => hw (xStSol_subset_xStNorm hok hc)

end Split

/-! ## `lem:term_princ`'s size clause at the thesis' own size

The narrow bounds are `ncard_xSt_le_of_block` and the four per-rule corollaries; these are the same
statements read at `xStSys`. The hypotheses are the same too: a step's unifier is fed in through the
*narrow* `XMguClosed`-style reading, which is **stronger** than what is needed here — the images'
nodes being instances of `st¹(Φ;𝒞)`'s nodes implies they are instances of `st(Σ)`'s — so the
per-rule inputs already proved (`mem_image_of_mgu_context`, `xMguClosed_of_project`) carry over
unchanged.
-/

section StSysBound

variable {μ : Subst S α α} {xs : List (Sigma α)}

/-- **The `hcl` of a step is read against any set the system's own terms sit inside.** -/
theorem image_mono_of_subset {W W' : Set (STerm S α)} {μ : Subst S α α} (h : W ⊆ W')
    (hcl : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 → ∀ q ∈ (μ x.1 x.2).subterms,
      q ∈ (fun w : STerm S α => (⟨w.1, w.2.subst μ⟩ : STerm S α)) '' W) :
    ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 → ∀ q ∈ (μ x.1 x.2).subterms,
      q ∈ (fun w : STerm S α => (⟨w.1, w.2.subst μ⟩ : STerm S α)) '' W' :=
  fun x hx q hq => Set.image_mono h (hcl x hx q hq)

/-- **A step that inserts a block adds at most the block's own terms**, read at the whole dag: the
old items' values are the old ones substituted, the block's own are the block's, and the records the
step appends are the unifier's images — which the narrow reading has already placed inside the
instances of the system's and the rewrite rule's nodes. -/
theorem ncard_xStSys_le_of_block [Finite ι] {Γ₁ Γ₂ B : XSystem S α ι} {i : ι}
    {T : Set (STerm S α)}
    (hcl : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 → ∀ q ∈ (μ x.1 x.2).subterms,
      q ∈ (fun w : STerm S α => (⟨w.1, w.2.subst μ⟩ : STerm S α)) ''
        (xStSys (Γ₁ ++ Γ₂) i ∪ T))
    (hvar : ∀ p ∈ xs, μ p.1 p.2 = Term.var p.2 →
      (⟨p.1, Term.var p.2⟩ : STerm S α) ∈ xStSys (Γ₁ ++ Γ₂) i ∪ T)
    (hT : T.Finite) (hB : xStSys B i ⊆ T) :
    (xStSys (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo (ι := ι) xs μ) i).ncard
      ≤ (xStSys (Γ₁ ++ Γ₂) i).ncard + T.ncard := by
  have hsplit : xStSys (Γ₁ ++ B ++ Γ₂) i ⊆ xStSys (Γ₁ ++ Γ₂) i ∪ T := by
    rw [xStSys_append, xStSys_append]
    rintro q (hq | hq)
    · rcases hq with hq | hq
      · exact Or.inl (by rw [xStSys_append]; exact Or.inl hq)
      · exact Or.inr (hB hq)
    · exact Or.inl (by rw [xStSys_append]; exact Or.inr hq)
  have h1 : xStSys (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo (ι := ι) xs μ) i
      ⊆ (fun q : STerm S α => (⟨q.1, q.2.subst μ⟩ : STerm S α)) ''
        (xStSys (Γ₁ ++ Γ₂) i ∪ T) := by
    rw [xStSys_append]
    exact Set.union_subset (xStSys_substFo_subset_image_of_mem hsplit hcl)
      (xStSys_xRecordsFo_subset hcl hvar)
  refine le_trans (Set.ncard_le_ncard h1 (((xStSys_finite (Γ₁ ++ Γ₂) i).union hT).image _)) ?_
  exact le_trans (Set.ncard_image_le ((xStSys_finite (Γ₁ ++ Γ₂) i).union hT))
    (Set.ncard_union_le _ _)

/-! ### And at the two rules that only substitute

`Constrain` and `Project` leave a list whose values are the old ones — the constraint they solve
becomes a record, which carries its own value, and `Constrain`'s normality condition is the value
of the equation it solved. So the whole dag is the old dag substituted, and nothing is added. -/

/-- **A step that substitutes a list of the system's own values adds nothing.** -/
theorem ncard_xStSys_le_of_subset [Finite ι] {Γ L : XSystem S α ι} {i : ι}
    (hcl : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 → ∀ q ∈ (μ x.1 x.2).subterms,
      q ∈ (fun w : STerm S α => (⟨w.1, w.2.subst μ⟩ : STerm S α)) '' xStSys Γ i)
    (hvar : ∀ p ∈ xs, μ p.1 p.2 = Term.var p.2 →
      (⟨p.1, Term.var p.2⟩ : STerm S α) ∈ xStSys Γ i)
    (hsub : xStSys L i ⊆ xStSys Γ i) :
    (xStSys (xSubstFo μ L ++ xRecordsFo (ι := ι) xs μ) i).ncard ≤ (xStSys Γ i).ncard := by
  have h1 : xStSys (xSubstFo μ L ++ xRecordsFo (ι := ι) xs μ) i
      ⊆ (fun q : STerm S α => (⟨q.1, q.2.subst μ⟩ : STerm S α)) '' xStSys Γ i := by
    rw [xStSys_append]
    exact Set.union_subset (xStSys_substFo_subset_image_of_mem hsub hcl)
      (xStSys_xRecordsFo_subset hcl hvar)
  exact le_trans (Set.ncard_le_ncard h1 ((xStSys_finite Γ i).image _))
    (Set.ncard_image_le (xStSys_finite Γ i))

/-- **`Constrain` does not raise the thesis' size either**: the list it substitutes has lost the
equality it solved and gained a normality condition carrying that equality's own value. This is
clause (1) of `lem:term_raffine`, which reads `Relate` and
`Constrain` together. -/
theorem ncard_xStSys_le_constrain [Finite ι] {Γ₁ Γ₂ : XSystem S α ι}
    {τ : S.Srt} {u v : Val S α ι τ} {i : ι}
    (hcl : XMguClosed (Γ₁ ++ XItem.eq u v :: Γ₂) i μ)
    (hxsupp : ∀ p ∈ xs, μ p.1 p.2 ≠ Term.var p.2) :
    (xStSys (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) i).ncard
      ≤ (xStSys (Γ₁ ++ XItem.eq u v :: Γ₂) i).ncard := by
  set Γ : XSystem S α ι := Γ₁ ++ XItem.eq u v :: Γ₂ with hΓ
  have heq : XItem.eq u v ∈ Γ := List.mem_append_right _ (List.mem_cons_self ..)
  have hmemu : (⟨τ, u⟩ : XVal S α ι) ∈ Γ.flatMap XItem.sysVals :=
    List.mem_flatMap.mpr ⟨XItem.eq u v, heq, by simp [XItem.sysVals]⟩
  refine ncard_xStSys_le_of_subset
    (image_mono_of_subset (xSt_subset_xStSys Γ i) hcl)
    (fun p hp hfix => absurd hfix (hxsupp p hp)) ?_
  · refine xStSys_mono_of_mem fun q hq => ?_
    obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp hq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with (hc | hc) | rfl
    · exact mem_xStSys_of_mem_flatMap
        (List.mem_flatMap.mpr ⟨it, by rw [hΓ]; exact List.mem_append_left _ hc, hqit⟩) i
    · exact mem_xStSys_of_mem_flatMap (List.mem_flatMap.mpr
        ⟨it, by rw [hΓ]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hc), hqit⟩) i
    · obtain rfl : q = (⟨τ, u⟩ : XVal S α ι) := by simpa [XItem.sysVals] using hqit
      exact mem_xStSys_of_mem_flatMap hmemu i

end StSysBound

/-! ### The size clause at the rules that insert a block

`Constrain`, `Context-1` and `Context-2` substitute and insert; nothing is replaced, so the whole
dag of the system they leave is the old dag substituted, together with the block's own nodes and the
records' — and both of those are paid for by `st(ℛ)`. The one new reading each rule needs is of its
block at the **wide** set, which adds the normality conditions `l₁,…,lₙ` the `Context` blocks carry
and the `norm` item `Constrain` appends.
-/

section Rules

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α} {μ : Subst S α α}
  {xs : List (Sigma α)} {τ₀ : S.Srt} {l : Term S α τ₀}

/-- **A `Context-2` block's own values are the decomposition's parts**: its constraints ask for the
holes' terms, its normality conditions are the `lᵢ`, and its equation carries none. -/
theorem mem_flatMap_sysVals_block₂ (d : Decomp l)
    (Ys : (q : Sigma (Hole S α)) → α q.1) (rcp : Subst S (Hole S α) α)
    (ctx' : Term S (Hole S α) τ₀) :
    ∀ q ∈ (d.block₂ (ι := ι) Ys rcp ctx').flatMap XItem.sysVals,
      ∃ p ∈ d.ys ++ d.ls, q = (⟨p.1, fun _ => p.2⟩ : XVal S α ι) := by
  intro q hq
  rw [Decomp.block₂, List.flatMap_append, List.flatMap_append] at hq
  rcases List.mem_append.mp hq with hc | hc
  · rcases List.mem_append.mp hc with hc' | hc'
    · obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp hc'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hit
      exact ⟨p, List.mem_append_left _ hp, by simpa [XItem.sysVals] using hqit⟩
    · obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp hc'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hit
      exact ⟨p, List.mem_append_right _ hp, by simpa [XItem.sysVals] using hqit⟩
  · obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp hc
    rw [List.mem_singleton] at hit
    subst hit
    exact absurd hqit (by simp [XItem.sysVals])

/-- **And a `Context-1` block's are those and the rule's right-hand side.** -/
theorem mem_flatMap_sysVals_block₁ (d : Decomp l)
    (Ys : (q : Sigma (Hole S α)) → α q.1) (rcp rcp' : Subst S (Hole S α) α)
    (r : Term S α τ₀) :
    ∀ q ∈ (d.block₁ (ι := ι) Ys rcp rcp' r).flatMap XItem.sysVals,
      (∃ p ∈ d.ys ++ d.ls, q = (⟨p.1, fun _ => p.2⟩ : XVal S α ι)) ∨
        q = (⟨τ₀, fun _ => r⟩ : XVal S α ι) := by
  intro q hq
  rw [Decomp.block₁, List.flatMap_append, List.flatMap_append] at hq
  rcases List.mem_append.mp hq with hc | hc
  · rcases List.mem_append.mp hc with hc' | hc'
    · obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp hc'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hit
      exact Or.inl ⟨p, List.mem_append_left _ hp, by simpa [XItem.sysVals] using hqit⟩
    · obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp hc'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hit
      exact Or.inl ⟨p, List.mem_append_right _ hp, by simpa [XItem.sysVals] using hqit⟩
  · obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp hc
    simp only [List.mem_cons] at hit
    rcases hit with rfl | rfl | hc'
    · exact Or.inr (by simpa [XItem.sysVals] using hqit)
    · exact absurd hqit (by simp [XItem.sysVals])
    · exact absurd hc' (by simp)

/-- **So a `Context-2` block's nodes are the rewrite rule's**, the normality conditions included. -/
theorem xStSys_block₂_subset (d : Decomp l) (Ys : (q : Sigma (Hole S α)) → α q.1)
    (rcp : Subst S (Hole S α) α) (ctx' : Term S (Hole S α) τ₀) {r : Term S α τ₀}
    (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ R) (i : ι) :
    xStSys (d.block₂ (ι := ι) Ys rcp ctx') i ⊆ xStRules R := by
  intro w hw
  obtain ⟨q, hq, hwq⟩ := Set.mem_iUnion₂.mp hw
  obtain ⟨p, hp, rfl⟩ := mem_flatMap_sysVals_block₂ d Ys rcp ctx' q hq
  refine Set.mem_biUnion hRmem (Or.inl (Term.subterms_subset ?_ hwq))
  rcases List.mem_append.mp hp with hc | hc
  · exact d.mem_subterms_of_mem_pars (List.mem_append_left _ (List.mem_append_right _ hc))
  · exact d.mem_subterms_of_mem_pars (List.mem_append_left _ (List.mem_append_left _ hc))

/-- **And a `Context-1` block's are those and the right-hand side's.** -/
theorem xStSys_block₁_subset (d : Decomp l) (Ys : (q : Sigma (Hole S α)) → α q.1)
    (rcp rcp' : Subst S (Hole S α) α) {r : Term S α τ₀}
    (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ R) (i : ι) :
    xStSys (d.block₁ (ι := ι) Ys rcp rcp' r) i ⊆ xStRules R := by
  intro w hw
  obtain ⟨q, hq, hwq⟩ := Set.mem_iUnion₂.mp hw
  rcases mem_flatMap_sysVals_block₁ d Ys rcp rcp' r q hq with ⟨p, hp, rfl⟩ | rfl
  · refine Set.mem_biUnion hRmem (Or.inl (Term.subterms_subset ?_ hwq))
    rcases List.mem_append.mp hp with hc | hc
    · exact d.mem_subterms_of_mem_pars (List.mem_append_left _ (List.mem_append_right _ hc))
    · exact d.mem_subterms_of_mem_pars (List.mem_append_left _ (List.mem_append_left _ hc))
  · exact Set.mem_biUnion hRmem (Or.inr hwq)

/-- **So a `Context-2` step adds at most `st(ℛ)`-many nodes to the thesis' dag.** -/
theorem ncard_xStSys_le_context₂ [Finite ι] (d : Decomp l)
    {Γ₁ Γ₂ : XSystem S α ι} {i : ι}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    {ctx' : Term S (Hole S α) τ₀} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {r : Term S α τ₀} (hR : R.Finite) (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ R)
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hxsupp : ∀ p ∈ xs, μ p.1 p.2 ≠ Term.var p.2)
    (hmgu : Mgu μ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α))) :
    (xStSys (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) i).ncard
      ≤ (xStSys (Γ₁ ++ Γ₂) i).ncard + (xStRules R).ncard :=
  ncard_xStSys_le_of_block
    (image_mono_of_subset
      (Set.union_subset_union_left _ (xSt_subset_xStSys (Γ₁ ++ Γ₂) i))
      (mem_image_of_mgu_context d hRmem hrules hmgu))
    (fun p hp hfix => absurd hfix (hxsupp p hp))
    (xStRules_finite hR) (xStSys_block₂_subset d Ys rcp ctx' hRmem i)

/-- **And so does a `Context-1` step.** -/
theorem ncard_xStSys_le_context₁ [Finite ι] (d : Decomp l)
    {Γ₁ Γ₂ : XSystem S α ι} {i : ι}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {r : Term S α τ₀} (hR : R.Finite) (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ R)
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hxsupp : ∀ p ∈ xs, μ p.1 p.2 ≠ Term.var p.2)
    (hmgu : Mgu μ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α))) :
    (xStSys (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) i).ncard
      ≤ (xStSys (Γ₁ ++ Γ₂) i).ncard + (xStRules R).ncard :=
  ncard_xStSys_le_of_block
    (image_mono_of_subset
      (Set.union_subset_union_left _ (xSt_subset_xStSys (Γ₁ ++ Γ₂) i))
      (mem_image_of_mgu_context d hRmem hrules hmgu))
    (fun p hp hfix => absurd hfix (hxsupp p hp))
    (xStRules_finite hR) (xStSys_block₁_subset d Ys rcp rcp' hRmem i)


end Rules

/-! ### And at `Narrowing`, where the clause needs `prop:inv_calN`

`Narrowing` is the one rule that *replaces*, and it replaces in `Φ` and `𝒞` only. A node the frame
shares with a normality condition or with a record is therefore counted once before the step and
twice after it — which would break the clause outright were the shared node allowed to sit above the
redex. `prop:inv_calN` is what forbids it: the records bind nothing outside `st(𝒩)`
(`XNpsOk.sol`), and the rule's own side condition puts the redex outside `st(𝒩)`. So the
replacement is the identity on both halves the step does not rewrite, and the sharing survives.
-/

section Narrowing

variable {R : Rules S α} {μ : Subst S α α} {xs : List (Sigma α)} {e : ElemRepl S α}

/-- **The values a narrowed item carries are the narrowings of its values** — or, for a normality
condition and a record, the item's own, the replacement leaving those alone. -/
theorem XItem.sysVals_narrows {it it' : XItem S α ι}
    (h : XItem.Narrows e it it') (w' : XVal S α ι) (hw' : w' ∈ XItem.sysVals it') :
    (∃ w : Val S α ι w'.1, (⟨w'.1, w⟩ : XVal S α ι) ∈ XItem.measVals it ∧
        ∀ j : ι, SynReplaces e (w j) (w'.2 j)) ∨
      XItem.norm w'.2 = it ∨ ∃ x : α w'.1, XItem.solFo x w'.2 = it := by
  cases h with
  | pub w => exact absurd hw' (by simp [XItem.sysVals])
  | @ded τ X t t' hr =>
    obtain rfl : w' = ⟨τ, t'⟩ := by simpa [XItem.sysVals] using hw'
    exact Or.inl ⟨t, by simp [XItem.measVals], hr⟩
  | @eq τ u u' v v' hu hv =>
    rcases (by simpa [XItem.sysVals] using hw' : w' = ⟨τ, u'⟩ ∨ w' = ⟨τ, v'⟩) with rfl | rfl
    · exact Or.inl ⟨u, by simp [XItem.measVals], hu⟩
    · exact Or.inl ⟨v, by simp [XItem.measVals], hv⟩
  | @neq τ u u' v v' hu hv =>
    rcases (by simpa [XItem.sysVals] using hw' : w' = ⟨τ, u'⟩ ∨ w' = ⟨τ, v'⟩) with rfl | rfl
    · exact Or.inl ⟨u, by simp [XItem.measVals], hu⟩
    · exact Or.inl ⟨v, by simp [XItem.measVals], hv⟩
  | @know τ M t t' hr =>
    obtain rfl : w' = ⟨τ, t'⟩ := by simpa [XItem.sysVals] using hw'
    exact Or.inl ⟨t, by simp [XItem.measVals], hr⟩
  | eqn Zs M N => exact absurd hw' (by simp [XItem.sysVals])
  | @norm τ t =>
    obtain rfl : w' = (⟨τ, t⟩ : XVal S α ι) := by simpa [XItem.sysVals] using hw'
    exact Or.inr (Or.inl rfl)
  | @solFo τ x t =>
    obtain rfl : w' = (⟨τ, t⟩ : XVal S α ι) := by simpa [XItem.sysVals] using hw'
    exact Or.inr (Or.inr ⟨x, rfl⟩)
  | solSo X M => exact absurd hw' (by simp [XItem.sysVals])

/-- **And so for the whole system.** -/
theorem exists_sysVals_of_forall₂_narrows :
    ∀ {Γ Γ' : XSystem S α ι}, List.Forall₂ (XItem.Narrows e) Γ Γ' →
      ∀ w' ∈ Γ'.flatMap XItem.sysVals,
        (∃ w : Val S α ι w'.1, (⟨w'.1, w⟩ : XVal S α ι) ∈ Γ.flatMap XItem.measVals ∧
            ∀ j : ι, SynReplaces e (w j) (w'.2 j)) ∨
          XItem.norm w'.2 ∈ Γ ∨ ∃ x : α w'.1, XItem.solFo x w'.2 ∈ Γ := by
  intro Γ Γ' h w' hw'
  obtain ⟨it', hit', hw'it⟩ := List.mem_flatMap.mp hw'
  obtain ⟨it, hit, hrel⟩ := exists_mem_of_forall₂_right h hit'
  rcases XItem.sysVals_narrows hrel w' hw'it with ⟨w, hw, hall⟩ | hc | ⟨x, hc⟩
  · exact Or.inl ⟨w, List.mem_flatMap.mpr ⟨it, hit, hw⟩, hall⟩
  · exact Or.inr (Or.inl (hc ▸ hit))
  · exact Or.inr (Or.inr ⟨x, hc ▸ hit⟩)

/-- **The normality conditions a `Narrowing` step appends carry the redex's arguments** — the one
place the wide reading differs from `xSt`'s, where they carry nothing (`xSt_xNorms`). -/
theorem mem_flatMap_sysVals_xNorms (e : ElemRepl S α) :
    ∀ q ∈ (xNorms (ι := ι) e).flatMap XItem.sysVals,
      ∃ k : Fin (S.arity e.head),
        q = (⟨S.argSort e.head k, fun _ => e.args k⟩ : XVal S α ι) := by
  intro q hq
  obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp hq
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hit
  exact ⟨k, by simpa [XItem.sysVals] using hqit⟩

/-- **A rule of what a `Narrowing` leaves comes from a rule of the source**, with the same recipe:
the step adds no environment rule, so the only `know` items of its target are the images of those of
the source. -/
theorem exists_xRule_of_narrowing {Γ Γ₁ : XSystem S α ι}
    (hnar : List.Forall₂ (XItem.Narrows e) Γ Γ₁)
    {τ : S.Srt} {M : Term S α τ} {t' : Val S α ι τ}
    (hr : XRule (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ) M t') :
    ∃ t : Val S α ι τ, XRule Γ M t ∧ ∀ j : ι, t' j = (synRep e (t j)).subst μ := by
  rcases List.mem_append.mp hr with h1 | h1
  · obtain ⟨t'', ht'', rfl⟩ := mem_know_of_mem_xSubstFo h1
    rcases List.mem_append.mp ht'' with h2 | h2
    · obtain ⟨it, hit, hrel⟩ := exists_mem_of_forall₂_right hnar h2
      cases hrel with
      | @know τ₂ N u u' hrep =>
        refine ⟨u, hit, fun j => ?_⟩
        rw [isubst_diag_apply, eq_synRep_of_synReplaces (hrep j)]
    · obtain ⟨k, hk⟩ := List.mem_ofFn.mp h2
      exact absurd hk (by simp)
  · obtain ⟨p, -, heq⟩ := List.mem_map.mp h1
    exact absurd heq (by simp)

/-- **And a constraint the replacement fixes has its image there**, which is what the two negative
clauses of a secret are read through. -/
theorem mem_ded_narrowing {Γ Γ₁ : XSystem S α ι}
    (hnar : List.Forall₂ (XItem.Narrows e) Γ Γ₁)
    {τ : S.Srt} {X : α τ} {s : Val S α ι τ} (hs : XItem.ded X s ∈ Γ)
    (hrf : ∀ j : ι, synRep e (s j) = s j) :
    XItem.ded X (Val.isubst (diag μ) s)
      ∈ xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ := by
  obtain ⟨jt, hjt, hnjt⟩ := exists_mem_of_forall₂_narrows hnar hs
  obtain ⟨s'', hjteq, hrep⟩ := hnjt.ded_fwd
  have hfix : s'' = s := by
    funext j
    rw [eq_synRep_of_synReplaces (hrep j), hrf j]
  rw [hjteq, hfix] at hjt
  exact List.mem_append_left _ (List.mem_map.mpr
    ⟨XItem.ded X s, List.mem_append_left _ hjt, rfl⟩)

/-- **`lem:secrets` at a `Narrowing`.** The step carries the secrets along its own map — the
replacement followed by the unifier — and two sets are left over: the nodes of `ℛ` it instantiates,
at most `|ℛ|_st` of them, and the source nodes the replacement **moves**, which are narrowable and
so at most `narr(Σ)`. Every other secret of the target is the image of a secret of the source.

The proof is the two analyses of a node of `(synRep(t₀ i))μ`. Either it is the image of a node of
`t₀ i` — strict, the whole value's image being the secret's own ancestor — and then the node is a
secret of the source unless the replacement moves it: its clause (ii) is vacuous at a pre-resolved
system, and its clause (iii) is the replay read backwards, at the *same* recipe, the step moving
none. Or it is a node of the reduct, hence of `ℛ`. Or it lies inside a record `μ z`, and then
either the replacement fixes `t₀ i`, so `z` is a variable of it and stratification covers it by a
constraint `X ▷? z` with `X ≺ M₀` whose image in the target carries `μ z` — which kills the secret
by its own clause (ii), or by clause (iii) when the node *is* `μ z`; or the replacement moves
`t₀ i`, so the redex is a node of it, and `MguClosed` puts the node at `pμ` for `p` a node of the
redex or of `l` — a node of `l` is a node of `ℛ`, `p` the redex itself gives `t₀μ = lμ`, and a
strict node of the redex is a strict node of `t₀ i`, which is the first case again. -/
theorem xSecrSet_narrowing_subset [Kinds S] [DecidableEq (Sigma α)] [Finite ι] [Subsingleton ι]
    {R' : Rules S α} {l : Term S α (S.resSort e.head)} {Γ Γ₁ : XSystem S α ι} {i : ι}
    (hwf : XSysWF Γ) (hwf' : XSysWF (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ))
    (hstrat : XStrat Γ) (hpre : XPreResolved Γ)
    (hRmem : (⟨S.resSort e.head, l, e.target⟩ : Rule S α) ∈ R')
    (hnar : List.Forall₂ (XItem.Narrows e) Γ Γ₁)
    (ht₀ : (⟨S.resSort e.head, Term.app e.head rfl e.args⟩ : STerm S α) ∈ xNarrSet R Γ i)
    (hmgu : Mgu μ [(⟨S.resSort e.head, Term.app e.head rfl e.args, l⟩ : Rule S α)]) :
    xSecrSet R (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ) ⊆
      ((fun q : STerm S α => (⟨q.1, (synRep e q.2).subst μ⟩ : STerm S α)) '' xSecrSet R Γ)
        ∪ (((fun w : STerm S α => (⟨w.1, w.2.subst μ⟩ : STerm S α)) '' xStRules R')
          ∪ ((fun q : STerm S α => (⟨q.1, (synRep e q.2).subst μ⟩ : STerm S α))
              '' xNarrSet R Γ i)) := by
  classical
  set t₀ : STerm S α := ⟨S.resSort e.head, Term.app e.head rfl e.args⟩ with ht₀def
  have hlv : XLevelsOk Γ (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ) :=
    xLevelsOk_narrowing hnar
  have hrec : XRecordOk Γ (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ) Term.idSubst :=
    xRecordOk_idSubst hwf hlv
  have hprecT : ∀ {τ τ' : S.Srt} (M : Term S α τ) (N : Term S α τ'),
      ↑M.varFinset ⊆ xPars Γ ∪ xDed Γ → XPrec Γ M N →
      XPrec (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ) M N := by
    intro τ τ' M N hleg h
    have h' := xPrec_subst (ρ := Term.idSubst) hwf' hlv hrec hleg h
    simpa using h'
  rintro ⟨υ, u⟩ ⟨τ₀r, M₀, t₀', hrule', ⟨j₀, hsub'⟩, hno₂, hno₃⟩
  dsimp only at hno₂ hno₃ hsub'
  rw [Subsingleton.elim j₀ i] at hsub'
  obtain ⟨v, hruleΓ, hveq⟩ := exists_xRule_of_narrowing hnar hrule'
  rw [hveq i] at hsub'
  -- the shared half: a strict node of the rule's value is a secret of the source, or is moved
  have hmain : ∀ (τw : S.Srt) (tw : Term S α τw), IsProperSubterm tw (v i) →
      (⟨τw, (synRep e tw).subst μ⟩ : STerm S α) = ⟨υ, u⟩ →
      (⟨υ, u⟩ : STerm S α) ∈
        ((fun q : STerm S α => (⟨q.1, (synRep e q.2).subst μ⟩ : STerm S α)) '' xSecrSet R Γ)
          ∪ (((fun w : STerm S α => (⟨w.1, w.2.subst μ⟩ : STerm S α)) '' xStRules R')
            ∪ ((fun q : STerm S α => (⟨q.1, (synRep e q.2).subst μ⟩ : STerm S α))
                '' xNarrSet R Γ i)) := by
    intro τw tw hwsub heq
    have hwst : (⟨τw, tw⟩ : STerm S α) ∈ xSt Γ i :=
      mem_xSt_of_mem_subterms (mem_xSt_of_mem_measVals hruleΓ
        (by rw [XItem.measVals]; exact List.mem_singleton_self _) i)
        (mem_subterms_of_isProperSubterm hwsub)
    by_cases hrf : RedexFree e tw
    · refine Or.inl ⟨⟨τw, tw⟩, ⟨τ₀r, M₀, v, hruleΓ, ⟨i, hwsub⟩, ?_, ?_⟩, heq⟩
      · exact fun υ₂ Y s hY _ j hps => not_isProperSubterm_of_preResolved hpre hY tw j hps
      · intro N hpN hNd
        have hleg := varFinset_subset_of_xDedNorm hwf hNd
        have hrp := xDed_narrowing_of_redexFree (R := R) (μ := μ) (xs := xs) i hnar hNd hrf
        obtain ⟨rfl, hu⟩ := Sigma.mk.inj_iff.mp heq
        have h2 : Val.isubst (diag μ) (fun _ : ι => tw) = fun _ : ι => u := by
          funext j
          rw [isubst_diag_apply, ← eq_of_heq hu, synRep_eq_of_redexFree hrf]
        rw [h2] at hrp
        exact hno₃ N (hprecT N M₀ hleg hpN) hrp
    · refine Or.inr (Or.inr ⟨⟨τw, tw⟩, ?_, heq⟩)
      exact mem_xNarrSet_of_mem_subterms hwst ht₀ (mem_subterms_of_not_redexFree hrf)
  -- and the two analyses of a node of the image value
  rcases subterms_subst_cases (synRep e (v i)) μ (mem_subterms_of_isProperSubterm hsub') with
    ⟨p, hp, rfl⟩ | ⟨⟨τz, tz⟩, hz, hq⟩
  · rcases subterms_synRep_cases (v i) hp with ⟨⟨τw, tw⟩, hw, hweq⟩ | htgt
    · obtain ⟨hτ, hpw⟩ := Sigma.mk.inj_iff.mp hweq
      subst hτ
      refine hmain _ tw ?_ (by rw [← eq_of_heq hpw])
      rcases eq_or_isProperSubterm_of_mem_subterms hw with heqw | hprop
      · exfalso
        obtain ⟨hτ', hvw⟩ := Sigma.mk.inj_iff.mp heqw
        subst hτ'
        rw [eq_of_heq hpw, eq_of_heq hvw] at hsub'
        exact absurd (Term.size_lt_of_isProperSubterm hsub') (lt_irrefl _)
      · exact hprop
    · exact Or.inr (Or.inl ⟨⟨υ, p⟩, Set.mem_biUnion hRmem (Or.inr htgt), rfl⟩)
  · by_cases hfix : synRep e (v i) = v i
    · -- the replacement fixes the value: `tz` is one of its variables, stratification covers it
      rw [hfix] at hz
      have hzv : (⟨τz, tz⟩ : Sigma α) ∈ Val.vars v := by
        simp only [Val.vars, Set.mem_iUnion, Finset.mem_coe]
        exact ⟨i, hz⟩
      obtain ⟨pc, hcov, hprec⟩ := xPrec_of_xRuleOk hwf (hstrat _ hruleΓ) hzv
      obtain ⟨s₀, hit₀, hzs₀⟩ := exists_ded_of_xCovers hcov
      obtain ⟨y, rfl⟩ := hpre.varRhs _ hit₀
      have hzy : (⟨τz, tz⟩ : Sigma α) = ⟨pc.1, y⟩ := by
        simp only [Val.vars, Set.mem_iUnion, Finset.mem_coe] at hzs₀
        obtain ⟨j, hj⟩ := hzs₀
        simpa using hj
      obtain ⟨hτz, hty⟩ := Sigma.mk.inj_iff.mp hzy
      subst hτz
      obtain rfl := eq_of_heq hty
      have hleg : ↑(Term.var pc.2 : Term S α pc.1).varFinset ⊆ xPars Γ ∪ xDed Γ := by
        rw [Term.varFinset_var]
        intro w hw
        rw [Finset.coe_singleton, Set.mem_singleton_iff] at hw
        subst hw
        exact Or.inr (mem_xDed_of_xCovers hcov)
      have hmemT : XItem.ded pc.2 (Val.isubst (diag μ) (fun _ : ι => Term.var tz))
          ∈ xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ :=
        mem_ded_narrowing hnar hit₀ fun j => synRep_var tz
      have hval : Val.isubst (diag μ) (fun _ : ι => Term.var tz) = fun _ : ι => μ pc.1 tz := by
        funext j
        rw [isubst_diag_apply]
        simp
      rw [hval] at hmemT
      rcases eq_or_isProperSubterm_of_mem_subterms hq with heqq | hprop
      · exfalso
        obtain ⟨hτq, hqq⟩ := Sigma.mk.inj_iff.mp heqq
        subst hτq
        refine hno₃ (Term.var pc.2) (hprecT _ M₀ hleg hprec) ?_
        refine XDed.fact (Or.inl ⟨pc.2, rfl, ?_⟩)
        have h2 : (fun _ : ι => μ pc.1 tz) = fun _ : ι => u := by
          funext j
          exact (eq_of_heq hqq).symm
        rw [← h2]
        exact hmemT
      · exact absurd hprop (hno₂ pc.1 pc.2 _ hmemT (hprecT _ M₀ hleg hprec) i)
    · -- the replacement moves the value: the redex is a node of it, and the unifier is closed
      have hredex : t₀ ∈ (v i).subterms := mem_subterms_of_synRep_ne (v i) hfix
      have hsubv : ∀ {τx : S.Srt} {tx : Term S α τx},
          IsProperSubterm tx (Term.app e.head rfl e.args) → IsProperSubterm tx (v i) := by
        intro τx tx hx
        rcases eq_or_isProperSubterm_of_mem_subterms hredex with heqv | hp'
        · rw [ht₀def] at heqv
          obtain ⟨hτv, hvv⟩ := Sigma.mk.inj_iff.mp heqv
          subst hτv
          rw [← eq_of_heq hvv]
          exact hx
        · rw [ht₀def] at hp'
          exact hx.trans hp'
      by_cases hzz : μ τz tz = Term.var tz
      · rw [hzz, Term.subterms_var, Set.mem_singleton_iff] at hq
        obtain ⟨hτ, hqv⟩ := Sigma.mk.inj_iff.mp hq
        subst hτ
        rcases Finset.mem_union.mp (varFinset_synRep_subset (v i) hz) with hcase | hcase
        · refine hmain _ (Term.var tz) ?_ ?_
          · rcases eq_or_isProperSubterm_of_mem_subterms
              (Term.var_mem_subterms (t := v i) hcase) with heqv | hprop
            · exfalso
              obtain ⟨hτv, hvv⟩ := Sigma.mk.inj_iff.mp heqv
              subst hτv
              rw [← eq_of_heq hvv, synRep_var] at hfix
              exact hfix rfl
            · exact hprop
          · rw [synRep_var, Term.subst_var, hzz, eq_of_heq hqv]
        · refine Or.inr (Or.inl ⟨⟨_, Term.var tz⟩, ?_, ?_⟩)
          · exact Set.mem_biUnion hRmem (Or.inr (Term.var_mem_subterms hcase))
          · simp only [Term.subst_var, hzz, eq_of_heq hqv]
      · obtain ⟨⟨τw, tw⟩, hw, hweq⟩ := MguClosed.of_mgu hmgu ⟨τz, tz⟩ hzz _ hq
        obtain ⟨hτ, huw⟩ := Sigma.mk.inj_iff.mp hweq
        subst hτ
        obtain ⟨e', he, hwe⟩ := Set.mem_iUnion₂.mp hw
        obtain rfl := List.mem_singleton.mp he
        rcases hwe with hc | hc
        · rcases eq_or_isProperSubterm_of_mem_subterms hc with heqw | hprop
          · obtain ⟨hτw', hww⟩ := Sigma.mk.inj_iff.mp heqw
            subst hτw'
            refine Or.inr (Or.inl ⟨⟨S.resSort e.head, l⟩,
              Set.mem_biUnion hRmem (Or.inl (Term.self_mem_subterms _)), ?_⟩)
            simp only [eq_of_heq huw, eq_of_heq hww]
            exact congrArg (fun t' => (⟨S.resSort e.head, t'⟩ : STerm S α))
              (hmgu.unifies _ (List.mem_cons_self ..)).symm
          · have hrfw : RedexFree e tw := by
              intro w' hw' hmw'
              rw [eq_redex_of_matches hmw'] at hw'
              have h1 := Term.size_le_of_mem_subterms hw'
              have h2 := Term.size_lt_of_isProperSubterm hprop
              have h3 : (Term.app e.head rfl e.args).size
                  = (Rule.lhs (⟨S.resSort e.head,
                      (Term.app e.head rfl e.args, l)⟩ : Rule S α)).size := rfl
              dsimp only at h1 h2
              omega
            refine hmain _ tw (hsubv hprop) ?_
            simp only [synRep_eq_of_redexFree hrfw, eq_of_heq huw]
        · exact Or.inr (Or.inl ⟨⟨_, tw⟩, Set.mem_biUnion hRmem (Or.inl hc),
            by simp only [eq_of_heq huw]⟩)

/-- **§4.6's per-phase inequality at a `Narrowing`, which is the last case.** The step carries the
secrets along its own map, so the third component is read along that map: what it pays for is the
nodes of `ℛ` the unifier instantiates and, twice, the source nodes the replacement moves — once as
targets that are no image of a secret, once as sources whose level may rise — and those are
narrowable, so there are at most `narr(Σ)` of them. Every other secret keeps its level
(`xLevel_le_narrowing_of_redexFree`). So

```
ℓ(Σ') ≤ ℓ(Σ) + (|ℛ|_st + 2·narr(Σ))·(k₀+1)
```

with every quantity read at the input, `narr` never rising and `k₀` being an invariant. -/
theorem xLevelSum_le_narrowing [Kinds S] [DecidableEq (Sigma α)] [Finite ι] [Subsingleton ι]
    {R' : Rules S α} {l : Term S α (S.resSort e.head)} {Γ Γ₁ : XSystem S α ι} {i : ι}
    (hR' : R'.Finite)
    (hwf : XSysWF Γ) (hwf' : XSysWF (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ))
    (hstrat : XStrat Γ) (hpre : XPreResolved Γ)
    (hRmem : (⟨S.resSort e.head, l, e.target⟩ : Rule S α) ∈ R')
    (hnar : List.Forall₂ (XItem.Narrows e) Γ Γ₁)
    (ht₀ : (⟨S.resSort e.head, Term.app e.head rfl e.args⟩ : STerm S α) ∈ xNarrSet R Γ i)
    (hmgu : Mgu μ [(⟨S.resSort e.head, Term.app e.head rfl e.args, l⟩ : Rule S α)]) :
    xLevelSum R (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ)
      ≤ xLevelSum R Γ + ((xStRules R').ncard + 2 * xNarr R Γ i) * (nPars Γ + 1) := by
  classical
  have hfinN : (xNarrSet R Γ i).Finite := xNarrSet_finite Γ i
  have hfinR : (xStRules R').Finite := xStRules_finite hR'
  refine le_trans (xLevelSum_le_add_of_map
    (g := fun q : STerm S α => (⟨q.1, (synRep e q.2).subst μ⟩ : STerm S α))
    (T := ((fun w : STerm S α => (⟨w.1, w.2.subst μ⟩ : STerm S α)) '' xStRules R')
      ∪ ((fun q : STerm S α => (⟨q.1, (synRep e q.2).subst μ⟩ : STerm S α))
          '' xNarrSet R Γ i))
    (U := xNarrSet R Γ i) ((hfinR.image _).union (hfinN.image _)) hfinN
    (xSecrSet_narrowing_subset hwf hwf' hstrat hpre hRmem hnar ht₀ hmgu) ?_) ?_
  · intro q hq hqU
    obtain ⟨τ₀r, M₀, v, hruleΓ, ⟨j₀, hsub⟩, -, -⟩ := hq
    rw [Subsingleton.elim j₀ i] at hsub
    have hqst : q ∈ xSt Γ i :=
      mem_xSt_of_mem_subterms (q := (⟨τ₀r, v i⟩ : STerm S α))
        (mem_xSt_of_mem_measVals hruleΓ
          (by rw [XItem.measVals]; exact List.mem_singleton_self _) i)
        (mem_subterms_of_isProperSubterm hsub)
    have hrf : RedexFree e q.2 := by
      by_contra hc
      exact hqU (mem_xNarrSet_of_mem_subterms hqst ht₀ (mem_subterms_of_not_redexFree hc))
    rw [synRep_eq_of_redexFree hrf]
    exact xLevel_le_narrowing_of_redexFree i hwf hwf' hnar hrf
  · rw [nPars_narrowing hnar]
    refine Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _
    have h1 := Set.ncard_union_le
      ((fun w : STerm S α => (⟨w.1, w.2.subst μ⟩ : STerm S α)) '' xStRules R')
      ((fun q : STerm S α => (⟨q.1, (synRep e q.2).subst μ⟩ : STerm S α)) '' xNarrSet R Γ i)
    have h2 := Set.ncard_image_le (f := fun w : STerm S α =>
      (⟨w.1, w.2.subst μ⟩ : STerm S α)) hfinR
    have h3 := Set.ncard_image_le (f := fun q : STerm S α =>
      (⟨q.1, (synRep e q.2).subst μ⟩ : STerm S α)) hfinN
    rw [xNarr]
    omega

/-- **Every node a `Narrowing` leaves is the image of a node of the source, or a node of `ℛ`.**
The image is by the step's own map — the replacement followed by the unifier — and this is the
set-level statement the size clause counts (`ncard_xStSys_le_narrowing`) and §4.6's last case reads
the secrets along. Beside the narrow bound's ingredients it needs exactly one more thing, and the
thesis' one-line justification (procedure.tex:6952–6955, marked with a query of its own) does not
name it: `prop:inv_calN`, which keeps the records inside `st(𝒩)` and so inside the part the redex
is excluded from. -/
theorem xStSys_narrowing_subset [Finite ι] [Subsingleton ι]
    {l : Term S α (S.resSort e.head)} {Γ Γ₁ : XSystem S α ι} {i : ι}
    (hRmem : (⟨S.resSort e.head, l, e.target⟩ : Rule S α) ∈ R)
    (hnar : List.Forall₂ (XItem.Narrows e) Γ Γ₁)
    (ht₀ : (⟨S.resSort e.head, Term.app e.head rfl e.args⟩ : STerm S α) ∈ xSt Γ i)
    (hok : XNpsOk Γ)
    (hnorm : (⟨S.resSort e.head, Term.app e.head rfl e.args⟩ : STerm S α) ∉ xStNorm Γ i)
    (hxsupp : ∀ p ∈ xs, μ p.1 p.2 ≠ Term.var p.2)
    (hmgu : Mgu μ [(⟨S.resSort e.head, Term.app e.head rfl e.args, l⟩ : Rule S α)]) :
    xStSys (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ) i ⊆
      (fun w : STerm S α => (⟨w.1, w.2.subst μ⟩ : STerm S α)) ''
        (((fun w : STerm S α => (⟨w.1, synRep e w.2⟩ : STerm S α)) '' xStSys Γ i)
          ∪ xStRules R) := by
  classical
  have hnarf : ∀ w : STerm S α, SynReplaces e w.2 (synRep e w.2) :=
    fun w => synReplaces_synRep e w.2
  set t₀ : STerm S α := ⟨S.resSort e.head, Term.app e.head rfl e.args⟩ with ht₀def
  set W : Set (STerm S α) :=
    ((fun w : STerm S α => (⟨w.1, synRep e w.2⟩ : STerm S α)) '' xStSys Γ i) ∪ xStRules R with hW
  -- the replacement fixes every node the redex does not sit inside
  have hfix : ∀ w : STerm S α, t₀ ∉ w.2.subterms →
      (⟨w.1, synRep e w.2⟩ : STerm S α) = w := fun w hw => by
    change (⟨w.1, synRep e w.2⟩ : STerm S α) = ⟨w.1, w.2⟩
    rw [Replaces.unique (hnarf w) (synReplaces_self_of_not_mem_subterms hw)]
  -- so it fixes every node of `𝒩`, the rule's side condition keeping the redex out of it …
  have hold : ∀ w ∈ xStNorm Γ i, w ∈ W := fun w hw =>
    Or.inl ⟨w, by rw [xStSys_eq_union]; exact Or.inl (Or.inr hw),
      hfix w fun hc => hnorm (mem_xStNorm_of_mem_subterms hw hc)⟩
  -- … and every node smaller than the redex, in particular every proper node of it
  have hsmall : ∀ w ∈ t₀.2.subterms, w.2.size < t₀.2.size → w ∈ W := fun w hw hlt =>
    Or.inl ⟨w, xSt_subset_xStSys Γ i (mem_xSt_of_mem_subterms ht₀ hw), hfix w fun hc => by
      have h1 := Term.size_le_of_mem_subterms hc
      omega⟩
  have hsub : xStSys (Γ₁ ++ xNorms e) i ⊆ W := by
    rw [xStSys_append]
    rintro q (hq | hq)
    · obtain ⟨w', hw', hqw⟩ := Set.mem_iUnion₂.mp hq
      rcases exists_sysVals_of_forall₂_narrows hnar w' hw' with ⟨w, hw, hall⟩ | hc | ⟨x, hc⟩
      · rcases mem_subterms_of_replaces (hall i) q hqw with ⟨p, hp, p', hrep, rfl⟩ | hc
        · refine Or.inl ⟨p, xSt_subset_xStSys Γ i
            (mem_xSt_of_mem_subterms (mem_xSt_of_mem_flatMap hw i) hp), ?_⟩
          change (⟨p.1, synRep e p.2⟩ : STerm S α) = ⟨p.1, p'⟩
          rw [Replaces.unique (hnarf p) hrep]
        · exact Or.inr (Set.mem_biUnion hRmem (Or.inr hc))
      · exact hold q (mem_xStNorm_of_mem_subterms
          (mem_xStNorm_of_mem_xNormVals (Γ := Γ) hc i) hqw)
      · exact hold q (xStSol_subset_xStNorm hok (mem_xStSol_of_mem_subterms
          (mem_xStSol_of_mem_xSolVals (Γ := Γ) ⟨x, hc⟩ i) hqw))
    · obtain ⟨w', hw', hqw⟩ := Set.mem_iUnion₂.mp hq
      obtain ⟨k, rfl⟩ := mem_flatMap_sysVals_xNorms e w' hw'
      have hargs : (⟨S.argSort e.head k, e.args k⟩ : STerm S α) ∈ t₀.2.subterms := by
        rw [ht₀def, Term.subterms_app]
        exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨k, Term.self_mem_subterms _⟩)
      have hlt : (e.args k).size < t₀.2.size :=
        Term.size_lt_of_isProperSubterm (IsProperSubterm.direct rfl e.args k)
      refine hsmall q (Term.subterms_subset hargs hqw) ?_
      exact lt_of_le_of_lt (Term.size_le_of_mem_subterms hqw) hlt
  -- a node of the redex is one of the system's, bar the redex itself, which the unifier identifies
  -- with the rule's left-hand side
  have hredex : ∀ w ∈ t₀.2.subterms,
      w ∈ W ∨ (⟨w.1, w.2.subst μ⟩ : STerm S α) = ⟨S.resSort e.head, l.subst μ⟩ := by
    rintro ⟨υ, t⟩ hw
    rcases subOrSelf_of_mem_subterms hw with _ | hprop
    · exact Or.inr (congrArg (fun t' => (⟨S.resSort e.head, t'⟩ : STerm S α))
        (hmgu.unifies _ (List.mem_cons_self ..)))
    · exact Or.inl (hsmall _ hw (Term.size_lt_of_isProperSubterm hprop))
  have hcl : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 → ∀ q ∈ (μ x.1 x.2).subterms,
      q ∈ (fun w : STerm S α => (⟨w.1, w.2.subst μ⟩ : STerm S α)) '' W := by
    intro x hx q hq
    obtain ⟨w, hw, rfl⟩ := MguClosed.of_mgu hmgu x hx q hq
    obtain ⟨e', he, hwe⟩ := Set.mem_iUnion₂.mp hw
    obtain rfl := List.mem_singleton.mp he
    rcases hwe with hc | hc
    · rcases hredex w hc with hc' | hc'
      · exact ⟨w, hc', rfl⟩
      · exact ⟨⟨S.resSort e.head, l⟩, Or.inr (Set.mem_biUnion hRmem
          (Or.inl (Term.self_mem_subterms _))), hc'.symm⟩
    · exact ⟨w, Or.inr (Set.mem_biUnion hRmem (Or.inl hc)), rfl⟩
  have hvar : ∀ p ∈ xs, μ p.1 p.2 = Term.var p.2 →
      (⟨p.1, Term.var p.2⟩ : STerm S α) ∈ W := fun p hp hfix => absurd hfix (hxsupp p hp)
  rw [xStSys_append]
  exact Set.union_subset (xStSys_substFo_subset_image_of_mem hsub hcl)
    (xStSys_xRecordsFo_subset hcl hvar)

/-- **So `Narrowing` adds at most `st(ℛ)`-many nodes to the thesis' dag**, which is
`lem:term_princ`'s third conclusion at the rule and at the size the thesis defines. It is also the
`Narrowing` half of clause (3) of `lem:term_raffine`. -/
theorem ncard_xStSys_le_narrowing [Finite ι] [Subsingleton ι]
    {l : Term S α (S.resSort e.head)} {Γ Γ₁ : XSystem S α ι} {i : ι} (hR : R.Finite)
    (hRmem : (⟨S.resSort e.head, l, e.target⟩ : Rule S α) ∈ R)
    (hnar : List.Forall₂ (XItem.Narrows e) Γ Γ₁)
    (ht₀ : (⟨S.resSort e.head, Term.app e.head rfl e.args⟩ : STerm S α) ∈ xSt Γ i)
    (hok : XNpsOk Γ)
    (hnorm : (⟨S.resSort e.head, Term.app e.head rfl e.args⟩ : STerm S α) ∉ xStNorm Γ i)
    (hxsupp : ∀ p ∈ xs, μ p.1 p.2 ≠ Term.var p.2)
    (hmgu : Mgu μ [(⟨S.resSort e.head, Term.app e.head rfl e.args, l⟩ : Rule S α)]) :
    (xStSys (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ) i).ncard
      ≤ (xStSys Γ i).ncard + (xStRules R).ncard := by
  classical
  have hfin : (((fun w : STerm S α => (⟨w.1, synRep e w.2⟩ : STerm S α)) '' xStSys Γ i)
      ∪ xStRules R).Finite := ((xStSys_finite Γ i).image _).union (xStRules_finite hR)
  refine le_trans (Set.ncard_le_ncard
    (xStSys_narrowing_subset hRmem hnar ht₀ hok hnorm hxsupp hmgu) (hfin.image _)) ?_
  refine le_trans (Set.ncard_image_le hfin) (le_trans (Set.ncard_union_le _ _) ?_)
  exact Nat.add_le_add_right (Set.ncard_image_le (xStSys_finite Γ i)) _

/-- **The same with the step's rule taken from the closure**, which is the form §4.6's count is
read at: the inequality is applied at the **singleton** rule set holding the fresh copy — all the
statement above asks of a rule set — and the copy's own dag is bounded by `|ℛ|_st`, a renaming
putting no node a rule does not have
(`ncard_subterms_le_xStRules_of_mem_renClosureInj`, `PLAN-CH4.md`'s finding 144). -/
theorem xLevelSum_le_narrowing_renClosureInj [Kinds S] [DecidableEq (Sigma α)] [Finite ι]
    [Subsingleton ι] {l : Term S α (S.resSort e.head)} {Γ Γ₁ : XSystem S α ι} {i : ι}
    (hR : R.Finite)
    (hwf : XSysWF Γ) (hwf' : XSysWF (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ))
    (hstrat : XStrat Γ) (hpre : XPreResolved Γ)
    (hRmem : (⟨S.resSort e.head, l, e.target⟩ : Rule S α) ∈ renClosureInj R)
    (hnar : List.Forall₂ (XItem.Narrows e) Γ Γ₁)
    (ht₀ : (⟨S.resSort e.head, Term.app e.head rfl e.args⟩ : STerm S α) ∈ xNarrSet R Γ i)
    (hmgu : Mgu μ [(⟨S.resSort e.head, Term.app e.head rfl e.args, l⟩ : Rule S α)]) :
    xLevelSum R (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ)
      ≤ xLevelSum R Γ + ((xStRules R).ncard + 2 * xNarr R Γ i) * (nPars Γ + 1) := by
  refine le_trans (xLevelSum_le_narrowing
    (R' := ({⟨S.resSort e.head, l, e.target⟩} : Rules S α)) (Set.finite_singleton _) hwf hwf'
    hstrat hpre rfl hnar ht₀ hmgu) (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (Nat.add_le_add_right ?_ _)) _)
  rw [xStRules_singleton]
  exact ncard_subterms_le_xStRules_of_mem_renClosureInj hR hRmem

end Narrowing

/-! ## `lem:term_preres`'s size clause at the thesis' own size

The priority rules raise no component, the size included (`XTermPre.st`), and the same holds at the
wide reading. Three of the four add no value at all — `Coalesce` and `Discard` replace an item by
one that carries none, `Imitate` adds the arguments of the term it takes apart — and the fourth,
`Project`, substitutes and records, which is `ncard_xStSys_le_of_subset` with the unifier read
through `xMguClosed_of_project`.
-/

/-- **Nor does `Discard`**: the equation it leaves in the rule's place carries no value. -/
theorem ncard_xStSys_le_discard [Finite ι] {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt}
    {M N : Term S α τ} {t : Val S α ι τ} {i : ι} :
    (xStSys (Γ₁ ++ XItem.eqn ([] : List (Sigma α)) N M :: Γ₂) i).ncard
      ≤ (xStSys (Γ₁ ++ XItem.know M t :: Γ₂) i).ncard := by
  refine Set.ncard_le_ncard (xStSys_mono_of_items fun it hit => ?_) (xStSys_finite _ i)
  simp only [List.mem_append, List.mem_cons] at hit
  rcases hit with hc | rfl | hc
  · exact Or.inl (by simp only [List.mem_append, List.mem_cons]; tauto)
  · exact Or.inr rfl
  · exact Or.inl (by simp only [List.mem_append, List.mem_cons]; tauto)

section Prio

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α}

/-- **A pre-resolution step does not raise the thesis' size.** -/
theorem ncard_xStSys_le_of_xStep [Finite ι] [Subsingleton ι] {Γ Δ : XSystem S α ι} {i : ι}
    (hstep : XStep Γ (some Δ)) : (xStSys Δ i).ncard ≤ (xStSys Γ i).ncard := by
  cases hstep with
  | @coalesce Γ₁ Γ₂ Γ₃ τ X₁ X₂ t hne =>
    refine Set.ncard_le_ncard ?_ (xStSys_finite _ i)
    rw [xStSys_xSubstSo]
    refine xStSys_mono_of_items fun it hit => ?_
    simp only [List.mem_append, List.mem_cons] at hit
    rcases hit with hc | rfl | hc | rfl | hc
    · exact Or.inl (by simp only [List.mem_append, List.mem_cons]; tauto)
    · exact Or.inl (by simp only [List.mem_append, List.mem_cons]; tauto)
    · exact Or.inl (by simp only [List.mem_append, List.mem_cons]; tauto)
    · exact Or.inr rfl
    · exact Or.inl (by simp only [List.mem_append, List.mem_cons]; tauto)
  | @imitate Γ₁ Γ₂ τ X f hf hpub Xs ts hXs hXsnd =>
    set Γ : XSystem S α ι :=
      Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun k => ts k j) :: Γ₂ with hΓ
    have hded : XItem.ded X (fun j => Term.app f hf fun k => ts k j) ∈ Γ := by
      rw [hΓ]; exact List.mem_append_right _ (List.mem_cons_self ..)
    have hargs : ∀ k : Fin (S.arity f),
        (⟨S.argSort f k, ts k i⟩ : STerm S α) ∈ xStSys Γ i := by
      intro k
      refine mem_xStSys_of_mem_subterms (mem_xStSys_of_mem_flatMap
        (q := (⟨τ, fun j => Term.app f hf fun k => ts k j⟩ : XVal S α ι))
        (List.mem_flatMap.mpr ⟨_, hded, by simp [XItem.sysVals]⟩) i) ?_
      rw [Term.subterms_app]
      exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨k, Term.self_mem_subterms _⟩)
    refine Set.ncard_le_ncard ?_ (xStSys_finite _ i)
    rw [xStSys_xSubstSo]
    refine xStSys_mono_of_mem fun q hq => ?_
    obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp hq
    simp only [List.mem_append, List.mem_cons, List.mem_ofFn] at hit
    rcases hit with (hc | ⟨k, rfl⟩) | rfl | hc
    · exact mem_xStSys_of_mem_flatMap (List.mem_flatMap.mpr ⟨it,
        by rw [hΓ]; exact List.mem_append_left _ hc, hqit⟩) i
    · obtain rfl : q = ⟨S.argSort f k, ts k⟩ := by simpa [XItem.sysVals] using hqit
      exact hargs k
    · exact absurd hqit (by simp [XItem.sysVals])
    · exact mem_xStSys_of_mem_flatMap (List.mem_flatMap.mpr ⟨it,
        by rw [hΓ]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hc), hqit⟩) i
  | @project Γ₁ Γ₂ τ X t M f hf ts μ xs hrule hleg hX hcovt hunif hμ hsupp hxs hxsnd hxsfresh
      hμimg hμvars hmgu =>
    set Γ : XSystem S α ι :=
      Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun k => ts k j) :: Γ₂ with hΓ
    have hmemt : (⟨τ, t⟩ : XVal S α ι) ∈ Γ.flatMap XItem.sysVals :=
      List.mem_flatMap.mpr ⟨XItem.know M t, hrule, by simp [XItem.sysVals]⟩
    have hmemc : (⟨τ, fun j => Term.app f hf fun k => ts k j⟩ : XVal S α ι) ∈
        Γ.flatMap XItem.sysVals :=
      List.mem_flatMap.mpr ⟨_, by rw [hΓ]; exact List.mem_append_right _ (List.mem_cons_self ..),
        by simp [XItem.sysVals]⟩
    refine ncard_xStSys_le_of_subset
      (image_mono_of_subset (xSt_subset_xStSys Γ i) (xMguClosed_of_project hrule hmgu))
      (fun p hp _ => ?_) ?_
    · rcases hxs p hp with hc | hc
      · obtain ⟨i', hi'⟩ := Set.mem_iUnion.mp hc
        rw [Subsingleton.elim i' i] at hi'
        exact mem_xStSys_of_mem_subterms (mem_xStSys_of_mem_flatMap hmemt i)
          (Term.var_mem_subterms (Finset.mem_coe.mp hi'))
      · obtain ⟨i', hi'⟩ := Set.mem_iUnion.mp hc
        rw [Subsingleton.elim i' i] at hi'
        exact mem_xStSys_of_mem_subterms (mem_xStSys_of_mem_flatMap hmemc i)
          (Term.var_mem_subterms (Finset.mem_coe.mp hi'))
    · rw [xStSys_xSubstSo]
      refine xStSys_mono_of_items fun it hit => ?_
      simp only [List.mem_append, List.mem_cons] at hit
      rcases hit with hc | rfl | hc
      · exact Or.inl (by rw [hΓ]; exact List.mem_append_left _ hc)
      · exact Or.inr rfl
      · exact Or.inl (by rw [hΓ]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hc))

/-- **So a priority step does not**, and neither does a whole run of them — which is the tail
`lem:term_princ` composes each case with. -/
theorem ncard_xStSys_le_of_prioStep [Finite ι] [Subsingleton ι] {Γ Δ : XSystem S α ι} {i : ι}
    (hstep : XPrioStep Γ Δ) : (xStSys Δ i).ncard ≤ (xStSys Γ i).ncard := by
  cases hstep with
  | pre h => exact ncard_xStSys_le_of_xStep h
  | discard hded hN hprec => exact ncard_xStSys_le_discard

theorem ncard_xStSys_le_of_prioStar [Finite ι] [Subsingleton ι] {Γ Γ' : XSystem S α ι} {i : ι}
    (hrun : XPrioStar Γ Γ') : (xStSys Γ' i).ncard ≤ (xStSys Γ i).ncard := by
  induction hrun with
  | refl => exact le_rfl
  | tail hrun hstep ih => exact le_trans (ncard_xStSys_le_of_prioStep hstep) ih

end Prio

/-! ## And `lem:term_princ`'s size clause along a whole phase

The four rules above and the priority run compose, exactly as `ncard_xSt_le_of_phase` composes the
narrow ones. One datum the narrow bound never needed has to be supplied: that the records a step
writes are records of the unifier's **support**, `σ` keeping no `x ↦ x`. The thesis builds that into
the notation (`supp(σ)σ`, procedure.tex:5963) and the development gets it from Definition 4.1's own
condition on `σ` — a record `x ↦ x` would be a value mentioning a resolved variable, which
`XSigmaOk` forbids. So the premise is an invariant, not a new assumption.
-/

section Records

variable [DecidableEq (Sigma α)]

/-- **`σ` records only its support**: §4.1's separation of the kinds of variable asks that no value
of the system mention a variable the system binds, and a record `x ↦ x` is a value mentioning the
variable its own item binds. So the thesis' notation `supp(σ)σ` is an invariant here, not an extra
assumption — which is what the size clause needs of the records. -/
theorem ne_var_of_mem_xs_of_sep [Nonempty ι] {L : XSystem S α ι} {μ : Subst S α α}
    {xs : List (Sigma α)}
    (hsep : ∀ p ∈ xValVars (L ++ xRecordsFo (ι := ι) xs μ),
      p ∉ xIntro (L ++ xRecordsFo (ι := ι) xs μ)) :
    ∀ p ∈ xs, μ p.1 p.2 ≠ Term.var p.2 := by
  intro p hp hc
  have hitem : XItem.solFo p.2 (fun _ : ι => μ p.1 p.2) ∈ L ++ xRecordsFo (ι := ι) xs μ :=
    List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  refine hsep p (Set.mem_biUnion hitem ?_) (Set.mem_biUnion hitem ?_)
  · rw [XItem.valVars]
    refine Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, ?_⟩
    rw [hc]
    simp
  · exact (rfl : XItem.bound (XItem.solFo p.2 (fun _ : ι => μ p.1 p.2)) = some p)

end Records

section Phase

variable [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] [Finite ι] {R : Rules S α}
  {Z : (q : Sigma (Hole S α)) → α q.1}

/-- **`lem:term_princ`'s third conclusion at the size the thesis defines**: along the phase the
whole dag — the frame, the constraints, the normality conditions and the records — rises by at most
`|ℛ|_st`. This is `ncard_xSt_le_of_phase` read at `xStSys`; the narrow statement is the sub-dag
version of it, and §4.6 is where the difference between them matters. -/
theorem ncard_xStSys_le_of_phase [Nonempty ι] (i : ι) (hR : R.Finite)
    {Γ Θ Δ Δ' : XSystem S α ι} (hside : XTermSide R i Γ Θ Δ Δ') (hok : XSysOk Γ)
    (hoktgt : XSysOk Θ) (hphase : XPreStar Θ Δ) (hdis : XDiscardStar Δ Δ') :
    (xStSys Δ' i).ncard ≤ (xStSys Γ i).ncard + (xStRules R).ncard := by
  refine le_trans (ncard_xStSys_le_of_prioStar
    (hphase.toPrioStar.trans hdis.toPrioStar)) ?_
  cases hside with
  | narrowing hRmem hmgu hnar ht₀ hsupp hrm =>
    exact ncard_xStSys_le_narrowing hR hRmem hnar ht₀.1 hok.nps ht₀.2.1
      (ne_var_of_mem_xs_of_sep hoktgt.sep) hmgu
  | @constrain Γ₁ Γ₂ _ _ τ u v μ xs hmgu hsupp =>
    refine le_trans (ncard_xStSys_le_constrain (xMguClosed_of_mgu ?_ ?_ hmgu)
      (ne_var_of_mem_xs_of_sep hoktgt.sep)) (Nat.le_add_right _ _)
    · exact mem_xSt_of_mem_measVals (q := ⟨τ, u⟩)
        (List.mem_append_right _ (List.mem_cons_self ..)) (by simp [XItem.measVals]) i
    · exact mem_xSt_of_mem_measVals (q := ⟨τ, v⟩)
        (List.mem_append_right _ (List.mem_cons_self ..)) (by simp [XItem.measVals]) i
  | @relate Γ _ _ τ X₀ M₀ t₀ hrule hX₀ =>
    refine le_trans (Set.ncard_le_ncard ?_ (xStSys_finite Γ i)) (Nat.le_add_right _ _)
    refine xStSys_mono_of_mem fun q hq => ?_
    obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp hq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with hc | rfl | rfl | rfl
    · exact mem_xStSys_of_mem_flatMap (List.mem_flatMap.mpr ⟨it, hc, hqit⟩) i
    · obtain rfl : q = (⟨τ, t₀⟩ : XVal S α ι) := by simpa [XItem.sysVals] using hqit
      exact mem_xStSys_of_mem_flatMap
        (List.mem_flatMap.mpr ⟨XItem.know M₀ t₀, hrule, by simp [XItem.sysVals]⟩) i
    · exact absurd hqit (by simp [XItem.sysVals])
    · obtain rfl : q = (⟨τ, t₀⟩ : XVal S α ι) := by simpa [XItem.sysVals] using hqit
      exact mem_xStSys_of_mem_flatMap
        (List.mem_flatMap.mpr ⟨XItem.know M₀ t₀, hrule, by simp [XItem.sysVals]⟩) i
  | context₂ d hproper hRmem hmgu hrules hunif hsupp hxs hqfresh hYnew hsuppl hzone =>
    exact ncard_xStSys_le_context₂ d hR hRmem hrules (ne_var_of_mem_xs_of_sep hoktgt.sep) hmgu
  | context₁ d hproper hRmem hmgu hr hrules hsame hunif hsupp hxs hqfresh hYnew hμimg hsuppl
      hadded hzone _ _ =>
    exact ncard_xStSys_le_context₁ d hR hRmem hrules (ne_var_of_mem_xs_of_sep hoktgt.sep) hmgu

/-- **`lem:term_princ`'s size clause with the step's rule taken from the closure**, which is
finding 144's decoupling at the clause §4.6 reads: the step fires at a *fresh copy* of a rule of
`ℛ`, and the bound stays `|ℛ|_st`, read at the finite `ℛ` itself.

The three branches that name a rule are applied at the **singleton** rule set holding the copy —
which is all those statements ask of a rule set, the copy being the only rule they read — and
`xStRules_singleton` then turns their bound into the copy's own dag, which
`ncard_subterms_le_xStRules_of_mem_renClosureInj` bounds by `|ℛ|_st`: a renaming puts no node a
rule does not have. The other two branches never name a rule and pay nothing. -/
theorem ncard_xStSys_le_of_phase_renClosureInj [Nonempty ι] (i : ι) (hR : R.Finite)
    {Γ Θ Δ Δ' : XSystem S α ι} (hside : XTermSideW (renClosureInj R) i Γ Θ Δ Δ') (hok : XSysOk Γ)
    (hoktgt : XSysOk Θ) (hphase : XPreStar Θ Δ) (hdis : XDiscardStar Δ Δ') :
    (xStSys Δ' i).ncard ≤ (xStSys Γ i).ncard + (xStRules R).ncard := by
  refine le_trans (ncard_xStSys_le_of_prioStar
    (hphase.toPrioStar.trans hdis.toPrioStar)) ?_
  cases hside with
  | @narrowing Γ Γ₁ _ _ e l μ xs hRmem hmgu hnar ht₀ hsupp hrm =>
    refine le_trans (ncard_xStSys_le_narrowing
      (R := ({⟨S.resSort e.head, l, e.target⟩} : Rules S α)) (Set.finite_singleton _) rfl hnar
      ht₀.1 hok.nps ht₀.2.1 (ne_var_of_mem_xs_of_sep hoktgt.sep) hmgu) ?_
    rw [xStRules_singleton]
    exact Nat.add_le_add_left (ncard_subterms_le_xStRules_of_mem_renClosureInj hR hRmem) _
  | @constrain Γ₁ Γ₂ _ _ τ u v μ xs hmgu hsupp =>
    refine le_trans (ncard_xStSys_le_constrain (xMguClosed_of_mgu ?_ ?_ hmgu)
      (ne_var_of_mem_xs_of_sep hoktgt.sep)) (Nat.le_add_right _ _)
    · exact mem_xSt_of_mem_measVals (q := ⟨τ, u⟩)
        (List.mem_append_right _ (List.mem_cons_self ..)) (by simp [XItem.measVals]) i
    · exact mem_xSt_of_mem_measVals (q := ⟨τ, v⟩)
        (List.mem_append_right _ (List.mem_cons_self ..)) (by simp [XItem.measVals]) i
  | @relate Γ _ _ τ X₀ M₀ t₀ hrule hX₀ =>
    refine le_trans (Set.ncard_le_ncard ?_ (xStSys_finite Γ i)) (Nat.le_add_right _ _)
    refine xStSys_mono_of_mem fun q hq => ?_
    obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp hq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with hc | rfl | rfl | rfl
    · exact mem_xStSys_of_mem_flatMap (List.mem_flatMap.mpr ⟨it, hc, hqit⟩) i
    · obtain rfl : q = (⟨τ, t₀⟩ : XVal S α ι) := by simpa [XItem.sysVals] using hqit
      exact mem_xStSys_of_mem_flatMap
        (List.mem_flatMap.mpr ⟨XItem.know M₀ t₀, hrule, by simp [XItem.sysVals]⟩) i
    · exact absurd hqit (by simp [XItem.sysVals])
    · obtain rfl : q = (⟨τ, t₀⟩ : XVal S α ι) := by simpa [XItem.sysVals] using hqit
      exact mem_xStSys_of_mem_flatMap
        (List.mem_flatMap.mpr ⟨XItem.know M₀ t₀, hrule, by simp [XItem.sysVals]⟩) i
  | @context₂ Γ₁ Γ₂ _ _ τ₀ l r d hproper Ys rcp ctx' tv μ xs hRmem hmgu hrules hunif hsupp hxs
      hqfresh hYnew hsuppl hzone =>
    refine le_trans (ncard_xStSys_le_context₂ (R := ({⟨τ₀, l, r⟩} : Rules S α)) d
      (Set.finite_singleton _) rfl hrules (ne_var_of_mem_xs_of_sep hoktgt.sep) hmgu) ?_
    rw [xStRules_singleton]
    exact Nat.add_le_add_left (ncard_subterms_le_xStRules_of_mem_renClosureInj hR hRmem) _
  | @context₁ Γ₁ Γ₂ _ _ τ₀ l r d hproper Ys rcp rcp' tv μ xs hRmem hmgu hr hrules hsame hunif
      hsupp hxs hqfresh hYnew hμimg hsuppl hadded hzone =>
    refine le_trans (ncard_xStSys_le_context₁ (R := ({⟨τ₀, l, r⟩} : Rules S α)) d
      (Set.finite_singleton _) rfl hrules (ne_var_of_mem_xs_of_sep hoktgt.sep) hmgu) ?_
    rw [xStRules_singleton]
    exact Nat.add_le_add_left (ncard_subterms_le_xStRules_of_mem_renClosureInj hR hRmem) _

/-- **And along a run, one `|ℛ|_st` per phase.** The narrow bound is sharper — by `lem:term_princ`'s
*second* conclusion a phase that moves none of the first four components raises no size at all, so
`ncard_xSt_le_of_termRun` pays only for the phases that move one (`XTermRun`'s `n`). That sharpening
is read through the `XStBut` invariant and is not here: at the wide reading it would have to be
re-proved for the normality conditions and the records, and its one consumer — §4.6's polynomial
bound — is blocked anyway (`PLAN-CH4.md`'s finding 120). -/
inductive XTermPhaseStar (R R₀ : Rules S α) (Z : (q : Sigma (Hole S α)) → α q.1) (i : ι) :
    ℕ → XSystem S α ι → XSystem S α ι → Prop
  | refl (Γ : XSystem S α ι) : XTermPhaseStar R R₀ Z i 0 Γ Γ
  | tail {k : ℕ} {Γ Δ Λ : XSystem S α ι} (h : XTermPhaseStar R R₀ Z i k Γ Δ)
      (hph : XTermPhase R R₀ Z i Δ Λ) : XTermPhaseStar R R₀ Z i (k + 1) Γ Λ

theorem ncard_xStSys_le_of_phaseStar [Nonempty ι] (i : ι) (hR : R.Finite) {k : ℕ}
    {Γ Λ : XSystem S α ι} (h : XTermPhaseStar R R Z i k Γ Λ) :
    (xStSys Λ i).ncard ≤ (xStSys Γ i).ncard + k * (xStRules R).ncard := by
  induction h with
  | refl Γ => simp
  | @tail k Γ Δ Λ h hph ih =>
    obtain ⟨Θ, Δ₀, hside, hokΔ, hresΔ, hoktgt, hconv, hpre, hresΔ₀, hdis, hstop⟩ := hph
    refine le_trans (ncard_xStSys_le_of_phase i hR hside hokΔ hoktgt hpre hdis)
      (le_trans (Nat.add_le_add_right ih _) ?_)
    rw [Nat.succ_mul]
    omega

end Phase

/-! ## The phases that refine no variable of the system

The reduction of 16 October 2026 for §4.6's size bound: the first-order dag rises only at
`Narrowing` and at the `Context` phases whose unifier binds a variable the system already had —
the **refining** ones. A `Context` step whose unifier moves only the rewrite rule's own variables
adds no node: each `tᵢ` is then an instance of `lᵢ`, so `lᵢμ = tᵢ`, and the block's values — the
`lᵢ`, the `yⱼ` and `Context-1`'s right-hand side — are, once substituted, subterms of the `tᵢ`,
nodes the system already has; so are the records, the images of `μ` at the rule's variables. This
is the sharpening of `lem:term_princ`'s second conclusion that the size bound needs in place of
"the five first components coincide": the condition is read at the step's unifier alone. -/

section NonRefining

variable [DecidableEq (Sigma α)] [Subsingleton ι] {μ : Subst S α α} {xs : List (Sigma α)}

omit [Subsingleton ι] in
/-- The variables a value of the system mentions are variables of the system. -/
theorem varFinset_subset_xVars_of_mem_sysVals {Γ : XSystem S α ι} {q : XVal S α ι}
    (hq : q ∈ Γ.flatMap XItem.sysVals) (i : ι) :
    (↑(q.2 i).varFinset : Set (Sigma α)) ⊆ xVars Γ := by
  intro p hp
  obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp hq
  refine mem_xVars_of_mem_xValVars (Set.mem_biUnion hit ?_)
  have hp' : p ∈ Val.vars q.2 := Set.mem_iUnion.mpr ⟨i, hp⟩
  cases it with
  | ded X t =>
    obtain rfl : q = ⟨_, t⟩ := by simpa [XItem.sysVals] using hqit
    exact hp'
  | know M t =>
    obtain rfl : q = ⟨_, t⟩ := by simpa [XItem.sysVals] using hqit
    exact hp'
  | norm t =>
    obtain rfl : q = ⟨_, t⟩ := by simpa [XItem.sysVals] using hqit
    exact hp'
  | solFo x t =>
    obtain rfl : q = ⟨_, t⟩ := by simpa [XItem.sysVals] using hqit
    exact hp'
  | eq u v =>
    simp only [XItem.sysVals, List.mem_cons, List.not_mem_nil, or_false] at hqit
    change p ∈ Val.vars u ∪ Val.vars v
    rcases hqit with rfl | rfl
    · exact Or.inl hp'
    · exact Or.inr hp'
  | neq u v =>
    simp only [XItem.sysVals, List.mem_cons, List.not_mem_nil, or_false] at hqit
    change p ∈ Val.vars u ∪ Val.vars v
    rcases hqit with rfl | rfl
    · exact Or.inl hp'
    · exact Or.inr hp'
  | _ => simp [XItem.sysVals] at hqit

omit [Subsingleton ι] in
/-- A term all of whose variables the substitution fixes is left alone. -/
theorem Term.subst_eq_self_of_fix {τ : S.Srt} {t : Term S α τ}
    (h : ∀ p ∈ t.varFinset, μ p.1 p.2 = Term.var p.2) : t.subst μ = t := by
  have heq : t.subst μ = t.subst Term.idSubst := Term.subst_congr fun p hp => h p hp
  rw [heq, Term.subst_id]

/-- **A substituted list whose values are, once substituted, nodes of the system adds no node**:
with the unifier fixing the system's variables, the dag of the list substituted, records included,
lies inside the dag of the system. -/
theorem xStSys_substFo_subset_of_fix {Γ L : XSystem S α ι} {i : ι}
    (hfix : ∀ p ∈ xVars Γ, μ p.1 p.2 = Term.var p.2)
    (hL : ∀ q ∈ L.flatMap XItem.sysVals, q ∈ Γ.flatMap XItem.sysVals ∨
      ∃ w ∈ xStSys Γ i, (⟨q.1, (q.2 i).subst μ⟩ : STerm S α) ∈ w.2.subterms)
    (hxs : ∀ p ∈ xs, ∃ w ∈ xStSys Γ i, (⟨p.1, μ p.1 p.2⟩ : STerm S α) ∈ w.2.subterms) :
    xStSys (xSubstFo μ L ++ xRecordsFo (ι := ι) xs μ) i ⊆ xStSys Γ i := by
  intro q hq
  rw [xStSys_append] at hq
  rcases hq with hq | hq
  · obtain ⟨w, hw, hqw⟩ := Set.mem_iUnion₂.mp hq
    rw [flatMap_sysVals_xSubstFo] at hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    have hqw' : q ∈ ((v.2 i).subst μ).subterms := by
      rw [← isubst_diag_eq μ v.2 i i]
      exact hqw
    rcases hL v hv with hvΓ | ⟨w', hw', hsub⟩
    · have hsame : (v.2 i).subst μ = v.2 i :=
        Term.subst_eq_self_of_fix fun p hp =>
          hfix p (varFinset_subset_xVars_of_mem_sysVals hvΓ i hp)
      rw [hsame] at hqw'
      exact Set.mem_biUnion hvΓ hqw'
    · exact mem_xStSys_of_mem_subterms hw' (Term.subterms_subset hsub hqw')
  · obtain ⟨w, hw, hqw⟩ := Set.mem_iUnion₂.mp hq
    obtain ⟨it, hit, hwit⟩ := List.mem_flatMap.mp hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hit
    obtain rfl : w = ⟨p.1, fun _ => μ p.1 p.2⟩ := by simpa [XItem.sysVals] using hwit
    obtain ⟨w', hw', hsub⟩ := hxs p hp
    exact mem_xStSys_of_mem_subterms hw' (Term.subterms_subset hsub hqw)

variable [Kinds S] {τ₀ : S.Srt} {l : Term S α τ₀}

/-- **At a `Context` step whose unifier fixes the system's variables, `lᵢμ = tᵢ`**, a node of the
system. -/
theorem ls_subst_eq_of_fix {Γ : XSystem S α ι} {i : ι} (d : Decomp l)
    {rcp : Subst S (Hole S α) α} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (hfix : ∀ p ∈ xVars Γ, μ p.1 p.2 = Term.var p.2)
    (hrules : ∀ q ∈ d.ls, XRule Γ (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2) = Val.isubst (diag μ) (fun _ => q.2))
    {q : Sigma (Hole S α)} (hq : q ∈ d.ls) :
    (⟨q.1, tv q.1 q.2 i⟩ : STerm S α) ∈ xStSys Γ i ∧ (q.2).subst μ = tv q.1 q.2 i := by
  have hmem : (⟨q.1, tv q.1 q.2⟩ : XVal S α ι) ∈ Γ.flatMap XItem.sysVals :=
    List.mem_flatMap.mpr ⟨_, hrules q hq, by simp [XItem.sysVals]⟩
  refine ⟨mem_xStSys_of_mem_flatMap hmem i, ?_⟩
  have h1 := congrFun (hunif q hq) i
  rw [isubst_diag_eq μ _ i i, isubst_diag_eq μ _ i i] at h1
  rw [Term.subst_eq_self_of_fix fun p hp =>
    hfix p (varFinset_subset_xVars_of_mem_sysVals hmem i hp)] at h1
  exact h1.symm

/-- **The records of such a step are subterms of the `tᵢ`**: a record binds a variable of some
`lᵢ`, whose image sits inside `lᵢμ = tᵢ`. -/
theorem records_subterms_of_fix {Γ : XSystem S α ι} {i : ι} (d : Decomp l)
    {rcp : Subst S (Hole S α) α} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (hfix : ∀ p ∈ xVars Γ, μ p.1 p.2 = Term.var p.2)
    (hrules : ∀ q ∈ d.ls, XRule Γ (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2) = Val.isubst (diag μ) (fun _ => q.2))
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls,
      p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (hnoref : ∀ p ∈ xs, p ∉ xVars Γ) :
    ∀ p ∈ xs, ∃ w ∈ xStSys Γ i, (⟨p.1, μ p.1 p.2⟩ : STerm S α) ∈ w.2.subterms := by
  intro p hp
  obtain ⟨q, hq, hpq⟩ := hxs p hp
  obtain ⟨hw, heq⟩ := ls_subst_eq_of_fix d hfix hrules hunif hq
  rcases hpq with hpv | hpl
  · exfalso
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hpv
    have hmem : (⟨q.1, tv q.1 q.2⟩ : XVal S α ι) ∈ Γ.flatMap XItem.sysVals :=
      List.mem_flatMap.mpr ⟨_, hrules q hq, by simp [XItem.sysVals]⟩
    exact hnoref p hp (varFinset_subset_xVars_of_mem_sysVals hmem j hj)
  · refine ⟨_, hw, ?_⟩
    have h := Term.mem_subterms_subst μ (Term.var_mem_subterms (Finset.mem_coe.mp hpl))
    rw [heq] at h
    exact h

/-- **The values of a `Context-2` block are, once substituted, subterms of the `tᵢ`.** -/
theorem block₂_subterms_of_fix {Γ : XSystem S α ι} {i : ι} (d : Decomp l)
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    {ctx' : Term S (Hole S α) τ₀} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (hfix : ∀ p ∈ xVars Γ, μ p.1 p.2 = Term.var p.2)
    (hrules : ∀ q ∈ d.ls, XRule Γ (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2) = Val.isubst (diag μ) (fun _ => q.2)) :
    ∀ q ∈ (d.block₂ (ι := ι) Ys rcp ctx').flatMap XItem.sysVals,
      ∃ w ∈ xStSys Γ i, (⟨q.1, (q.2 i).subst μ⟩ : STerm S α) ∈ w.2.subterms := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := mem_flatMap_sysVals_block₂ d Ys rcp ctx' q hq
  rcases List.mem_append.mp hp with hy | hl
  · obtain ⟨p', hp', y, hpy, hy'⟩ := d.ysVar p hy
    obtain ⟨hw, heq⟩ := ls_subst_eq_of_fix d hfix hrules hunif hp'
    refine ⟨_, hw, ?_⟩
    have h := Term.mem_subterms_subst μ (Term.var_mem_subterms hy')
    rw [heq] at h
    change (⟨p.1, (p.2).subst μ⟩ : STerm S α) ∈ _
    rw [hpy]
    exact h
  · obtain ⟨hw, heq⟩ := ls_subst_eq_of_fix d hfix hrules hunif hl
    refine ⟨_, hw, ?_⟩
    change (⟨p.1, (p.2).subst μ⟩ : STerm S α) ∈ _
    rw [heq]
    exact Term.self_mem_subterms _

/-- **And those of a `Context-1` block**, its right-hand side included. -/
theorem block₁_subterms_of_fix {Γ : XSystem S α ι} {i : ι} (d : Decomp l)
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {r : Term S α τ₀}
    (hfix : ∀ p ∈ xVars Γ, μ p.1 p.2 = Term.var p.2)
    (hrules : ∀ q ∈ d.ls, XRule Γ (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2) = Val.isubst (diag μ) (fun _ => q.2))
    (hr : ∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms) :
    ∀ q ∈ (d.block₁ (ι := ι) Ys rcp rcp' r).flatMap XItem.sysVals,
      ∃ w ∈ xStSys Γ i, (⟨q.1, (q.2 i).subst μ⟩ : STerm S α) ∈ w.2.subterms := by
  intro q hq
  rcases mem_flatMap_sysVals_block₁ d Ys rcp rcp' r q hq with ⟨p, hp, rfl⟩ | rfl
  · rcases List.mem_append.mp hp with hy | hl
    · obtain ⟨p', hp', y, hpy, hy'⟩ := d.ysVar p hy
      obtain ⟨hw, heq⟩ := ls_subst_eq_of_fix d hfix hrules hunif hp'
      refine ⟨_, hw, ?_⟩
      have h := Term.mem_subterms_subst μ (Term.var_mem_subterms hy')
      rw [heq] at h
      change (⟨p.1, (p.2).subst μ⟩ : STerm S α) ∈ _
      rw [hpy]
      exact h
    · obtain ⟨hw, heq⟩ := ls_subst_eq_of_fix d hfix hrules hunif hl
      refine ⟨_, hw, ?_⟩
      change (⟨p.1, (p.2).subst μ⟩ : STerm S α) ∈ _
      rw [heq]
      exact Term.self_mem_subterms _
  · obtain ⟨q', hq', hrq'⟩ := hr
    obtain ⟨hw, heq⟩ := ls_subst_eq_of_fix d hfix hrules hunif hq'
    refine ⟨_, hw, ?_⟩
    have h := Term.mem_subterms_subst μ hrq'
    rw [heq] at h
    exact h

omit [DecidableEq (Sigma α)] [Subsingleton ι] [Kinds S] in
/-- The values of a list the block is inserted into, read against the system without the block. -/
theorem mem_sysVals_of_mem_block_insert {Γ₁ Γ₂ B : XSystem S α ι} {i : ι}
    (hB : ∀ q ∈ B.flatMap XItem.sysVals,
      ∃ w ∈ xStSys (Γ₁ ++ Γ₂) i, (⟨q.1, (q.2 i).subst μ⟩ : STerm S α) ∈ w.2.subterms) :
    ∀ q ∈ (Γ₁ ++ B ++ Γ₂).flatMap XItem.sysVals, q ∈ (Γ₁ ++ Γ₂).flatMap XItem.sysVals ∨
      ∃ w ∈ xStSys (Γ₁ ++ Γ₂) i, (⟨q.1, (q.2 i).subst μ⟩ : STerm S α) ∈ w.2.subterms := by
  intro q hq
  rw [List.flatMap_append, List.flatMap_append, List.mem_append, List.mem_append] at hq
  rw [List.flatMap_append, List.mem_append]
  rcases hq with (hq | hq) | hq
  · exact Or.inl (Or.inl hq)
  · exact Or.inr (hB q hq)
  · exact Or.inl (Or.inr hq)

/-- **A `Context-2` step whose unifier binds no variable of the system adds no node to the
first-order dag.** This is clause (2) of `lem:term_raffine`, the phase not being *refining*
in its sense. -/
theorem ncard_xStSys_le_context₂_of_fix [Finite ι] (d : Decomp l) {Γ₁ Γ₂ : XSystem S α ι}
    {i : ι} {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    {ctx' : Term S (Hole S α) τ₀} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2) = Val.isubst (diag μ) (fun _ => q.2))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls,
      p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (hnoref : ∀ p ∈ xs, p ∉ xVars (Γ₁ ++ Γ₂)) :
    (xStSys (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) i).ncard
      ≤ (xStSys (Γ₁ ++ Γ₂) i).ncard := by
  have hfix : ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2 :=
    fun p hp => hsupp p fun hx => hnoref p hx hp
  refine Set.ncard_le_ncard (xStSys_substFo_subset_of_fix hfix ?_ ?_) (xStSys_finite _ i)
  · exact mem_sysVals_of_mem_block_insert (block₂_subterms_of_fix d hfix hrules hunif)
  · exact records_subterms_of_fix d hfix hrules hunif hxs hnoref

/-- **And so does a `Context-1` step.** Clause (2) of `lem:term_raffine` again. -/
theorem ncard_xStSys_le_context₁_of_fix [Finite ι] (d : Decomp l) {Γ₁ Γ₂ : XSystem S α ι}
    {i : ι} {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {r : Term S α τ₀}
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2) = Val.isubst (diag μ) (fun _ => q.2))
    (hr : ∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls,
      p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (hnoref : ∀ p ∈ xs, p ∉ xVars (Γ₁ ++ Γ₂)) :
    (xStSys (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) i).ncard
      ≤ (xStSys (Γ₁ ++ Γ₂) i).ncard := by
  have hfix : ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2 :=
    fun p hp => hsupp p fun hx => hnoref p hx hp
  refine Set.ncard_le_ncard (xStSys_substFo_subset_of_fix hfix ?_ ?_) (xStSys_finite _ i)
  · exact mem_sysVals_of_mem_block_insert (block₁_subterms_of_fix d hfix hrules hunif hr)
  · exact records_subterms_of_fix d hfix hrules hunif hxs hnoref

end NonRefining

/-! ## Where a step's new nodes come from

The reduction of §4.6's invariant to a phase-local argument (17 October 2026) rests on one reading
of a substituting step: **every node it leaves is an old node's image or sits inside a record it
writes.** The unifier's images *are* the records, and a node is new only where it comes from below a
position the source held with a variable, which is exactly a recorded position. So a definition of
`Secr(Σ)` that excludes the interior of `σ`'s records excludes every node a refinement creates,
permanently, the records being substituted along and never removed.

`xStImg` is that set of possibilities, and it is closed under subterms, which is what makes it the
right side of the inclusion.
-/

section StImg

variable {μ : Subst S α α} {xs : List (Sigma α)}

/-- **The nodes a substituting step can leave**: the images of the source's nodes, and the interiors
of the records it writes. -/
def xStImg (Γ : XSystem S α ι) (i : ι) (μ : Subst S α α) (xs : List (Sigma α)) :
    Set (STerm S α) :=
  (fun w : STerm S α => (⟨w.1, w.2.subst μ⟩ : STerm S α)) '' xStSys Γ i
    ∪ ⋃ p ∈ {p : Sigma α | p ∈ xs}, Term.subterms (μ p.1 p.2)

/-- **It is closed under subterms.** A node's image has its own nodes among the images and the
records (`Term.subterms_subst`), and a variable the unifier fixes is its own image. -/
theorem subterms_subset_xStImg {Γ : XSystem S α ι} {i : ι}
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    {w : STerm S α} (hw : w ∈ xStImg Γ i μ xs) : w.2.subterms ⊆ xStImg Γ i μ xs := by
  classical
  rcases hw with ⟨v, hv, rfl⟩ | hw
  · intro q hq
    rcases Term.subterms_subst v.2 μ hq with ⟨r, hr, rfl⟩ | hq'
    · exact Or.inl ⟨r, mem_xStSys_of_mem_subterms hv hr, rfl⟩
    · obtain ⟨p, hp, hqp⟩ := Set.mem_iUnion₂.mp hq'
      by_cases hpx : p ∈ xs
      · exact Or.inr (Set.mem_biUnion hpx hqp)
      · rw [hsupp p hpx] at hqp
        obtain rfl : q = (⟨p.1, Term.var p.2⟩ : STerm S α) := hqp
        refine Or.inl ⟨⟨p.1, Term.var p.2⟩,
          mem_xStSys_of_mem_subterms hv (Term.var_mem_subterms (Finset.mem_coe.mp hp)), ?_⟩
        simp only [Term.subst_var]
        rw [hsupp p hpx]
  · intro q hq
    obtain ⟨p, hp, hqp⟩ := Set.mem_iUnion₂.mp hw
    exact Or.inr (Set.mem_biUnion hp (Term.subterms_subset hqp hq))

/-- **Every node a substituting step leaves is an old node's image or inside a record.** What the
step's own block has to satisfy is that its values, once substituted, are already among the
possibilities: at the two `Context` rules that is `lᵢμ = tᵢμ` together with the holes' variables and
the reduct, all nodes of `tᵢμ`; at `Narrowing` it is the redex's arguments. -/
theorem xStSys_subset_xStImg [Subsingleton ι] {Γ L : XSystem S α ι} {i : ι}
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hL : ∀ q ∈ L.flatMap XItem.sysVals,
      (⟨q.1, (q.2 i).subst μ⟩ : STerm S α) ∈ xStImg Γ i μ xs) :
    xStSys (xSubstFo μ L ++ xRecordsFo (ι := ι) xs μ) i ⊆ xStImg Γ i μ xs := by
  intro q hq
  rw [xStSys_append] at hq
  rcases hq with hq | hq
  · obtain ⟨w, hw, hqw⟩ := Set.mem_iUnion₂.mp hq
    rw [flatMap_sysVals_xSubstFo] at hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    have hqw' : q ∈ ((v.2 i).subst μ).subterms := by
      rw [← isubst_diag_eq μ v.2 i i]
      exact hqw
    exact subterms_subset_xStImg hsupp (hL v hv) hqw'
  · obtain ⟨w, hw, hqw⟩ := Set.mem_iUnion₂.mp hq
    obtain ⟨it, hit, hwit⟩ := List.mem_flatMap.mp hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hit
    obtain rfl : w = (⟨p.1, fun _ => μ p.1 p.2⟩ : XVal S α ι) := by
      simpa [XItem.sysVals] using hwit
    exact Or.inr (Set.mem_biUnion hp hqw)

/-- **An old item's values are among the possibilities**, which is how the two halves of a block
step's system are discharged. -/
theorem mem_xStImg_of_mem_sysVals {Γ : XSystem S α ι} {i : ι} {q : XVal S α ι}
    (hq : q ∈ Γ.flatMap XItem.sysVals) :
    (⟨q.1, (q.2 i).subst μ⟩ : STerm S α) ∈ xStImg Γ i μ xs :=
  Or.inl ⟨⟨q.1, q.2 i⟩, Set.mem_biUnion hq (Term.self_mem_subterms _), rfl⟩


variable [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] {τ₀ : S.Srt} {l : Term S α τ₀}

/-- **A `Context` step's normality conditions are the images of its own rules' values.** This is the
refining counterpart of `ls_subst_eq_of_fix`: the equation `lᵢμ = tᵢμ` the step unifies holds
whatever the unifier binds, so the node `tᵢ` of the source carries `lᵢμ` as its image, and no
condition on `μ` is needed. -/
theorem ls_mem_xStImg (d : Decomp l) {Γ : XSystem S α ι} {i : ι}
    {rcp : Subst S (Hole S α) α} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (hrules : ∀ q ∈ d.ls, XRule Γ (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2) = Val.isubst (diag μ) (fun _ => q.2))
    {q : Sigma (Hole S α)} (hq : q ∈ d.ls) :
    (⟨q.1, (q.2).subst μ⟩ : STerm S α) ∈ xStImg Γ i μ xs ∧
      (q.2).subst μ = (tv q.1 q.2 i).subst μ := by
  have hmem : (⟨q.1, tv q.1 q.2⟩ : XVal S α ι) ∈ Γ.flatMap XItem.sysVals :=
    List.mem_flatMap.mpr ⟨_, hrules q hq, by simp [XItem.sysVals]⟩
  have heq : (q.2).subst μ = (tv q.1 q.2 i).subst μ :=
    (subst_val_eq_of_mem_ls hunif hq).symm
  refine ⟨?_, heq⟩
  rw [heq]
  exact mem_xStImg_of_mem_sysVals hmem

/-- **A `Context-2` block's values are all among the possibilities**, with no condition on the
unifier: its normality conditions are the images of the `tᵢ` and its constraints ask for the holes'
variables, which sit inside those images. -/
theorem block₂_mem_xStImg (d : Decomp l) {Γ : XSystem S α ι} {i : ι}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    {ctx' : Term S (Hole S α) τ₀} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hrules : ∀ q ∈ d.ls, XRule Γ (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2) = Val.isubst (diag μ) (fun _ => q.2)) :
    ∀ q ∈ (d.block₂ (ι := ι) Ys rcp ctx').flatMap XItem.sysVals,
      (⟨q.1, (q.2 i).subst μ⟩ : STerm S α) ∈ xStImg Γ i μ xs := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := mem_flatMap_sysVals_block₂ d Ys rcp ctx' q hq
  change (⟨p.1, (p.2).subst μ⟩ : STerm S α) ∈ _
  rcases List.mem_append.mp hp with hy | hl
  · obtain ⟨p', hp', y, hpy, hy'⟩ := d.ysVar p hy
    obtain ⟨hmem, -⟩ := ls_mem_xStImg (xs := xs) d hrules hunif hp'
    rw [hpy]
    exact subterms_subset_xStImg hsupp hmem
      (Term.mem_subterms_subst μ (Term.var_mem_subterms hy'))
  · exact (ls_mem_xStImg d hrules hunif hl).1

/-- **And a `Context-1` block's**, once its reduct is a node of one of the `lᵢ` — the one place a
`Context` step can write a term the source did not hold, and so the one branch §4.6's invariant has
to discharge on its own, by the rewrite rule's subterm property or by discarding the rule. -/
theorem block₁_mem_xStImg (d : Decomp l) {Γ : XSystem S α ι} {i : ι}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {r : Term S α τ₀}
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hrules : ∀ q ∈ d.ls, XRule Γ (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2) = Val.isubst (diag μ) (fun _ => q.2))
    (hr : ∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms) :
    ∀ q ∈ (d.block₁ (ι := ι) Ys rcp rcp' r).flatMap XItem.sysVals,
      (⟨q.1, (q.2 i).subst μ⟩ : STerm S α) ∈ xStImg Γ i μ xs := by
  intro q hq
  rcases mem_flatMap_sysVals_block₁ d Ys rcp rcp' r q hq with ⟨p, hp, rfl⟩ | rfl
  · change (⟨p.1, (p.2).subst μ⟩ : STerm S α) ∈ _
    rcases List.mem_append.mp hp with hy | hl
    · obtain ⟨p', hp', y, hpy, hy'⟩ := d.ysVar p hy
      obtain ⟨hmem, -⟩ := ls_mem_xStImg (xs := xs) d hrules hunif hp'
      rw [hpy]
      exact subterms_subset_xStImg hsupp hmem
        (Term.mem_subterms_subst μ (Term.var_mem_subterms hy'))
    · exact (ls_mem_xStImg d hrules hunif hl).1
  · obtain ⟨q', hq', hrq'⟩ := hr
    obtain ⟨hmem, -⟩ := ls_mem_xStImg (xs := xs) d hrules hunif hq'
    exact subterms_subset_xStImg hsupp hmem (Term.mem_subterms_subst μ hrq')

omit [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] in
/-- The values of a list a block is inserted into, read against the system without the block. -/
theorem mem_xStImg_of_mem_block_insert {Γ₁ Γ₂ B : XSystem S α ι} {i : ι}
    (hB : ∀ q ∈ B.flatMap XItem.sysVals,
      (⟨q.1, (q.2 i).subst μ⟩ : STerm S α) ∈ xStImg (Γ₁ ++ Γ₂) i μ xs) :
    ∀ q ∈ (Γ₁ ++ B ++ Γ₂).flatMap XItem.sysVals,
      (⟨q.1, (q.2 i).subst μ⟩ : STerm S α) ∈ xStImg (Γ₁ ++ Γ₂) i μ xs := by
  intro q hq
  rw [List.flatMap_append, List.flatMap_append, List.mem_append, List.mem_append] at hq
  rcases hq with (hq | hq) | hq
  · exact mem_xStImg_of_mem_sysVals
      (by rw [List.flatMap_append]; exact List.mem_append_left _ hq)
  · exact hB q hq
  · exact mem_xStImg_of_mem_sysVals
      (by rw [List.flatMap_append]; exact List.mem_append_right _ hq)

/-- **A `Context-2` step leaves no node outside the possibilities**, whether or not its unifier
binds a variable of the system. -/
theorem xStSys_subset_xStImg_context₂ (d : Decomp l) {Γ₁ Γ₂ : XSystem S α ι} {i : ι}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    {ctx' : Term S (Hole S α) τ₀} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2) = Val.isubst (diag μ) (fun _ => q.2)) :
    xStSys (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo (ι := ι) xs μ) i
      ⊆ xStImg (Γ₁ ++ Γ₂) i μ xs :=
  xStSys_subset_xStImg hsupp
    (mem_xStImg_of_mem_block_insert (block₂_mem_xStImg d hsupp hrules hunif))

/-- **And a `Context-1` step, once its reduct is a node of one of the `lᵢ`.** -/
theorem xStSys_subset_xStImg_context₁ (d : Decomp l) {Γ₁ Γ₂ : XSystem S α ι} {i : ι}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {r : Term S α τ₀}
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2) = Val.isubst (diag μ) (fun _ => q.2))
    (hr : ∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms) :
    xStSys (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo (ι := ι) xs μ) i
      ⊆ xStImg (Γ₁ ++ Γ₂) i μ xs :=
  xStSys_subset_xStImg hsupp
    (mem_xStImg_of_mem_block_insert (block₁_mem_xStImg d hsupp hrules hunif hr))
end StImg

/-! ## The phases that raise the first-order dag: narrowings and refinements

The reduction of §4.6's size bound (16 October 2026). `ncard_xStSys_le_of_phase` pays `|ℛ|_st` at
every phase; what the size bound needs is to pay it only where the dag can rise, and the section
above says where that is: at a `Narrowing`, and at a `Context` step whose unifier binds a variable
the system already had — a **refining** step (`XRefines`), the unifier recording a value variable
of its source. `Relate`, `Constrain` and a `Context` step whose unifier moves only the rewrite
rule's own
variables add no node.

So a run is read with two counts: the phases that drop the first component `narr`, which are at
most `narr(Σ₀)` since it never rises — `Narrowing` always drops it, and a phase that drops it is
counted here whatever its step — and the refining phases `u`. The dag of the end is then at most
`|Σ₀|¹_st + (narr(Σ₀) + u)·|ℛ|_st` (`ncard_xStSys_le_of_termRunP_narr`), and the size bound is
exactly a polynomial bound on `u`. -/

section Refining

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}

/-- **A step refines a variable of its source** when it records a value variable of the source: the
unifier bound a first-order variable the system's values already had, rather than a variable of the
rewrite rule it imported. This is the computable `Tool.refines` as a predicate. -/
def XRefines (Γ Θ : XSystem S α ι) : Prop :=
  ∃ p : Sigma α, p ∈ xValVars Γ ∧ ∃ t : Val S α ι p.1, XItem.solFo p.2 t ∈ Θ

/-- **One phase of a standard derivation respecting the stopping condition, with its step named**:
`XTermPhase`'s bundle with the step's target and the pre-resolved system exposed, which is what
reading the step needs. -/
structure XTermPhaseAt (R : Rules S α) (i : ι)
    (Γ Θ Δ Δ' : XSystem S α ι) : Prop where
  side : XTermSideW (renClosureInj R) i Γ Θ Δ Δ'
  ok : XSysOk Γ
  pre : XPreResolved Γ
  oktgt : XSysOk Θ
  phase : XPreStar Θ Δ
  res : XPreResolved Δ
  dis : XDiscardStar Δ Δ'

/-- **The first component never rises along a phase**, whatever the step: `le_of_termRun`'s
monotonicity on its own. -/
theorem xNarr_le_of_phaseAt [Subsingleton ι] [Finite ι] (i : ι) (hR : R.Finite)
    {Γ Θ Δ Δ' : XSystem S α ι} (h : XTermPhaseAt R i Γ Θ Δ Δ') :
    xNarr R Δ' i ≤ xNarr R Γ i := by
  obtain ⟨side, hok, -, hoktgt, hphase, -, hdis⟩ := h
  have htail : XTermPreStep R i Θ Δ' :=
    xTermPreStep_of_prioStar (R := R) i hR hoktgt.wf hoktgt.strat hoktgt.nps
      (hphase.toPrioStar.trans hdis.toPrioStar)
  cases side with
  | @narrowing Γ₀ Γ₁ _ _ e l μ xs hRmem hmgu hnar ht₀ hsupp hrm =>
    have h1 := xNarr_lt_of_narrowing (R := R) hnar (xNarrSet_renClosureInj (R := R) _ i ▸ ht₀)
      hsupp (hrm.imp id closedRed_renClosureInj_iff.mp)
    have := htail.pre.narr
    omega
  | @constrain Γ₁ Γ₂ _ _ τ u v μ xs hmgu hsupp =>
    have h1 := xNarr_le_of_constrain (R := R) (v := v) hsupp
    have := htail.pre.narr
    omega
  | relate X₀ hrule hX₀ =>
    have hstep := (xTermPreStep_relate (R := R) i hR X₀ hrule hok.wf
      (hok.relate hrule hX₀).wf hok.strat hX₀).pre
    exact le_trans htail.pre.narr hstep.narr
  | @context₂ Γ₁ Γ₂ _ _ τ₀ l r d hproper Ys rcp ctx' tv μ xs hRmem hmgu hrules hunif hsupp hxs
      hqfresh hYnew hsuppl hzone =>
    have hnorm := xStNorm_image_of_block (d := d) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (i := i) (tv := tv)
      (B := d.block₂ Ys rcp ctx') (xs := xs)
      (fun it hit => List.mem_append_left _ (List.mem_append_right _ hit)) hsupp hxs hunif
    exact le_trans htail.pre.narr (xNarr_le_of_context₂ d Ys rcp ctx' hnorm)
  | @context₁ Γ₁ Γ₂ _ _ τ₀ l r d hproper Ys rcp rcp' tv μ xs hRmem hmgu hr hrules hsame
      hunif hsupp hxs hqfresh hYnew hsuppl hpol hdisc hzone =>
    have hnorm := xStNorm_image_of_block (d := d) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (i := i) (tv := tv)
      (B := d.block₁ Ys rcp rcp' r) (xs := xs)
      (fun it hit => List.mem_append_left _ (List.mem_append_right _ hit)) hsupp hxs hunif
    exact le_trans htail.pre.narr (xNarr_le_of_context₁ d Ys rcp rcp' hr hnorm)

/-- **A phase that keeps the first component and refines no variable raises no size**: it is not a
`Narrowing`, which drops the component; `Constrain` and `Relate` never raise the size; and a
`Context` step whose unifier binds no value variable of the system adds no node
(`ncard_xStSys_le_context₂_of_fix`, `ncard_xStSys_le_context₁_of_fix`); the pre-resolution rules
and `Discard` never raise it. -/
theorem ncard_xStSys_le_of_phaseAt_keep [Subsingleton ι] [Finite ι] [Nonempty ι] (i : ι)
    (hR : R.Finite)
    {Γ Θ Δ Δ' : XSystem S α ι} (h : XTermPhaseAt R i Γ Θ Δ Δ')
    (hnar : xNarr R Δ' i = xNarr R Γ i) (hnr : ¬ XRefines Γ Θ) :
    (xStSys Δ' i).ncard ≤ (xStSys Γ i).ncard := by
  obtain ⟨side, hok, -, hoktgt, hphase, -, hdis⟩ := h
  have htail : XTermPreStep R i Θ Δ' :=
    xTermPreStep_of_prioStar (R := R) i hR hoktgt.wf hoktgt.strat hoktgt.nps
      (hphase.toPrioStar.trans hdis.toPrioStar)
  refine le_trans (ncard_xStSys_le_of_prioStar (hphase.toPrioStar.trans hdis.toPrioStar)) ?_
  cases side with
  | @narrowing Γ₀ Γ₁ _ _ e l μ xs hRmem hmgu hnar' ht₀ hsupp hrm =>
    have h1 := xNarr_lt_of_narrowing (R := R) hnar' (xNarrSet_renClosureInj (R := R) _ i ▸ ht₀)
      hsupp (hrm.imp id closedRed_renClosureInj_iff.mp)
    have := htail.pre.narr
    omega
  | @constrain Γ₁ Γ₂ _ _ τ u v μ xs hmgu hsupp =>
    refine ncard_xStSys_le_constrain (xMguClosed_of_mgu ?_ ?_ hmgu)
      (ne_var_of_mem_xs_of_sep hoktgt.sep)
    · exact mem_xSt_of_mem_measVals (q := ⟨τ, u⟩)
        (List.mem_append_right _ (List.mem_cons_self ..)) (by simp [XItem.measVals]) i
    · exact mem_xSt_of_mem_measVals (q := ⟨τ, v⟩)
        (List.mem_append_right _ (List.mem_cons_self ..)) (by simp [XItem.measVals]) i
  | @relate Γ _ _ τ X₀ M₀ t₀ hrule hX₀ =>
    refine Set.ncard_le_ncard ?_ (xStSys_finite Γ i)
    refine xStSys_mono_of_mem fun q hq => ?_
    obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp hq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with hc | rfl | rfl | rfl
    · exact mem_xStSys_of_mem_flatMap (List.mem_flatMap.mpr ⟨it, hc, hqit⟩) i
    · obtain rfl : q = (⟨τ, t₀⟩ : XVal S α ι) := by simpa [XItem.sysVals] using hqit
      exact mem_xStSys_of_mem_flatMap
        (List.mem_flatMap.mpr ⟨XItem.know M₀ t₀, hrule, by simp [XItem.sysVals]⟩) i
    · exact absurd hqit (by simp [XItem.sysVals])
    · obtain rfl : q = (⟨τ, t₀⟩ : XVal S α ι) := by simpa [XItem.sysVals] using hqit
      exact mem_xStSys_of_mem_flatMap
        (List.mem_flatMap.mpr ⟨XItem.know M₀ t₀, hrule, by simp [XItem.sysVals]⟩) i
  | @context₂ Γ₁ Γ₂ _ _ τ₀ l r d hproper Ys rcp ctx' tv μ xs hRmem hmgu hrules hunif hsupp hxs
      hqfresh hYnew hsuppl hzone =>
    refine ncard_xStSys_le_context₂_of_fix d hrules hunif hsupp hxs fun p hp hx => hnr ?_
    obtain ⟨q, hq, hpq⟩ := hxs p hp
    refine ⟨p, ?_, fun _ => μ p.1 p.2, List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)⟩
    rcases hpq with hpv | hpl
    · exact Set.mem_biUnion (hrules q hq) hpv
    · exact absurd hx (hqfresh q (List.mem_append_left _ (List.mem_append_left _ hq)) p
        (Finset.mem_coe.mp hpl))
  | @context₁ Γ₁ Γ₂ _ _ τ₀ l r d hproper Ys rcp rcp' tv μ xs hRmem hmgu hr hrules hsame
      hunif hsupp hxs hqfresh hYnew hsuppl hpol hdisc hzone =>
    refine ncard_xStSys_le_context₁_of_fix d hrules hunif ?_ hsupp hxs fun p hp hx => hnr ?_
    · obtain ⟨q, hq, h1, -⟩ := hr
      exact ⟨q, hq, h1⟩
    · obtain ⟨q, hq, hpq⟩ := hxs p hp
      refine ⟨p, ?_, fun _ => μ p.1 p.2, List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)⟩
      rcases hpq with hpv | hpl
      · exact Set.mem_biUnion (hrules q hq) hpv
      · exact absurd hx (hqfresh q (List.mem_append_left _ (List.mem_append_left _ hq)) p
          (Finset.mem_coe.mp hpl))

/-- **A run of phases of a standard derivation, with its narrowing and its refining phases
counted** — the two kinds that can raise the first-order dag. A phase that drops the first
component is a narrowing one whatever its step; the others leave it where it was, and are refining
or not. -/
inductive XTermRunP (R : Rules S α) (i : ι) :
    ℕ → ℕ → XSystem S α ι → XSystem S α ι → Prop
  | refl (Γ : XSystem S α ι) : XTermRunP R i 0 0 Γ Γ
  | /-- A phase that drops the first component — every `Narrowing` does. -/
    narrowing {n u : ℕ} {Γ Δ Θ Δ₀ Λ : XSystem S α ι} (h : XTermRunP R i n u Γ Δ)
      (hph : XTermPhaseAt R i Δ Θ Δ₀ Λ) (hdrop : xNarr R Λ i < xNarr R Δ i) :
      XTermRunP R i (n + 1) u Γ Λ
  | /-- A phase whose step refines a variable of its source. -/
    refining {n u : ℕ} {Γ Δ Θ Δ₀ Λ : XSystem S α ι} (h : XTermRunP R i n u Γ Δ)
      (hph : XTermPhaseAt R i Δ Θ Δ₀ Λ) (href : XRefines Δ Θ) :
      XTermRunP R i n (u + 1) Γ Λ
  | /-- Any other phase. -/
    keep {n u : ℕ} {Γ Δ Θ Δ₀ Λ : XSystem S α ι} (h : XTermRunP R i n u Γ Δ)
      (hph : XTermPhaseAt R i Δ Θ Δ₀ Λ) (hnar : xNarr R Λ i = xNarr R Δ i)
      (href : ¬ XRefines Δ Θ) : XTermRunP R i n u Γ Λ

/-- **The dag rises by at most `|ℛ|_st` per narrowing or refining phase, and not at all at the
others.** -/
theorem ncard_xStSys_le_of_termRunP [Subsingleton ι] [Finite ι] [Nonempty ι] (i : ι)
    (hR : R.Finite) {n u : ℕ} {Γ Λ : XSystem S α ι} (h : XTermRunP R i n u Γ Λ) :
    (xStSys Λ i).ncard ≤ (xStSys Γ i).ncard + (n + u) * (xStRules R).ncard := by
  induction h with
  | refl Γ => simp
  | @narrowing n u Γ Δ Θ Δ₀ Λ h hph hdrop ih =>
    have h1 := ncard_xStSys_le_of_phase_renClosureInj i hR hph.side hph.ok hph.oktgt hph.phase
      hph.dis
    have e : (n + 1 + u) * (xStRules R).ncard
        = (n + u) * (xStRules R).ncard + (xStRules R).ncard := by ring
    omega
  | @refining n u Γ Δ Θ Δ₀ Λ h hph href ih =>
    have h1 := ncard_xStSys_le_of_phase_renClosureInj i hR hph.side hph.ok hph.oktgt hph.phase
      hph.dis
    have e : (n + (u + 1)) * (xStRules R).ncard
        = (n + u) * (xStRules R).ncard + (xStRules R).ncard := by ring
    omega
  | keep h hph hnar href ih =>
    have h1 := ncard_xStSys_le_of_phaseAt_keep i hR hph hnar href
    omega

/-- **The narrowing phases of a run are at most `narr(Σ₀)`**: the first component never rises and
each of them drops it. -/
theorem narrowings_le_of_termRunP [Subsingleton ι] [Finite ι] (i : ι) (hR : R.Finite)
    {n u : ℕ} {Γ Λ : XSystem S α ι} (h : XTermRunP R i n u Γ Λ) :
    n + xNarr R Λ i ≤ xNarr R Γ i := by
  induction h with
  | refl Γ => simp
  | narrowing h hph hdrop ih => omega
  | refining h hph href ih =>
    have := xNarr_le_of_phaseAt i hR hph
    omega
  | keep h hph hnar href ih => omega

/-- **The size bound, reduced to the refining phases**: along a run from `Σ₀`, the first-order dag
is at most `|Σ₀|¹_st + (narr(Σ₀) + u)·|ℛ|_st`, with `u` the number of phases whose step bound a
value variable of its source. A polynomial bound on `u` is exactly what §4.6 needs. The count `u`
is `lem:term_raffine`'s notion of a refining phase. -/
theorem ncard_xStSys_le_of_termRunP_narr [Subsingleton ι] [Finite ι] [Nonempty ι] (i : ι)
    (hR : R.Finite) {n u : ℕ} {Γ Λ : XSystem S α ι} (h : XTermRunP R i n u Γ Λ) :
    (xStSys Λ i).ncard ≤ (xStSys Γ i).ncard + (xNarr R Γ i + u) * (xStRules R).ncard := by
  have h1 := ncard_xStSys_le_of_termRunP i hR h
  have h2 := narrowings_le_of_termRunP i hR h
  have h3 : (n + u) * (xStRules R).ncard ≤ (xNarr R Γ i + u) * (xStRules R).ncard :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-! ### And the run is one a standard derivation makes

`XTermRunP` is still a relation of §4.5's own invention: its phases are `XTermPhaseAt`, the premise
bundle `lem:term_princ` reads. What the reduction has to speak of is a **standard derivation
respecting the stopping condition**, which is `XStdTermPhase` — a main rule of the procedure on a
pre-resolved system, then the priority rules, with §4.5's readings of the step and the two
conventions §4.1 and §4.5 assume of the derivation. The bridge is the classification below: each
such phase drops the first component or leaves it where it was, and in the second case refines a
variable of the system or does not, which are exactly `XTermRunP`'s three constructors.
-/

/-- **A phase of a standard derivation, with §4.5's readings of its step and nothing else.** This
is the relation §4.6's count is read along, and it is *weaker* than §4.5's `XStdTermPhase`: the
two conventions that one carries — §4.1's reservations along the phase and the stopping condition
— are what the **measure's** drop is proved from (`measT_lt_of_phase`), and the count below never
reads them; the step's reading is `XTermSideW`, which drops `Context-1`'s two unconditional
premises about a `Discard` step out of the pre-resolved system for the same reason (finding 167).
So the phases of §4.5's own relation are phases of this one (`XStdTermPhase.toSizePhase`), and
what the size bound asks of a derivation is two conditions rather than four, the first of them
weaker than `XCtxSideOwed`. -/
def XSizePhase (R : Rules S α) (i : ι) (Δ Λ : XSystem S α ι) : Prop :=
  ∃ Θ Λ₁ : XSystem S α ι, XPreResolved Δ ∧ XMainStep R Δ Θ ∧ XPreStar Θ Λ₁ ∧
    XPreResolved Λ₁ ∧ XDiscardStar Λ₁ Λ ∧ XTermSideW R i Δ Θ Λ₁ Λ

/-- **A phase of §4.5's relation is one of these**, the two conventions dropped and the step's
reading weakened to what the count uses (`XTermSide.toW`, finding 167). -/
theorem XStdTermPhase.toSizePhase {R₀ : Rules S α} {i : ι} {Δ Λ : XSystem S α ι}
    (h : XStdTermPhase R R₀ Z i Δ Λ) : XSizePhase R i Δ Λ := by
  obtain ⟨Θ, Λ₁, hpre, hstep, hrun, hres, hdis, hside, -, -⟩ := h
  exact ⟨Θ, Λ₁, hpre, hstep, hrun, hres, hdis, hside.toW⟩

/-- **Such a phase extends a standard derivation**, which is the half soundness and completeness
speak of. -/
theorem XSizePhase.toStdStar {i : ι} {Γ Δ Λ : XSystem S α ι} (h : XStdStar R Γ Δ)
    (hph : XSizePhase R i Δ Λ) : XStdStar R Γ Λ := by
  obtain ⟨Θ, Λ₁, hpre, hstep, hrun, hres, hdis, -⟩ := hph
  exact h.phase hpre hstep hrun hres hdis

/-- **And the invariants travel across it.** -/
theorem XSysOk.sizePhase {i : ι} {Δ Λ : XSystem S α ι} (hok : XSysOk Δ)
    (hph : XSizePhase R i Δ Λ) : XSysOk Λ := by
  obtain ⟨Θ, Λ₁, -, hstep, hrun, -, hdis, -⟩ := hph
  exact ((hok.mainStep hstep).preStar hrun).discardStar hdis

/-- **A phase is one of the counted ones**, with its step's target and its pre-resolved system
named — which is what reading the step for `XRefines` needs. -/
theorem exists_phaseAt_of_sizePhase {i : ι} {Γ Λ : XSystem S α ι} (hok : XSysOk Γ)
    (hph : XSizePhase (renClosureInj R) i Γ Λ) :
    ∃ Θ Δ : XSystem S α ι, XTermPhaseAt R i Γ Θ Δ Λ := by
  obtain ⟨Θ, Δ, hpre, hstep, hrun, hres, hdis, hside⟩ := hph
  exact ⟨Θ, Δ, hside, hok, hpre, hok.mainStep hstep, hrun, hres, hdis⟩

/-- **A run of phases of a standard derivation**, each satisfying §4.5's readings of its step. This
is the relation §4.6's count is read along. -/
inductive XStdTermStar (R : Rules S α) (i : ι) :
    XSystem S α ι → XSystem S α ι → Prop
  | /-- The empty run. -/
    refl (Γ : XSystem S α ι) : XStdTermStar R i Γ Γ
  | /-- One phase more, at the run's end. -/
    tail {Γ Δ Λ : XSystem S α ι} (h : XStdTermStar R i Γ Δ)
      (hph : XSizePhase (renClosureInj R) i Δ Λ) : XStdTermStar R i Γ Λ

/-- **A phase in front of a run is a run**, which is how a search that recurses into the phase's
end reads the derivation it walked: the claim is carried at the end and the phase is put in front
of it. -/
theorem XStdTermStar.head {i : ι} {Γ Δ Λ : XSystem S α ι}
    (hph : XSizePhase (renClosureInj R) i Γ Δ) (h : XStdTermStar R i Δ Λ) :
    XStdTermStar R i Γ Λ := by
  induction h with
  | refl => exact (XStdTermStar.refl Γ).tail hph
  | tail _ hph' ih => exact ih.tail hph'

/-- **Such a run extends a standard derivation**, which is the half soundness and completeness
speak of. -/
theorem XStdTermStar.toStdStar {i : ι} {Γ Δ Λ : XSystem S α ι}
    (h : XStdStar (renClosureInj R) Γ Δ) (hrun : XStdTermStar R i Δ Λ) :
    XStdStar (renClosureInj R) Γ Λ := by
  induction hrun with
  | refl => exact h
  | tail _ hph ih => exact hph.toStdStar ih

/-- **And the invariants travel along it**, so a run from a system they hold of stays inside them
and every one of its phases is read. -/
theorem XSysOk.stdTermStar {i : ι} {Γ Λ : XSystem S α ι} (hok : XSysOk Γ)
    (h : XStdTermStar R i Γ Λ) : XSysOk Λ := by
  induction h with
  | refl => exact hok
  | tail _ hph ih => exact ih.sizePhase hph

/-- **The bridge**: a run of phases of a standard derivation is a counted run, for some number `n`
of phases that drop the first component and some number `u` of refining phases. The classification
is by excluded middle on two readings of the phase — whether the first component drops, which it
can only do (`xNarr_le_of_phaseAt`), and whether the step refines a variable of its source — and
nothing else is needed: `XTermRunP`'s three constructors cover the three cases. -/
theorem exists_termRunP_of_stdTermStar [Subsingleton ι] [Finite ι] (i : ι) (hR : R.Finite)
    {Γ Λ : XSystem S α ι} (hok : XSysOk Γ) (h : XStdTermStar R i Γ Λ) :
    ∃ n u : ℕ, XTermRunP R i n u Γ Λ := by
  classical
  induction h with
  | refl => exact ⟨0, 0, .refl Γ⟩
  | @tail Δ Λ h hph ih =>
    obtain ⟨n, u, hrun⟩ := ih
    obtain ⟨Θ, Δ₀, hat⟩ := exists_phaseAt_of_sizePhase (hok.stdTermStar h) hph
    rcases lt_or_eq_of_le (xNarr_le_of_phaseAt i hR hat) with hlt | heq
    · exact ⟨n + 1, u, hrun.narrowing hat hlt⟩
    · by_cases href : XRefines Δ Θ
      · exact ⟨n, u + 1, hrun.refining hat href⟩
      · exact ⟨n, u, hrun.keep hat heq href⟩

/-- **The size bound, reduced to the refining phases of a standard derivation.** Along a standard
derivation respecting the stopping condition, from a system the invariants hold of, the
first-order dag is at most `|Σ₀|¹_st + (narr(Σ₀) + u)·|ℛ|_st`, with `u` the number of phases whose
step bound a value variable of its source. This is `prop:terminaison`'s second clause at the
relation the procedure's derivations satisfy, rather than at §4.5's premise bundle; §4.6's size
bound is exactly a polynomial bound on `u`. The count `u` is `lem:term_raffine`'s notion of a
refining phase. -/
theorem ncard_xStSys_le_of_stdTermStar [Subsingleton ι] [Finite ι] [Nonempty ι] (i : ι)
    (hR : R.Finite) {Γ Λ : XSystem S α ι} (hok : XSysOk Γ) (h : XStdTermStar R i Γ Λ) :
    ∃ u : ℕ, (xStSys Λ i).ncard
      ≤ (xStSys Γ i).ncard + (xNarr R Γ i + u) * (xStRules R).ncard := by
  obtain ⟨n, u, hrun⟩ := exists_termRunP_of_stdTermStar i hR hok h
  exact ⟨u, ncard_xStSys_le_of_termRunP_narr i hR hrun⟩

end Refining

end Procedure
