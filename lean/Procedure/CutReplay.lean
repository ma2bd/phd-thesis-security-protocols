import Procedure.NoUnif

/-!
# Replaying derivations past the rule a `Context-1` step added

`lem:term_princ`'s `Context-1` case needs, at the pre-resolved system `Δ` the phase reaches, a
recipe for the added rule's value that does **not** use that rule (`Discard`'s premise reads the
frame without it, `PLAN-CH4.md`, finding 162). The recipes it has are derivations at the step's
source, replayed along the phase by `lem:inv_deduc_local`(1); so the replay has to be read with the
added rule kept out on both sides. The rule stands at a fixed index of the **frame list** — the
pre-resolution rules substitute the frame list item by item (`XResolveData`) — so "the facts without
it" is `xFactsCut Γ k`: the constraints, and the rules standing at the other indices.

What makes the replay possible is `cor:appl_context`'s second conclusion, which the phase carries as
`XAwayOk`: every constraint the run resolves is `⪯` the added recipe. `Project` resolves a
constraint by a rule legal at its position and not mentioning it, which no recipe `⪰` the
constraint's variable is — so `Project` never uses the added rule, and the one fact a step replaces
is replaced by a derivation that avoids it (`xDed_cut_of_resolveData`), over the facts of `Φ, 𝒞` and
over those of `Φ^𝒩, 𝒞` alike (`xFactsNormCut`, `xDedNorm_cut_of_resolveData`). `XCutRun` is the
bundle a whole run then carries: the frame equation, the record's bounds, the order's transport, the
two replays, the normality conditions and their pullback — composed along the run (`exists_cutRun`).
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section CutFacts

/-- **The facts of a system without the frame item at index `k`**: its constraints, and its rules
other than the one standing at that index of the frame list. -/
def xFactsCut (Γ : XSystem S α ι) (k : ℕ) : Set (XFact S α ι) :=
  {F | (∃ X : α F.1, F.2.1 = Term.var X ∧ XItem.ded X F.2.2 ∈ Γ) ∨
    XItem.know F.2.1 F.2.2 ∈ (xFrameList Γ).eraseIdx k}

theorem xFactsDed_subset_xFactsCut (Γ : XSystem S α ι) (k : ℕ) :
    xFactsDed Γ ⊆ xFactsCut Γ k := fun _ h => Or.inl h

/-- They are facts of the system. -/
theorem xFactsCut_subset_xFactsSyn (Γ : XSystem S α ι) (k : ℕ) :
    xFactsCut Γ k ⊆ xFactsSyn Γ := by
  rintro ⟨τ, M, t⟩ (⟨X, hM, hX⟩ | hr)
  · exact mem_xFactsSyn_iff.mpr (Or.inr ⟨X, hM, hX⟩)
  · exact mem_xFactsSyn_iff.mpr (Or.inl (xFrameList_subset (List.mem_of_mem_eraseIdx hr)))

/-- **The frame list of a system cut at a frame item, with that index erased**, is the frame list
of the system without the item. -/
theorem xFrameList_eraseIdx_cut {Λ₁ Λ₂ : XSystem S α ι} {it : XItem S α ι}
    (hit : XItem.isFrame it = true) {k : ℕ} (hk : (xFrameList Λ₁).length = k) :
    (xFrameList (Λ₁ ++ it :: Λ₂)).eraseIdx k = xFrameList (Λ₁ ++ Λ₂) := by
  subst hk
  rw [xFrameList_append, xFrameList_cons_frame hit, List.eraseIdx_append_of_length_le le_rfl,
    Nat.sub_self, List.eraseIdx_cons_zero, xFrameList_append]

/-- The item at the cut. -/
theorem xFrameList_getElem_cut {Λ₁ Λ₂ : XSystem S α ι} {it : XItem S α ι}
    (hit : XItem.isFrame it = true) {k : ℕ} (hk : (xFrameList Λ₁).length = k) :
    (xFrameList (Λ₁ ++ it :: Λ₂))[k]? = some it := by
  subst hk
  rw [xFrameList_append, xFrameList_cons_frame hit, List.getElem?_append_right le_rfl,
    Nat.sub_self]
  rfl

/-- The system without the cut item is a sublist of the system. -/
theorem subset_cut (Λ₁ Λ₂ : XSystem S α ι) (it : XItem S α ι) : Λ₁ ++ Λ₂ ⊆ Λ₁ ++ it :: Λ₂ := by
  intro jt hjt
  simp only [List.mem_append, List.mem_cons] at hjt ⊢
  tauto

/-- **And at a cut they are facts of the system with the cut item removed.** -/
theorem xFactsCut_subset_cut {Λ₁ Λ₂ : XSystem S α ι} {it : XItem S α ι}
    (hit : XItem.isFrame it = true) {k : ℕ} (hk : (xFrameList Λ₁).length = k) :
    xFactsCut (Λ₁ ++ it :: Λ₂) k ⊆ xFactsSyn (Λ₁ ++ Λ₂) := by
  rintro ⟨τ, M, t⟩ (⟨X, hM, hX⟩ | hr)
  · refine mem_xFactsSyn_iff.mpr (Or.inr ⟨X, hM, ?_⟩)
    rcases List.mem_append.mp hX with h | h
    · exact List.mem_append_left _ h
    · rcases List.mem_cons.mp h with rfl | h
      · simp [XItem.isFrame, XItem.dedVar] at hit
      · exact List.mem_append_right _ h
  · rw [xFrameList_eraseIdx_cut hit hk] at hr
    exact mem_xFactsSyn_iff.mpr (Or.inl (xFrameList_subset hr))

/-- **The image of a frame item standing at another index than `k` stands at another index than
`k`**, when the frame list is substituted item by item. -/
theorem mem_eraseIdx_of_frame_eq {Γ Γ' : XSystem S α ι} {ρ μ : Subst S α α} {k : ℕ}
    (hframe : xFrameList Γ' = xSubstFo μ (xSubstSo ρ (xFrameList Γ)))
    {υ : S.Srt} {N : Term S α υ} {u : Val S α ι υ}
    (hmem : XItem.know N u ∈ (xFrameList Γ).eraseIdx k) :
    XItem.know (N.subst ρ) (Val.isubst (diag μ) u) ∈ (xFrameList Γ').eraseIdx k := by
  obtain ⟨j, hj, hjk, hjN⟩ := List.mem_eraseIdx_iff_getElem.mp hmem
  rw [hframe]
  refine List.mem_eraseIdx_iff_getElem.mpr ⟨j, ?_, hjk, ?_⟩
  · simpa [xSubstFo, xSubstSo] using hj
  · simp only [xSubstFo, xSubstSo, List.getElem_map, hjN]
    rfl

/-- **And conversely, an item at another index than `k` is the image of one at another index than
`k`.** -/
theorem exists_of_mem_eraseIdx_frame_eq {Γ Γ' : XSystem S α ι} {ρ μ : Subst S α α} {k : ℕ}
    (hframe : xFrameList Γ' = xSubstFo μ (xSubstSo ρ (xFrameList Γ))) {it : XItem S α ι}
    (hmem : it ∈ (xFrameList Γ').eraseIdx k) :
    ∃ it₀ ∈ (xFrameList Γ).eraseIdx k, XItem.substFo μ (XItem.substSo ρ it₀) = it := by
  rw [hframe] at hmem
  obtain ⟨j, hj, hjk, hjit⟩ := List.mem_eraseIdx_iff_getElem.mp hmem
  have hj' : j < (xFrameList Γ).length := by simpa [xSubstFo, xSubstSo] using hj
  refine ⟨(xFrameList Γ)[j], List.mem_eraseIdx_iff_getElem.mpr ⟨j, hj', hjk, rfl⟩, ?_⟩
  rw [← hjit]
  simp only [xSubstFo, xSubstSo, List.getElem_map]

/-- **The normalisation conditions of a system cut at a frame item** are those of the system
without it: a frame item is no normalisation condition. -/
theorem xNormVals_cut {Λ₁ Λ₂ : XSystem S α ι} {it : XItem S α ι}
    (hit : XItem.isFrame it = true) :
    xNormVals (Λ₁ ++ it :: Λ₂) = xNormVals (Λ₁ ++ Λ₂) := by
  ext q
  simp only [mem_xNormVals, List.mem_append, List.mem_cons]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · subst h
      simp [XItem.isFrame, XItem.isSlack] at hit
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-- **The parameters are frame items**, so the frame list publishes as many as the system. -/
theorem nPars_xFrameList (Γ : XSystem S α ι) : nPars (xFrameList Γ) = nPars Γ := by
  rw [nPars, nPars, xFrameList, List.filter_filter]
  congr 1
  refine List.filter_congr fun it _ => ?_
  cases it <;> simp [XItem.par, XItem.isSlack, XItem.dedVar]

/-- **Two readings of a frame list substituted item by item agree on each rule's value**: the rule
stands at one index, and the two images at that index are the same item. -/
theorem isubst_eq_of_frame_eq {Γ : XSystem S α ι} {ρ₁ μ₁ ρ₂ μ₂ : Subst S α α}
    (h : xSubstFo μ₁ (xSubstSo ρ₁ (xFrameList Γ)) = xSubstFo μ₂ (xSubstSo ρ₂ (xFrameList Γ)))
    {υ : S.Srt} {M₀ : Term S α υ} {v₀ : Val S α ι υ} (hmem : XItem.know M₀ v₀ ∈ Γ) :
    Val.isubst (diag μ₁) v₀ = Val.isubst (diag μ₂) v₀ := by
  obtain ⟨j, hj, hjN⟩ := List.mem_iff_getElem.mp (mem_xFrameList_of_know hmem)
  have h' := congrArg (fun L => L[j]?) h
  simp only [xSubstFo, xSubstSo, List.getElem?_map, List.getElem?_eq_getElem hj, hjN,
    Option.map_some, XItem.substSo, XItem.substFo, Option.some.injEq, XItem.know.injEq,
    heq_eq_eq, true_and] at h'
  exact h'.2

end CutFacts

/-! ## The norm-based facts without the item at the cut -/

section CutNormFacts

variable [DecidableEq (Sigma α)] {R : Rules S α}

/-- **The facts of `Φ^𝒩, 𝒞` without the frame item at index `k`**: the constraints, and the
norm-based rules other than the one standing at that index of the frame list. This is what the
`A`-free replay of `lem:inv_deduc_local`(1) is read over, `lem:secrets`' hypothesis (3a) from the
source to the pre-resolved system with the added rule cut out. -/
def xFactsNormCut (R : Rules S α) (Γ : XSystem S α ι) (k : ℕ) : Set (XFact S α ι) :=
  {F | (∃ X : α F.1, F.2.1 = Term.var X ∧ XItem.ded X F.2.2 ∈ Γ) ∨
    (XItem.know F.2.1 F.2.2 ∈ (xFrameList Γ).eraseIdx k ∧ XNormBased R Γ F.2.2)}

theorem xFactsNormCut_subset_xFactsCut (Γ : XSystem S α ι) (k : ℕ) :
    xFactsNormCut R Γ k ⊆ xFactsCut Γ k := fun _ h => h.imp id And.left

theorem xFactsNormCut_subset_xFactsNorm (Γ : XSystem S α ι) (k : ℕ) :
    xFactsNormCut R Γ k ⊆ xFactsNorm R Γ := by
  rintro ⟨τ, M, t⟩ (⟨X, hM, hX⟩ | ⟨hr, hnb⟩)
  · exact Or.inl ⟨X, hM, hX⟩
  · exact Or.inr ⟨xFrameList_subset (List.mem_of_mem_eraseIdx hr), hnb⟩

/-- **At a cut they are facts of `Φ^𝒩, 𝒞` of the system with the cut item removed.** -/
theorem xFactsNormCut_subset_cut {Λ₁ Λ₂ : XSystem S α ι} {it : XItem S α ι}
    (hit : XItem.isFrame it = true) {k : ℕ} (hk : (xFrameList Λ₁).length = k) :
    xFactsNormCut R (Λ₁ ++ it :: Λ₂) k ⊆ xFactsNorm R (Λ₁ ++ Λ₂) := by
  rintro ⟨τ, M, t⟩ (⟨X, hM, hX⟩ | ⟨hr, hnb⟩)
  · refine Or.inl ⟨X, hM, ?_⟩
    rcases List.mem_append.mp hX with h | h
    · exact List.mem_append_left _ h
    · rcases List.mem_cons.mp h with rfl | h
      · simp [XItem.isFrame, XItem.dedVar] at hit
      · exact List.mem_append_right _ h
  · rw [xFrameList_eraseIdx_cut hit hk] at hr
    exact Or.inr ⟨xFrameList_subset hr, hnb.mono (le_of_eq (xNormVals_cut hit))⟩

/-- **And conversely**: the facts of `Φ^𝒩, 𝒞` of the system without the cut item are facts of the
system without the item at the cut's index. -/
theorem xFactsNorm_subset_xFactsNormCut_cut {Λ₁ Λ₂ : XSystem S α ι} {it : XItem S α ι}
    (hit : XItem.isFrame it = true) {k : ℕ} (hk : (xFrameList Λ₁).length = k) :
    xFactsNorm R (Λ₁ ++ Λ₂) ⊆ xFactsNormCut R (Λ₁ ++ it :: Λ₂) k := by
  rintro ⟨τ, M, t⟩ (⟨X, hM, hX⟩ | ⟨hr, hnb⟩)
  · exact Or.inl ⟨X, hM, subset_cut Λ₁ Λ₂ it hX⟩
  · refine Or.inr ⟨?_, hnb.mono (le_of_eq (xNormVals_cut hit).symm)⟩
    rw [xFrameList_eraseIdx_cut hit hk]
    exact mem_xFrameList_of_know hr

end CutNormFacts

section Cut

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **The rule `Project` resolves a constraint by stands at another index than the cut**, when the
constraint is `⪯` the recipe at the cut (`cor:appl_context`, `XAwayOk`): that recipe is `⪰` the
constraint's variable, while a recipe legal at the constraint's position needs no parameter
published after it and does not mention its variable. -/
theorem project_rule_mem_eraseIdx {Γ : XSystem S α ι} {k : ℕ} {τ₀ : S.Srt} {M₀ : Term S α τ₀}
    {u₀ : Val S α ι τ₀} (hwf : XSysWF Γ) (hk : (xFrameList Γ)[k]? = some (XItem.know M₀ u₀))
    (haway : XAwayOk Γ (some ⟨τ₀, M₀⟩)) {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ}
    {v : Val S α ι τ} {N : Term S α τ} {t : Val S α ι τ} (hΓ : Γ = Γ₁ ++ XItem.ded X v :: Γ₂)
    (hrule : XItem.know N t ∈ Γ) (hleg : XRecipeOpen Γ₁ N)
    (hXN : (⟨τ, X⟩ : Sigma α) ∉ N.varFinset) (hnv : ∀ x : α τ, v ≠ fun _ => Term.var x) :
    XItem.know N t ∈ (xFrameList Γ).eraseIdx k := by
  obtain ⟨j, hj, hjN⟩ := List.mem_iff_getElem.mp (mem_xFrameList_of_know hrule)
  refine List.mem_eraseIdx_iff_getElem.mpr ⟨j, hj, ?_, hjN⟩
  rintro rfl
  rw [List.getElem?_eq_getElem hj, hjN, Option.some.injEq, XItem.know.injEq] at hk
  obtain ⟨rfl, hNM, -⟩ := hk
  obtain rfl : N = M₀ := eq_of_heq hNM
  obtain ⟨hprec, -⟩ := haway _ rfl
  have hXv : XItem.ded X v ∈ Γ := by
    rw [hΓ]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  have hXv' : (⟨τ, X⟩ : Sigma α) ∈ xVnps Γ :=
    mem_xVnps.mpr ⟨v, hXv, Or.inl (Or.inl ⟨X, hXv, hnv⟩)⟩
  rcases hprec _ hXv' with hin | hlt
  · exact hXN hin
  · -- a legal recipe needs no parameter published after the constraint
    dsimp only at hlt
    subst hΓ
    have hX₁ : (⟨τ, X⟩ : Sigma α) ∉ xDed Γ₁ := (not_mem_xDed_of_dedVar hwf rfl).1
    have hlevX := dedLevel_append_ded (Γ₂ := Γ₂) (t := v) hX₁
    have hmax : maxpar (Γ₁ ++ XItem.ded X v :: Γ₂) N ≤ nPars Γ₁ := by
      refine Finset.sup_le fun q hq => ?_
      rcases hleg.2 (Finset.mem_coe.mpr hq) with hq' | hq'
      · rw [parLevel_append_of_mem Γ₁ _ q hq']
        exact parLevel_le_nPars Γ₁ q
      · have hnot : q ∉ xPars (Γ₁ ++ XItem.ded X v :: Γ₂) := fun hc =>
          hwf.not_mem_xDed hc (by rw [xDed_append]; exact Or.inl hq')
        have h0 : ¬ 0 < parLevel (Γ₁ ++ XItem.ded X v :: Γ₂) q :=
          fun hc => hnot ((parLevel_pos_iff _ q).mp hc)
        omega
    omega

/-- **A pre-resolution step replays the derivations that avoid the rule at index `k`**, when the
constraint it resolves is `⪯` that rule's recipe (`cor:appl_context`, `XAwayOk`): the rules at the
other indices go to the other indices, the other constraints travel, and the resolved constraint is
replaced by a derivation from constraints or by a rule legal at its position — which is not the rule
at `k` (`project_rule_mem_eraseIdx`). -/
theorem xDed_cut_of_resolveData {Γ Γ' : XSystem S α ι} {ρ μ : Subst S α α} {k : ℕ}
    {τ₀ : S.Srt} {M₀ : Term S α τ₀} {u₀ : Val S α ι τ₀}
    (hwf : XSysWF Γ) (hdata : XResolveData Γ Γ' ρ μ)
    (hk : (xFrameList Γ)[k]? = some (XItem.know M₀ u₀))
    (haway : XAwayOk Γ (some ⟨τ₀, M₀⟩)) :
    ∀ {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}, XDed (xFactsCut Γ k) M t →
      XDed (xFactsCut Γ' k) (M.subst ρ) (Val.isubst (diag μ) t) := by
  obtain ⟨hframe, τᵣ, X, v, hXv, hfix, hded, -, -, hres⟩ := hdata
  intro τ₁ M₁ t₁ hded'
  refine XDed.map_of_facts (F := xFactsCut Γ k) (F' := xFactsCut Γ' k) (ρ := ρ) (μ := μ)
    (fun τ M t hF => ?_) hded'
  have hF' : (∃ Y : α τ, M = Term.var Y ∧ XItem.ded Y t ∈ Γ) ∨
      XItem.know M t ∈ (xFrameList Γ).eraseIdx k := hF
  rcases hF' with ⟨Y, rfl, hY⟩ | hr
  · by_cases hYX : (⟨τ, Y⟩ : Sigma α) = ⟨τᵣ, X⟩
    · -- the constraint the step resolves
      obtain ⟨rfl, hYX'⟩ := Sigma.mk.inj_iff.mp hYX
      obtain rfl : Y = X := eq_of_heq hYX'
      obtain rfl : t = v := ded_val_eq hwf hY hXv
      rw [Term.subst_var]
      rcases hres with hres | ⟨N, t', Γ₁, Γ₂, hΓ, hrule, hρX, hleg, hXN, hnv, hunif⟩
      · exact hres.mono fun F hF => Or.inl hF
      · rw [hρX, ← hunif]
        have hN : N.subst ρ = N :=
          Term.subst_eq_self_of_eq_var fun p hp => hfix p fun hc => hXN (hc ▸ hp)
        have h1 := mem_eraseIdx_of_frame_eq hframe
          (project_rule_mem_eraseIdx hwf hk haway hΓ hrule hleg hXN hnv)
        rw [hN] at h1
        exact .fact (Or.inr h1)
    · -- another constraint travels
      rw [Term.subst_var, hfix ⟨τ, Y⟩ hYX]
      exact .fact (Or.inl ⟨Y, rfl, hded τ Y t hY hYX⟩)
  · exact .fact (Or.inr (mem_eraseIdx_of_frame_eq hframe hr))

/-- **The same over the norm-based facts**: the normalisation conditions travel, so a norm-based
value stays norm-based, and the value `Project` resolves a constraint by is a non-pre-resolved term
of the source, a subterm of a normalised one (`XNpsOk`). -/
theorem xDedNorm_cut_of_resolveData {R : Rules S α} {Γ Γ' : XSystem S α ι} {ρ μ : Subst S α α}
    {k : ℕ} {τ₀ : S.Srt} {M₀ : Term S α τ₀} {u₀ : Val S α ι τ₀}
    (hwf : XSysWF Γ) (hok : XNpsOk Γ) (hdata : XResolveData Γ Γ' ρ μ)
    (hk : (xFrameList Γ)[k]? = some (XItem.know M₀ u₀))
    (haway : XAwayOk Γ (some ⟨τ₀, M₀⟩)) :
    ∀ {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}, XDed (xFactsNormCut R Γ k) M t →
      XDed (xFactsNormCut R Γ' k) (M.subst ρ) (Val.isubst (diag μ) t) := by
  obtain ⟨hframe, τᵣ, X, v, hXv, hfix, hded, hnorm, -, hres⟩ := hdata
  have hnorms : valImg μ (xNormVals Γ) ⊆ xNormVals Γ' := by
    rintro q ⟨p, hp, rfl⟩
    exact hnorm _ _ hp
  intro τ₁ M₁ t₁ hded'
  refine XDed.map_of_facts (F := xFactsNormCut R Γ k) (F' := xFactsNormCut R Γ' k) (ρ := ρ)
    (μ := μ) (fun τ M t hF => ?_) hded'
  have hF' : (∃ Y : α τ, M = Term.var Y ∧ XItem.ded Y t ∈ Γ) ∨
      (XItem.know M t ∈ (xFrameList Γ).eraseIdx k ∧ XNormBased R Γ t) := hF
  rcases hF' with ⟨Y, rfl, hY⟩ | ⟨hr, hnb⟩
  · by_cases hYX : (⟨τ, Y⟩ : Sigma α) = ⟨τᵣ, X⟩
    · -- the constraint the step resolves
      obtain ⟨rfl, hYX'⟩ := Sigma.mk.inj_iff.mp hYX
      obtain rfl : Y = X := eq_of_heq hYX'
      obtain rfl : t = v := ded_val_eq hwf hY hXv
      rw [Term.subst_var]
      rcases hres with hres | ⟨N, t', Γ₁, Γ₂, hΓ, hrule, hρX, hleg, hXN, hnv, hunif⟩
      · exact hres.mono fun F hF => Or.inl hF
      · rw [hρX, ← hunif]
        have hN : N.subst ρ = N :=
          Term.subst_eq_self_of_eq_var fun p hp => hfix p fun hc => hXN (hc ▸ hp)
        have h1 := mem_eraseIdx_of_frame_eq hframe
          (project_rule_mem_eraseIdx hwf hk haway hΓ hrule hleg hXN hnv)
        rw [hN] at h1
        refine .fact (Or.inr ⟨h1, ?_⟩)
        -- the value is the resolved constraint's, a subterm of a normalised one
        rw [hunif]
        refine XNormBased.map (R := R) (Or.inl fun p hp j => ?_) hnorms
        rw [Set.mem_singleton_iff] at hp
        subst hp
        exact hok.nps _ (Or.inl ⟨_, hXv, hnv⟩) j
    · -- another constraint travels
      rw [Term.subst_var, hfix ⟨τ, Y⟩ hYX]
      exact .fact (Or.inl ⟨Y, rfl, hded τ Y t hY hYX⟩)
  · exact .fact (Or.inr ⟨mem_eraseIdx_of_frame_eq hframe hr, hnb.map hnorms⟩)

end Cut

/-! ## The bundle a run carries -/

section CutRun

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α}

/-- **What a pre-resolution run carries for the replay past the rule at index `k`**: the frame list
substituted item by item, the record fixing the parameters and bounded by the arities of the
variables it solves (its images legal in the new system), the stratification pre-order transported,
the derivations avoiding the rule replayed, the normality conditions carried and their pullback for
the rules of the source. -/
structure XCutRun (R : Rules S α) (i : ι) (Γ Δ : XSystem S α ι) (ρ μ : Subst S α α) (k : ℕ) :
    Prop where
  frame : xFrameList Δ = xSubstFo μ (xSubstSo ρ (xFrameList Γ))
  pars : ∀ p ∈ xPars Γ, ρ p.1 p.2 = Term.var p.2
  parLev : ∀ p : Sigma α, parLevel Δ p = parLevel Γ p
  record : ∀ p ∈ xDed Γ, maxpar Δ (ρ p.1 p.2) ≤ dedLevel Γ p ∧ maxar Δ (ρ p.1 p.2) ≤ dedLevel Γ p ∧
    ↑(ρ p.1 p.2).varFinset ⊆ xPars Δ ∪ xDed Δ
  prec : ∀ {τ τ' : S.Srt} (M : Term S α τ) (N : Term S α τ'),
    ↑M.varFinset ⊆ xPars Γ ∪ xDed Γ → XPrec Γ M N → XPrec Δ (M.subst ρ) (N.subst ρ)
  precS : ∀ {M N : STerm S α}, ↑M.2.varFinset ⊆ xPars Γ ∪ xDed Γ → XPrecS Γ M N →
    XPrecS Δ (⟨M.1, M.2.subst ρ⟩ : STerm S α) ⟨N.1, N.2.subst ρ⟩
  rep : ∀ {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}, XDed (xFactsCut Γ k) M t →
    XDed (xFactsCut Δ k) (M.subst ρ) (Val.isubst (diag μ) t)
  repNorm : ∀ {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}, XDed (xFactsNormCut R Γ k) M t →
    XDed (xFactsNormCut R Δ k) (M.subst ρ) (Val.isubst (diag μ) t)
  norm : ∀ {υ : S.Srt} (u : Val S α ι υ), XItem.norm u ∈ Γ →
    XItem.norm (Val.isubst (diag μ) u) ∈ Δ
  normPull : ∀ {υ : S.Srt} (M₀ : Term S α υ) (v₀ : Val S α ι υ), XItem.know M₀ v₀ ∈ Γ →
    XNormBased R Δ (Val.isubst (diag μ) v₀) → XNormBased R Γ v₀

variable {i : ι} {k : ℕ}

/-- The parameters do not move. -/
theorem XCutRun.pars_eq {Γ Δ : XSystem S α ι} {ρ μ : Subst S α α}
    (h : XCutRun R i Γ Δ ρ μ k) : xPars Δ = xPars Γ := by
  ext p
  rw [← parLevel_pos_iff, ← parLevel_pos_iff, h.parLev]

/-- A rule of the source travels. -/
theorem XCutRun.know_mem {Γ Δ : XSystem S α ι} {ρ μ : Subst S α α}
    (h : XCutRun R i Γ Δ ρ μ k) {υ : S.Srt} {M₀ : Term S α υ} {v₀ : Val S α ι υ}
    (hmem : XItem.know M₀ v₀ ∈ Γ) :
    XItem.know (M₀.subst ρ) (Val.isubst (diag μ) v₀) ∈ Δ := by
  refine xFrameList_subset ?_
  rw [h.frame]
  exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, mem_xFrameList_of_know hmem, rfl⟩, rfl⟩

/-- The empty run. -/
theorem XCutRun.rfl' (hwf : XSysWF Γ) : XCutRun R i Γ Γ Term.idSubst Term.idSubst k where
  frame := by rw [xSubstSo_id, xSubstFo_id]
  pars := fun _ _ => rfl
  parLev := fun _ => rfl
  record := fun p hp => by
    refine ⟨?_, ?_, ?_⟩
    · rw [Term.idSubst, maxpar_var, Sigma.eta]
      have h0 : ¬ 0 < parLevel Γ p := fun hc => hwf.not_mem_xDed ((parLevel_pos_iff Γ p).mp hc) hp
      omega
    · rw [Term.idSubst, maxar_var]
    · rw [Term.idSubst, Term.varFinset_var, Finset.coe_singleton, Set.singleton_subset_iff]
      exact Or.inr hp
  prec := fun M N _ h => by rwa [Term.subst_id, Term.subst_id]
  precS := fun _ h => by simpa using h
  rep := fun h => by rwa [Term.subst_id, isubst_diag_id]
  repNorm := fun h => by rwa [Term.subst_id, isubst_diag_id]
  norm := fun u hu => by rwa [isubst_diag_id]
  normPull := fun _ _ _ hnb => by rwa [isubst_diag_id] at hnb

/-- **A recipe legal at the source is legal, substituted, at the target.** -/
theorem XCutRun.varFinset_subst_subset {Γ Δ : XSystem S α ι} {ρ μ : Subst S α α}
    (h : XCutRun R i Γ Δ ρ μ k) {τ : S.Srt} {M : Term S α τ}
    (hM : ↑M.varFinset ⊆ xPars Γ ∪ xDed Γ) :
    ↑(M.subst ρ).varFinset ⊆ xPars Δ ∪ xDed Δ := by
  intro r hr
  rw [Finset.mem_coe, Term.varFinset_subst, Finset.mem_biUnion] at hr
  obtain ⟨q, hq, hr⟩ := hr
  rcases hM (Finset.mem_coe.mpr hq) with hq' | hq'
  · rw [h.pars q hq', Term.varFinset_var, Finset.mem_singleton] at hr
    subst hr
    rw [h.pars_eq]
    exact Or.inl hq'
  · exact (h.record q hq').2.2 (Finset.mem_coe.mpr hr)

/-- **The number of parameters does not move**: parameters are frame items, and substitution keeps
them parameters. -/
theorem XCutRun.nPars_eq {Γ Δ : XSystem S α ι} {ρ μ : Subst S α α}
    (h : XCutRun R i Γ Δ ρ μ k) : nPars Δ = nPars Γ := by
  rw [← nPars_xFrameList Δ, h.frame, nPars_substFo, nPars_substSo, nPars_xFrameList]

/-- **`maxar` does not rise through the run** for a recipe legal at the source: a parameter's
image is itself, of arity `0`, and a constraint variable's image has `maxar` within its arity. -/
theorem XCutRun.maxar_le {Γ Δ : XSystem S α ι} {ρ μ : Subst S α α} (hwfΔ : XSysWF Δ)
    (h : XCutRun R i Γ Δ ρ μ k) {τ : S.Srt} {N : Term S α τ}
    (hN : ↑N.varFinset ⊆ xPars Γ ∪ xDed Γ) : maxar Δ (N.subst ρ) ≤ maxar Γ N := by
  rw [maxar_subst]
  refine Finset.sup_le fun q hq => ?_
  rcases hN (Finset.mem_coe.mpr hq) with hq' | hq'
  · have hq'' : q ∈ xPars Δ := by rw [h.pars_eq]; exact hq'
    rw [h.pars q hq', maxar_var, dedLevel_eq_zero_of_not_mem (hwfΔ.not_mem_xDed hq'')]
    exact Nat.zero_le _
  · exact le_trans (h.record q hq').2.1 (dedLevel_le_maxar hq)

/-- **And `maxpar` rises at most to the larger of `maxpar` and `maxar`.** -/
theorem XCutRun.maxpar_le {Γ Δ : XSystem S α ι} {ρ μ : Subst S α α}
    (h : XCutRun R i Γ Δ ρ μ k) {τ : S.Srt} {N : Term S α τ}
    (hN : ↑N.varFinset ⊆ xPars Γ ∪ xDed Γ) :
    maxpar Δ (N.subst ρ) ≤ max (maxpar Γ N) (maxar Γ N) := by
  rw [maxpar_subst]
  refine Finset.sup_le fun q hq => ?_
  rcases hN (Finset.mem_coe.mpr hq) with hq' | hq'
  · rw [h.pars q hq', maxpar_var, h.parLev]
    exact le_trans (parLevel_le_maxpar hq) (le_max_left _ _)
  · exact le_trans (h.record q hq').1 (le_trans (dedLevel_le_maxar hq) (le_max_right _ _))

/-- **A recipe whose bounds at the source lie below a recipe's `maxpar` at the target is `⪯` it
there**: its parameters stay within that `maxpar`, and its constraint variables keep arities
below it. -/
theorem XCutRun.xPrec_of_bounds {Γ Δ : XSystem S α ι} {ρ μ : Subst S α α} (hwfΔ : XSysWF Δ)
    (h : XCutRun R i Γ Δ ρ μ k) {τ τ' : S.Srt} {N : Term S α τ} {M : Term S α τ'}
    (hN : ↑N.varFinset ⊆ xPars Γ ∪ xDed Γ) (hpar : maxpar Γ N ≤ maxpar Δ M)
    (har : maxar Γ N < maxpar Δ M) : XPrec Δ (N.subst ρ) M := by
  refine ⟨le_trans (h.maxpar_le hN) (max_le hpar (le_of_lt har)), fun p hp => Or.inr ?_⟩
  rw [Term.varFinset_subst, Finset.mem_biUnion] at hp
  obtain ⟨q, hq, hp⟩ := hp
  rcases hN (Finset.mem_coe.mpr hq) with hq' | hq'
  · rw [h.pars q hq', Term.varFinset_var, Finset.mem_singleton] at hp
    subst hp
    have hq'' : q ∈ xPars Δ := by rw [h.pars_eq]; exact hq'
    rw [dedLevel_eq_zero_of_not_mem (hwfΔ.not_mem_xDed hq'')]
    exact lt_of_le_of_lt (Nat.zero_le _) har
  · exact lt_of_le_of_lt (le_trans (dedLevel_le_maxar hp)
      (le_trans (h.record q hq').2.1 (dedLevel_le_maxar hq))) har

/-- **Two runs compose**, the bounds on the record through `maxpar_subst`/`maxar_subst` and the
legality of the first record's images in the middle system. -/
theorem XCutRun.trans {Γ Γ' Δ : XSystem S α ι} {ρ₁ μ₁ ρ₂ μ₂ : Subst S α α} (hwfΔ : XSysWF Δ)
    (h₁ : XCutRun R i Γ Γ' ρ₁ μ₁ k) (h₂ : XCutRun R i Γ' Δ ρ₂ μ₂ k) :
    XCutRun R i Γ Δ (compSo ρ₁ ρ₂) (compSo μ₁ μ₂) k := by
  have hleg : ∀ {τ : S.Srt} (M : Term S α τ), ↑M.varFinset ⊆ xPars Γ ∪ xDed Γ →
      ↑(M.subst ρ₁).varFinset ⊆ xPars Γ' ∪ xDed Γ' := fun M hM => h₁.varFinset_subst_subset hM
  refine ⟨?_, fun p hp => ?_, fun p => (h₂.parLev p).trans (h₁.parLev p), fun p hp => ?_,
    fun M N hM h => ?_, fun hM h => ?_, fun h => ?_, fun h => ?_, fun u hu => ?_,
    fun M₀ v₀ hmem hnb => ?_⟩
  · rw [h₂.frame, h₁.frame, xSubstSo_xSubstFo, xSubstFo_xSubstFo, xSubstSo_xSubstSo]
  · have hp' : p ∈ xPars Γ' := by rw [h₁.pars_eq]; exact hp
    rw [compSo, h₁.pars p hp, Term.subst_var, h₂.pars p hp']
  · obtain ⟨hmp, hma, hl⟩ := h₁.record p hp
    have hcomp : compSo ρ₁ ρ₂ p.1 p.2 = (ρ₁ p.1 p.2).subst ρ₂ := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hcomp, maxpar_subst]
      refine Finset.sup_le fun q hq => ?_
      rcases hl (Finset.mem_coe.mpr hq) with hq' | hq'
      · rw [h₂.pars q hq', maxpar_var, h₂.parLev]
        exact le_trans (parLevel_le_maxpar hq) hmp
      · exact le_trans (h₂.record q hq').1 (le_trans (dedLevel_le_maxar hq) hma)
    · rw [hcomp, maxar_subst]
      refine Finset.sup_le fun q hq => ?_
      rcases hl (Finset.mem_coe.mpr hq) with hq' | hq'
      · have hq'' : q ∈ xPars Δ := by rw [h₂.pars_eq]; exact hq'
        rw [h₂.pars q hq', maxar_var, dedLevel_eq_zero_of_not_mem (hwfΔ.not_mem_xDed hq'')]
        exact Nat.zero_le _
      · exact le_trans (h₂.record q hq').2.1 (le_trans (dedLevel_le_maxar hq) hma)
    · rw [hcomp, Term.varFinset_subst]
      intro r hr
      rw [Finset.mem_coe, Finset.mem_biUnion] at hr
      obtain ⟨q, hq, hr⟩ := hr
      rcases hl (Finset.mem_coe.mpr hq) with hq' | hq'
      · rw [h₂.pars q hq', Term.varFinset_var, Finset.mem_singleton] at hr
        subst hr
        rw [h₂.pars_eq]
        exact Or.inl hq'
      · exact (h₂.record q hq').2.2 (Finset.mem_coe.mpr hr)
  · rw [Term.subst_compSo, Term.subst_compSo]
    exact h₂.prec _ _ (hleg M hM) (h₁.prec M N hM h)
  · have h' := h₂.precS (hleg _ hM) (h₁.precS hM h)
    simpa only [Term.subst_compSo] using h'
  · rw [Term.subst_compSo, isubst_diag_compSo]
    exact h₂.rep (h₁.rep h)
  · rw [Term.subst_compSo, isubst_diag_compSo]
    exact h₂.repNorm (h₁.repNorm h)
  · rw [isubst_diag_compSo]
    exact h₂.norm _ (h₁.norm u hu)
  · rw [isubst_diag_compSo] at hnb
    exact h₁.normPull M₀ v₀ hmem (h₂.normPull _ _ (h₁.know_mem hmem) hnb)

end CutRun

/-! ## The bundle along a run -/

section CutStep

variable [Kinds S] [DecidableEq (Sigma α)] [Nonempty ι] [Subsingleton ι] {R : Rules S α} {i : ι}
  {k : ℕ}

/-- **One pre-resolution step gives the bundle**, when the first component has not moved: the frame
equation, the record and the levels are the step's (`exists_xPrecOf_xVnps_of_step`), the order is
transported by `xPrec_subst`/`xPrecS_subst`, the replay is `xDed_cut_of_resolveData`, the normality
pullback is `xFrameList_of_xStep`'s read at the step's own unifier through
`isubst_eq_of_frame_eq`; the cut item is substituted at its index, and the excused recipe stays
`⪰` everything unresolved (`xAwayOk_of_record`). -/
theorem exists_cutStep (i : ι) {Γ Δ : XSystem S α ι} (hwf : XSysWF Γ) (hstrat : XStrat Γ)
    (hok : XNpsOk Γ) (hstep : XStep Γ (some Δ)) (heq : xNarr R Δ i = xNarr R Γ i)
    {τ₀ : S.Srt} {M₀ : Term S α τ₀} {u₀ : Val S α ι τ₀}
    (hk : (xFrameList Γ)[k]? = some (XItem.know M₀ u₀)) (haway : XAwayOk Γ (some ⟨τ₀, M₀⟩)) :
    ∃ ρ μ : Subst S α α, XCutRun R i Γ Δ ρ μ k ∧
      (xFrameList Δ)[k]? = some (XItem.know (M₀.subst ρ) (Val.isubst (diag μ) u₀)) ∧
      XAwayOk Δ (some ⟨τ₀, M₀.subst ρ⟩) := by
  have hwf' := xSysWF_of_step hwf hstep
  obtain ⟨ρ, μ, hlev, hrec, -, -, hprec, -, -, hdata⟩ :=
    exists_xPrecOf_xVnps_of_step hwf hwf' hstrat hstep
  obtain ⟨ρ₂, ν₂, hfr₂, hpull₂⟩ := xFrameList_of_xStep (R := R) i hstep heq
  obtain ⟨hframe, τᵣ, X, v, hXv, hfix, hded, hnorm, hleg, -⟩ := id hdata
  refine ⟨ρ, μ, ⟨hframe, hrec.1, hlev.1, fun p hp => ⟨(hrec.2 p hp).1, (hrec.2 p hp).2, ?_⟩,
    fun M N hM h => xPrec_subst hwf' hlev hrec hM h, fun hM h => xPrecS_subst hwf' hlev hrec hM h,
    fun h => xDed_cut_of_resolveData hwf hdata hk haway h,
    fun h => xDedNorm_cut_of_resolveData hwf hok hdata hk haway h, fun u hu => hnorm _ u hu,
    fun N₀ v₀ hmem hnb => ?_⟩, ?_, xAwayOk_of_record hlev hrec hprec haway⟩
  · -- the record's images are legal: the resolved variable's by the step, the others fixed and
    -- still constrained
    by_cases hpX : p = ⟨τᵣ, X⟩
    · subst hpX
      exact hleg
    · rw [hfix p hpX, Term.varFinset_var, Finset.coe_singleton, Set.singleton_subset_iff]
      obtain ⟨it, hit, hpit⟩ := List.mem_map.mp hp
      cases it with
      | ded Y u =>
        rw [XItem.dedVar, Option.some.injEq] at hpit
        subst hpit
        exact Or.inr (mem_xDed_of_mem (hded _ Y u hit hpX))
      | _ => cases hpit
  · rw [isubst_eq_of_frame_eq (hframe.symm.trans hfr₂) hmem] at hnb
    exact hpull₂ _ N₀ v₀ hmem hnb
  · rw [hframe]
    simp only [xSubstFo, xSubstSo, List.getElem?_map, hk, Option.map_some]
    rfl

/-- **And so does a whole pre-resolution run**, the first component not having moved across it:
the bundles compose (`XCutRun.trans`), and the narr equality at each step is read off the
monotonicity of the pre-resolution rules and `Discard` along the run (`xTermPreStep_of_prioStar`),
as `xFrameList_of_preStar` does. -/
theorem exists_cutRun (i : ι) (hR : R.Finite) {Γ Δ : XSystem S α ι}
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (hok : XNpsOk Γ) (hrun : XPreStar Γ Δ)
    (heq : xNarr R Δ i = xNarr R Γ i) {τ₀ : S.Srt} {M₀ : Term S α τ₀} {u₀ : Val S α ι τ₀}
    (hk : (xFrameList Γ)[k]? = some (XItem.know M₀ u₀)) (haway : XAwayOk Γ (some ⟨τ₀, M₀⟩)) :
    ∃ ρ μ : Subst S α α, XCutRun R i Γ Δ ρ μ k ∧
      (xFrameList Δ)[k]? = some (XItem.know (M₀.subst ρ) (Val.isubst (diag μ) u₀)) ∧
      XAwayOk Δ (some ⟨τ₀, M₀.subst ρ⟩) := by
  have : Finite ι := Finite.of_subsingleton
  revert heq
  induction hrun with
  | refl =>
    exact fun _ => ⟨Term.idSubst, Term.idSubst, XCutRun.rfl' hwf,
      by rwa [Term.subst_id, isubst_diag_id], by rwa [Term.subst_id]⟩
  | @tail Θ Λ hrun hstep ih =>
    intro heq
    have hwfΘ := xSysWF_of_prioStar hwf hrun.toPrioStar
    have hstratΘ := xStrat_of_prioStar hwf hstrat hrun.toPrioStar
    have h1 : xNarr R Θ i ≤ xNarr R Γ i :=
      (xTermPreStep_of_prioStar i hR hwf hstrat hok hrun.toPrioStar).pre.narr
    have h2 : xNarr R Λ i ≤ xNarr R Θ i :=
      (xTermPreStep_of_prioStep i hR hwfΘ hstratΘ (xNpsOk_of_prioStar hok hrun.toPrioStar)
        (.pre hstep)).pre.narr
    obtain ⟨ρ₀, μ₀, hcut₀, hk₀, haway₀⟩ := ih (by omega)
    obtain ⟨ρ₁, μ₁, hcut₁, hk₁, haway₁⟩ :=
      exists_cutStep (R := R) i hwfΘ hstratΘ (xNpsOk_of_prioStar hok hrun.toPrioStar) hstep
        (by omega) hk₀ haway₀
    refine ⟨compSo ρ₀ ρ₁, compSo μ₀ μ₁, hcut₀.trans (xSysWF_of_step hwfΘ hstep) hcut₁, ?_, ?_⟩
    · rw [hk₁, Term.subst_compSo, isubst_diag_compSo]
    · rw [Term.subst_compSo]
      exact haway₁

end CutStep

end Procedure
