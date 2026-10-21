import Preliminaires.FreeSymbols
import Preliminaires.SubtermConvergent

/-!
# `prop:symb_libres_syst_canoniques`: a canonical system contains no free symbol

The thesis' proof has two small gaps, noted in the review:

* in the case `l{T₀ ↦ x} = x` it uses `x =_E r'` to conclude that the sort is degenerate,
  which needs `x ∉ var(r')` — true, but unargued;
* it claims that for every `l' →*_R U`, `U` contains no instance of `l'`, which fails for
  the empty derivation `U = l'`.

Both are avoided here: convertible *normal* terms are equal, which settles the first case
outright, and the "no instance" step is replaced by counting occurrences of the symbol.
-/

namespace Preliminaires

open Relation

variable {S : Signature} {α : S.Srt → Type} {R : Rules S α}

/-! ## Small facts about terminating systems -/

/-- A terminating system cannot rewrite a term to itself. -/
theorem not_step_self (hterm : Terminating R) {τ : S.Srt} (t : Term S α τ) :
    ¬ Step R t t := by
  have key : ∀ y : Term S α τ, Acc (fun b a => Step R a b) y → ¬ Step R y y := by
    intro y hacc
    induction hacc with
    | intro z _ ih => intro hz; exact ih z hz hz
  exact key t ((hterm τ).apply t)

/-- If an instance is normal, so is the term. -/
theorem Normal.of_subst {τ : S.Srt} {t : Term S α τ} {σ : Subst S α α}
    (h : Normal R (t.subst σ)) : Normal R t :=
  fun _u hu => h _ (hu.subst σ)

/-- In an interreduced system, the proper subterms of a left-hand side are normal. -/
theorem normal_of_isProperSubterm_lhs {υ τ : S.Srt} {l r : Term S α υ} {v : Term S α τ}
    (hkept : Normal (R \ {(⟨υ, l, r⟩ : Rule S α)}) l) (hv : IsProperSubterm v l) :
    Normal R v := by
  intro u hu
  obtain ⟨ν, l₂, r₂, hmem₂, henc₂⟩ := Step.exists_rule hu
  by_cases hsame : (⟨ν, l₂, r₂⟩ : Rule S α) = ⟨υ, l, r⟩
  · -- `v` would contain an instance of `l`, impossible by size
    injection hsame with hν h2
    subst hν
    have hpair : (l₂, r₂) = (l, r) := eq_of_heq h2
    have hl : l₂ = l := congrArg Prod.fst hpair
    obtain ⟨w, hw, σ, hσ⟩ := henc₂
    have h1 : l₂.size ≤ w.size := by rw [hσ]; exact Term.size_le_subst _ _
    have h2' : w.size ≤ v.size := by
      cases hw with
      | refl _ => exact le_rfl
      | proper hwsub => exact le_of_lt (Term.size_lt_of_isProperSubterm hwsub)
    have h3 : v.size < l.size := Term.size_lt_of_isProperSubterm hv
    rw [hl] at h1
    omega
  · -- another rule reduces `l`
    have hencl : Encompasses l l₂ :=
      Encompasses.trans (show Encompasses l v from
        ⟨v, SubOrSelf.proper hv, Term.idSubst, (Term.subst_id v).symm⟩) henc₂
    obtain ⟨w', hw'⟩ := Step.of_encompasses hencl
      (Step.of_mem (p := ⟨ν, l₂, r₂⟩)
        (show (⟨ν, l₂, r₂⟩ : Rule S α) ∈ R \ {(⟨υ, l, r⟩ : Rule S α)} from ⟨hmem₂, hsame⟩))
    exact hkept w' hw'

section Occ

variable [DecidableEq S.Op]

/-- Substitution cannot remove occurrences of a symbol. -/
theorem occ_le_subst (h : S.Op) {τ : S.Srt} (t : Term S α τ) (σ : Subst S α α) :
    occ h t ≤ occ h (t.subst σ) := by
  induction t with
  | var x => simp
  | app f hf ts ih =>
    simp only [Term.subst_app, occ_app]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ => ih i) _

/-- If a term encompasses `l`, it has at least as many occurrences of `h` as `l`. -/
theorem occ_le_of_encompasses {h : S.Op} {τ τ' : S.Srt} {t : Term S α τ} {l : Term S α τ'}
    (henc : Encompasses t l) : occ h l ≤ occ h t := by
  obtain ⟨w, hw, σ, hσ⟩ := henc
  have h1 : occ h l ≤ occ h w := by rw [hσ]; exact occ_le_subst h l σ
  have h2 : occ h w ≤ occ h t := by
    cases hw with
    | refl _ => exact le_rfl
    | proper hwsub =>
      induction hwsub with
      | @direct τ' f hf ts i =>
        have hle : occ h (ts i) ≤ ∑ j, occ h (ts j) :=
          Finset.single_le_sum (f := fun j => occ h (ts j)) (fun j _ => Nat.zero_le _)
            (Finset.mem_univ i)
        simp only [occ_app]
        omega
      | @nested τ' f hf ts i υ a hsub ih =>
        have hle : occ h (ts i) ≤ ∑ j, occ h (ts j) :=
          Finset.single_le_sum (f := fun j => occ h (ts j)) (fun j _ => Nat.zero_le _)
            (Finset.mem_univ i)
        have := ih hσ (by rw [hσ]; exact occ_le_subst h l σ)
        simp only [occ_app]
        omega
  omega

end Occ

/-! ## The replacement acts syntactically on normal terms -/

/-- When the matched arguments and the replacement's own arguments are all normal, matching
modulo the theory is syntactic matching, so substituting the replaced subterm back returns
the original term. This is the thesis' "il est donc syntaxique". -/
theorem replaces_subst_back [DecidableEq (Sigma α)] (hconf : Confluent R)
    {ρ : ElemRepl S α} {x : α (S.resSort ρ.head)} (htarget : ρ.target = Term.var x)
    (hargs : ∀ i, Normal R (ρ.args i)) {τ : S.Srt} {s u : Term S α τ}
    (hs : Replaces R ρ s u) :
    (∀ (υ : S.Srt) (v : Term S α υ), IsProperSubterm v s → Normal R v) →
      (⟨S.resSort ρ.head, x⟩ : Sigma α) ∉ s.varFinset →
      u.subst (Term.substVar x (.app ρ.head rfl ρ.args)) = s := by
  induction hs with
  | var y =>
    intro _ hx
    have hy : (⟨_, y⟩ : Sigma α) ≠ ⟨S.resSort ρ.head, x⟩ := by
      intro hc
      exact hx (by simp [← hc])
    rw [Term.subst_var, Term.substVar_of_ne _ _ _ hy]
  | @hit υ t hτ hm =>
    intro hsub _
    subst hτ
    obtain ⟨hτ', ws, rfl, hconv⟩ := hm
    have hargs_eq : ws = ρ.args := by
      funext i
      exact ARS.eq_of_eqvGen_of_normal (hconf _)
        (hsub _ (ws i) (IsProperSubterm.direct hτ' ws i)) (hargs i) (hconv i)
    rw [htarget]
    simp [hargs_eq]
  | @miss υ f hf ts us _ _ ih =>
    intro hsub hx
    simp only [Term.subst_app]
    refine congrArg _ (funext fun i => ih i ?_ ?_)
    · exact fun ν v hv => hsub ν v (hv.trans (IsProperSubterm.direct hf ts i))
    · intro hc
      exact hx (by
        simp only [Term.varFinset_app, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨i, hc⟩)

/-! ## Freeness depends only on the theory -/

theorem ElemRepl.matches_of_conv_iff {E₁ E₂ : Rules S α}
    (h : ∀ (τ : S.Srt) (s t : Term S α τ), Conv E₁ s t ↔ Conv E₂ s t)
    {ρ : ElemRepl S α} {τ : S.Srt} {t : Term S α τ} (hm : ρ.Matches E₁ t) :
    ρ.Matches E₂ t := by
  obtain ⟨hτ, ws, rfl, hconv⟩ := hm
  exact ⟨hτ, ws, rfl, fun i => (h _ _ _).mp (hconv i)⟩

theorem Replaces.of_conv_iff {E₁ E₂ : Rules S α}
    (h : ∀ (τ : S.Srt) (s t : Term S α τ), Conv E₁ s t ↔ Conv E₂ s t)
    {ρ : ElemRepl S α} {τ : S.Srt} {s u : Term S α τ} (hr : Replaces E₁ ρ s u) :
    Replaces E₂ ρ s u := by
  induction hr with
  | var x => exact .var x
  | hit hτ hm => exact .hit hτ (ElemRepl.matches_of_conv_iff h hm)
  | miss hnm _ ih =>
    exact .miss (fun hc =>
      hnm (ElemRepl.matches_of_conv_iff (fun τ a b => (h τ a b).symm) hc)) ih

/-- Freeness only depends on the theory, not on the presentation. -/
theorem FreeSem.of_conv_iff {E₁ E₂ : Rules S α}
    (h : ∀ (τ : S.Srt) (s t : Term S α τ), Conv E₁ s t ↔ Conv E₂ s t) {g : S.Op}
    (hf : FreeSem E₁ g) : FreeSem E₂ g := by
  intro ρ hρ τ s t u v hst hsu htv
  exact (h _ _ _).mp (hf ρ hρ τ s t u v ((h _ _ _).mpr hst)
    (hsu.of_conv_iff fun τ a b => (h τ a b).symm)
    (htv.of_conv_iff fun τ a b => (h τ a b).symm))

/-! ## `prop:symb_libres_syst_canoniques` -/

section Main

variable [∀ τ, Infinite (α τ)]

/-- **`prop:symb_libres_syst_canoniques`.** The rules of a canonical system contain no symbol that
is free in the theory it generates. -/
theorem not_occurs_of_canonical (hcanon : Canonical R) {h : S.Op} (hfree : FreeSem R h)
    {υ : S.Srt} {l r : Term S α υ} (hp : (⟨υ, l, r⟩ : Rule S α) ∈ R) :
    ¬ Occurs h l ∧ ¬ Occurs h r := by
  classical
  obtain ⟨⟨hterm, hconf⟩, hinter⟩ := hcanon
  obtain ⟨hrnorm, hkept⟩ := hinter ⟨υ, l, r⟩ hp
  have hlr : Conv R l r := Relation.EqvGen.rel _ _ (Step.of_mem (p := ⟨υ, l, r⟩) hp)
  have hlr' : ReflTransGen (Step R) l r := .single (Step.of_mem (p := ⟨υ, l, r⟩) hp)
  have hlsub : ∀ (ν : S.Srt) (v : Term S α ν), IsProperSubterm v l → Normal R v :=
    fun ν v hv => normal_of_isProperSubterm_lhs hkept hv
  have hrsub : ∀ (ν : S.Srt) (v : Term S α ν), IsProperSubterm v r → Normal R v :=
    fun ν v hv => Normal.of_isProperSubterm hrnorm hv
  -- first: `h` does not occur in the left-hand side
  have hnl : ¬ Occurs h l := by
    intro hocc
    obtain ⟨args, hargsfree, hargssub, hmatch⟩ := exists_innermost (E := R) hocc
    obtain ⟨x, hx⟩ := exists_fresh_var (l.varFinset ∪ r.varFinset) (S.resSort h)
    have hxl : (⟨S.resSort h, x⟩ : Sigma α) ∉ l.varFinset := fun hc =>
      hx (Finset.mem_union_left _ hc)
    have hxr : (⟨S.resSort h, x⟩ : Sigma α) ∉ r.varFinset := fun hc =>
      hx (Finset.mem_union_right _ hc)
    set ρ : ElemRepl S α := ⟨h, args, .var x⟩ with hρ
    have hargsnormal : ∀ i, Normal R (args i) := fun i => hlsub _ _ (hargssub i)
    obtain ⟨u, hu⟩ := Replaces.total (E := R) ρ l
    obtain ⟨v, hv⟩ := Replaces.total (E := R) ρ r
    have hconv : Conv R u v := hfree ρ rfl υ l r u v hlr hu hv
    have hback_l := replaces_subst_back hconf (ρ := ρ) rfl hargsnormal hu hlsub hxl
    have hback_r := replaces_subst_back hconf (ρ := ρ) rfl hargsnormal hv hrsub hxr
    have hvnormal : Normal R v := by
      refine Normal.of_subst (σ := Term.substVar x (.app h rfl args)) ?_
      rw [hback_r]
      exact hrnorm
    obtain ⟨c, huc, hvc⟩ := ARS.joinable_of_eqvGen (hconf υ) hconv
    have hvc' : v = c := ARS.Normal.eq_of_reflTransGen hvnormal hvc
    subst hvc'
    have hocclt : occ h u < occ h l :=
      occ_replaces_lt (ρ := ρ) Occurs.var_inv hu (hmatch _)
    rcases huc.cases_head with heq | ⟨w, hstep, _⟩
    · have hlreq : l = r := by rw [← hback_l, ← hback_r, heq]
      have h0 : Step R l r := Step.of_mem (p := ⟨υ, l, r⟩) hp
      rw [← hlreq] at h0
      exact not_step_self hterm l h0
    · obtain ⟨ν, l₂, r₂, hmem₂, henc₂⟩ := Step.exists_rule hstep
      by_cases hsame : (⟨ν, l₂, r₂⟩ : Rule S α) = ⟨υ, l, r⟩
      · injection hsame with hν h2
        subst hν
        have hpair : (l₂, r₂) = (l, r) := eq_of_heq h2
        have hl₂ : l₂ = l := congrArg Prod.fst hpair
        have := occ_le_of_encompasses (h := h) (hl₂ ▸ henc₂)
        omega
      · have hencl : Encompasses l l₂ :=
          Encompasses.trans (show Encompasses l u from
            ⟨l, SubOrSelf.refl _, _, hback_l.symm⟩) henc₂
        obtain ⟨w', hw'⟩ := Step.of_encompasses hencl
          (Step.of_mem (p := ⟨ν, l₂, r₂⟩)
            (show (⟨ν, l₂, r₂⟩ : Rule S α) ∈ R \ {(⟨υ, l, r⟩ : Rule S α)} from
              ⟨hmem₂, hsame⟩))
        exact hkept w' hw'
  refine ⟨hnl, ?_⟩
  -- second: `h` does not occur in the right-hand side either
  intro hocc
  obtain ⟨args, hargsfree, hargssub, hmatch⟩ := exists_innermost (E := R) hocc
  obtain ⟨x, hx⟩ := exists_fresh_var (l.varFinset ∪ r.varFinset) (S.resSort h)
  set ρ : ElemRepl S α := ⟨h, args, .var x⟩ with hρ
  have hargsnormal : ∀ i, Normal R (args i) := fun i => hrsub _ _ (hargssub i)
  obtain ⟨v, hv⟩ := Replaces.total (E := R) ρ r
  have hul : Replaces R ρ l l := by
    have hsub := Replaces.subst_of_not_occurs (E := R) (ρ := ρ) (l := l)
      (show ¬ Occurs ρ.head l from hnl) (σ := Term.idSubst) (σ' := Term.idSubst)
      (fun ν z => Replaces.var z)
    simpa using hsub
  have hconv : Conv R l v := hfree ρ rfl υ l r l v hlr hul hv
  have hbackr := replaces_subst_back hconf (ρ := ρ) rfl hargsnormal hv hrsub
    (fun hc => hx (Finset.mem_union_right _ hc))
  have hvnormal : Normal R v := by
    refine Normal.of_subst (σ := Term.substVar x (.app h rfl args)) ?_
    rw [hbackr]
    exact hrnorm
  obtain ⟨c, hlc, hvc⟩ := ARS.joinable_of_eqvGen (hconf υ) hconv
  have hvc' : v = c := ARS.Normal.eq_of_reflTransGen hvnormal hvc
  subst hvc'
  have hveq : v = r := ARS.normalFormOf_unique (hconf υ) ⟨hlc, hvnormal⟩ ⟨hlr', hrnorm⟩
  have hocclt : occ h v < occ h r :=
    occ_replaces_lt (ρ := ρ) Occurs.var_inv hv (hmatch _)
  rw [hveq] at hocclt
  omega

/-- **`prop:presentation_theorie_st`, in full.** -/
theorem thesisReduct_spec {nf : Normaliser S α} (hsc : SubtermConvergent R) (hvf : VariantFree R)
    (hnf : ∀ τ (t : Term S α τ), NormalFormOf R t (nf τ t)) :
    SubtermConvergent (thesisReduct R nf) ∧ Interreduced (thesisReduct R nf) ∧
      (∀ (τ : S.Srt) (s t : Term S α τ), Conv (thesisReduct R nf) s t ↔ Conv R s t) ∧
      ∀ p ∈ thesisReduct R nf, ∀ g : S.Op, FreeSem R g →
        ¬ Occurs g p.lhs ∧ ¬ Occurs g p.rhs := by
  classical
  obtain ⟨hsc', hinter, hconvth⟩ := subtermConvergent_thesisReduct hsc hvf hnf
  refine ⟨hsc', hinter, hconvth, ?_⟩
  rintro ⟨ν, pl, pr⟩ hmem g hfree
  exact not_occurs_of_canonical ⟨hsc'.1, hinter⟩
    (hfree.of_conv_iff fun τ a b => (hconvth τ a b).symm) hmem

end Main

/-- **`prop:symb_libres_syst_canoniques`, as the procedure uses it**: no symbol a rule of a
canonical system mentions is free for the theory it generates. This is what §4.1's standing
convention asks of `ℛ` (procedure.tex:77, "les règles de `ℛ` ne contiennent aucun symbole libre dans
E") — which the thesis states as *without loss of generality*, citing interreduction, and which is
therefore not an assumption at all but a consequence of being canonical. -/
theorem not_freeSem_of_canonical [∀ τ, Infinite (α τ)] {R : Rules S α}
    (hcanon : Canonical R) :
    ∀ p ∈ R, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem R f := by
  classical
  intro p hp f hocc hfree
  obtain ⟨υ, l, r⟩ := p
  obtain ⟨hl, hr⟩ := not_occurs_of_canonical hcanon hfree hp
  rcases hocc with h | h
  · exact hl h
  · exact hr h

end Preliminaires
