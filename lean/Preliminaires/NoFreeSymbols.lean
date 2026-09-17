import Preliminaires.FreeSymbols
import Preliminaires.SubtermConvergent

/-!
# Proposition 2.7: a canonical system contains no free symbol

The thesis' proof has two small gaps, noted in the review:

* in the case `l{T₀ ↦ x} = x` it uses `x =_E r'` to conclude that the sort is degenerate,
  which needs `x ∉ var(r')` — true, but unargued;
* it claims that for every `l' →*_R U`, `U` contains no instance of `l'`, which fails for
  the empty derivation `U = l'`.

Both are avoided here. Convertible normal terms are *equal*, which settles the first case
outright (`v = x` forces `l = r`, and a rule `l → l` contradicts termination), and the
"no instance" step is replaced by counting occurrences of the symbol, which is what the
argument is really about.
-/

namespace Preliminaires

open ARS Relation

variable {S : Signature} {α : Type} {R : Rules S α}

/-! ## Small facts about terminating systems -/

/-- A terminating system cannot rewrite a term to itself. -/
theorem not_step_self (hterm : Terminating (Step R)) (t : Term S α) : ¬ Step R t t := by
  have key : ∀ y : Term S α, Acc (fun b a => Step R a b) y → ¬ Step R y y := by
    intro y hacc
    induction hacc with
    | intro z _ ih => intro hz; exact ih z hz hz
  exact key t (hterm.apply t)

/-- In a terminating system a rule cannot have a variable left-hand side, so variables are
in normal form. -/
theorem normal_var (hterm : Terminating (Step R)) (x : α) :
    Normal (Step R) (.var x : Term S α) := by
  intro u hu
  obtain ⟨n, hn, hnormal⟩ := exists_normalForm hterm (Term.var x : Term S α)
  have hstep := hu.subst (fun _ => n)
  simp only [Term.subst_var] at hstep
  exact hnormal _ hstep

/-- If an instance is normal, so is the term. -/
theorem Normal.of_subst {t : Term S α} {σ : α → Term S α}
    (h : Normal (Step R) (t.subst σ)) : Normal (Step R) t :=
  fun _u hu => h _ (hu.subst σ)

/-- In an interreduced system, the proper subterms of a left-hand side are normal. -/
theorem normal_of_isProperSubterm_lhs {l r v : Term S α}
    (hkept : Normal (Step (R \ {(l, r)})) l) (hv : IsProperSubterm v l) :
    Normal (Step R) v := by
  intro u hu
  obtain ⟨l₂, r₂, hmem₂, henc₂⟩ := Step.exists_rule hu
  by_cases hsame : (l₂, r₂) = (l, r)
  · -- `v` would contain an instance of `l`, impossible by size
    have hl : l₂ = l := congrArg Prod.fst hsame
    obtain ⟨w, hw, σ, hσ⟩ := henc₂
    have h1 : l₂.size ≤ w.size := by rw [hσ]; exact Term.size_le_subst _ _
    have h2 : w.size ≤ v.size := by
      rcases hw with rfl | hwsub
      · exact le_rfl
      · exact le_of_lt (Term.size_lt_of_isProperSubterm hwsub)
    have h3 : v.size < l.size := Term.size_lt_of_isProperSubterm hv
    rw [hl] at h1
    omega
  · -- another rule reduces `l`
    have hencl : Encompasses l l₂ :=
      Encompasses.trans (show Encompasses l v from ⟨v, Or.inr hv, Term.var,
        (Term.subst_id v).symm⟩) henc₂
    obtain ⟨w', hw'⟩ := Step.of_encompasses hencl
      (Step.of_mem (show (l₂, r₂) ∈ R \ {(l, r)} from ⟨hmem₂, hsame⟩))
    exact hkept w' hw'

section Occ

variable [DecidableEq S.Op]

/-- Substitution cannot remove occurrences of a symbol. -/
theorem occ_le_subst (h : S.Op) (t : Term S α) (σ : α → Term S α) :
    occ h t ≤ occ h (t.subst σ) := by
  induction t with
  | var x => simp
  | app f ts ih =>
    simp only [Term.subst_app, occ_app]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ => ih i) _

/-- If a term encompasses `l`, it has at least as many occurrences of `h` as `l`. -/
theorem occ_le_of_encompasses {h : S.Op} {t l : Term S α} (henc : Encompasses t l) :
    occ h l ≤ occ h t := by
  obtain ⟨w, hw, σ, hσ⟩ := henc
  have h1 : occ h l ≤ occ h w := by rw [hσ]; exact occ_le_subst h l σ
  have h2 : occ h w ≤ occ h t := occ_le_of_subOrSelf (by
    rcases hw with rfl | hwsub
    · exact Or.inl rfl
    · exact Or.inr hwsub)
  omega

end Occ

/-! ## The replacement acts syntactically on normal terms -/

section Syntactic

variable [DecidableEq α]

/-- When the matched arguments and the replacement's own arguments are all normal, matching
modulo the theory is syntactic matching, so substituting the replaced subterm back returns
the original term. This is the thesis' "il est donc syntaxique". -/
theorem replaces_subst_back (hconf : Confluent (Step R)) {ρ : ElemRepl S α} {x : α}
    (htarget : ρ.target = Term.var x) (hargs : ∀ i, Normal (Step R) (ρ.args i))
    {s u : Term S α} (hs : Replaces R ρ s u) :
    (∀ v, IsProperSubterm v s → Normal (Step R) v) → x ∉ s.varFinset →
      u.subst (fun z => if z = x then Term.app ρ.head ρ.args else Term.var z) = s := by
  induction hs with
  | var y =>
    intro _ hx
    have hy : y ≠ x := fun hc => hx (by simp [hc])
    simp [hy]
  | @hit t hm =>
    intro hsub _
    obtain ⟨ws, rfl, hconv⟩ := hm
    have hargs_eq : ws = ρ.args := by
      funext i
      exact eq_of_eqvGen_of_normal hconf
        (hsub (ws i) (IsProperSubterm.direct ws i)) (hargs i) (hconv i)
    rw [htarget]
    simp [hargs_eq]
  | @miss f ts us _ _ ih =>
    intro hsub hx
    simp only [Term.subst_app]
    refine congrArg _ (funext fun i => ih i ?_ ?_)
    · exact fun v hv => hsub v (hv.trans (IsProperSubterm.direct ts i))
    · intro hc
      exact hx (by
        simp only [Term.varFinset_app, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨i, hc⟩)

end Syntactic

/-! ## Proposition 2.9, completed -/

theorem ElemRepl.matches_of_conv_iff {E₁ E₂ : Rules S α} (h : ∀ s t, Conv E₁ s t ↔ Conv E₂ s t)
    {ρ : ElemRepl S α} {t : Term S α} (hm : ρ.Matches E₁ t) : ρ.Matches E₂ t := by
  obtain ⟨ws, rfl, hconv⟩ := hm
  exact ⟨ws, rfl, fun i => (h _ _).mp (hconv i)⟩

theorem Replaces.of_conv_iff {E₁ E₂ : Rules S α} (h : ∀ s t, Conv E₁ s t ↔ Conv E₂ s t)
    {ρ : ElemRepl S α} {s u : Term S α} (hr : Replaces E₁ ρ s u) : Replaces E₂ ρ s u := by
  induction hr with
  | var x => exact .var x
  | hit hm => exact .hit (ElemRepl.matches_of_conv_iff h hm)
  | miss hnm _ ih =>
    exact .miss (fun hc => hnm (ElemRepl.matches_of_conv_iff (fun a b => (h a b).symm) hc)) ih

/-- Freeness only depends on the theory, not on the presentation. -/
theorem FreeSem.of_conv_iff {E₁ E₂ : Rules S α} (h : ∀ s t, Conv E₁ s t ↔ Conv E₂ s t)
    {g : S.Op} (hf : FreeSem E₁ g) : FreeSem E₂ g := by
  intro ρ hρ s t u v hst hsu htv
  exact (h _ _).mp (hf ρ hρ s t u v ((h _ _).mpr hst)
    (hsu.of_conv_iff fun a b => (h a b).symm) (htv.of_conv_iff fun a b => (h a b).symm))

/-! ## Proposition 2.7 -/

section Main

variable [DecidableEq S.Op] [DecidableEq α] [Infinite α]

omit [DecidableEq S.Op] [DecidableEq α] in
/-- **Proposition 2.7.** The rules of a canonical system contain no symbol that is free in
the theory it generates. -/
theorem not_occurs_of_canonical (hcanon : Canonical R) {h : S.Op} (hfree : FreeSem R h)
    {l r : Term S α} (hp : (l, r) ∈ R) : ¬ Occurs h l ∧ ¬ Occurs h r := by
  classical
  obtain ⟨⟨hterm, hconf⟩, hinter⟩ := hcanon
  obtain ⟨hrnorm, hkept⟩ := hinter (l, r) hp
  have hlr : Conv R l r := Relation.EqvGen.rel _ _ (Step.of_mem hp)
  have hlr' : ReflTransGen (Step R) l r := .single (Step.of_mem hp)
  have hlsub : ∀ v, IsProperSubterm v l → Normal (Step R) v := fun v hv =>
    normal_of_isProperSubterm_lhs hkept hv
  have hrsub : ∀ v, IsProperSubterm v r → Normal (Step R) v := fun v hv =>
    Normal.of_isProperSubterm hrnorm hv
  -- first: `h` does not occur in the left-hand side
  have hnl : ¬ Occurs h l := by
    intro hocc
    obtain ⟨args, hargsfree, hsubl⟩ := exists_innermost hocc
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (l.varFinset ∪ r.varFinset)
    have hxl : x ∉ l.varFinset := fun hc => hx (Finset.mem_union_left _ hc)
    have hxr : x ∉ r.varFinset := fun hc => hx (Finset.mem_union_right _ hc)
    set ρ : ElemRepl S α := ⟨h, args, .var x⟩ with hρ
    have hargsnormal : ∀ i, Normal (Step R) (args i) := by
      intro i
      rcases hsubl with heq | hsubl
      · exact hlsub _ (heq ▸ IsProperSubterm.direct args i)
      · exact hlsub _ ((IsProperSubterm.direct args i).trans hsubl)
    obtain ⟨u, hu⟩ := Replaces.total (E := R) ρ l
    obtain ⟨v, hv⟩ := Replaces.total (E := R) ρ r
    have hconv : Conv R u v := hfree ρ rfl l r u v hlr hu hv
    have hback_l := replaces_subst_back hconf (ρ := ρ) rfl hargsnormal hu hlsub hxl
    have hback_r := replaces_subst_back hconf (ρ := ρ) rfl hargsnormal hv hrsub hxr
    have hvnormal : Normal (Step R) v := by
      refine Normal.of_subst (σ := fun z => if z = x then Term.app h args else Term.var z) ?_
      rw [hback_r]
      exact hrnorm
    obtain ⟨c, huc, hvc⟩ := joinable_of_eqvGen hconf hconv
    have hvc' : v = c := hvnormal.eq_of_reflTransGen hvc
    subst hvc'
    have hocclt : occ h u < occ h l := occ_replaces_lt Occurs.var_inv hu hsubl
    rcases huc.cases_head with heq | ⟨w, hstep, _⟩
    · -- `u = v`, hence `l = r`, and no terminating system has a rule `l → l`
      have hlreq : l = r := by rw [← hback_l, ← hback_r, heq]
      have h0 : Step R l r := Step.of_mem hp
      rw [← hlreq] at h0
      exact not_step_self hterm l h0
    · obtain ⟨l₂, r₂, hmem₂, henc₂⟩ := Step.exists_rule hstep
      by_cases hsame : (l₂, r₂) = (l, r)
      · -- the rule itself: `u` would have at least as many occurrences of `h` as `l`
        have hl₂ : l₂ = l := congrArg Prod.fst hsame
        have := occ_le_of_encompasses (h := h) (hl₂ ▸ henc₂)
        omega
      · -- another rule, which reduces `l` too
        have hencl : Encompasses l l₂ :=
          Encompasses.trans (show Encompasses l u from ⟨l, Or.inl rfl, _, hback_l.symm⟩) henc₂
        obtain ⟨w', hw'⟩ := Step.of_encompasses hencl
          (Step.of_mem (show (l₂, r₂) ∈ R \ {(l, r)} from ⟨hmem₂, hsame⟩))
        exact hkept w' hw'
  refine ⟨hnl, ?_⟩
  -- second: `h` does not occur in the right-hand side either
  intro hocc
  obtain ⟨args, hargsfree, hsubr⟩ := exists_innermost hocc
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (l.varFinset ∪ r.varFinset)
  set ρ : ElemRepl S α := ⟨h, args, .var x⟩ with hρ
  have hargsnormal : ∀ i, Normal (Step R) (args i) := by
    intro i
    rcases hsubr with heq | hsubr
    · exact hrsub _ (heq ▸ IsProperSubterm.direct args i)
    · exact hrsub _ ((IsProperSubterm.direct args i).trans hsubr)
  obtain ⟨v, hv⟩ := Replaces.total (E := R) ρ r
  -- `h` does not occur in `l`, so the replacement leaves `l` untouched
  have hul : Replaces R ρ l l := by
    have hsub := Replaces.subst_of_not_occurs (E := R) (ρ := ρ) (l := l)
      (show ¬ Occurs ρ.head l from hnl) (σ := Term.var) (σ' := Term.var)
      (fun z => Replaces.var z)
    simpa using hsub
  have hconv : Conv R l v := hfree ρ rfl l r l v hlr hul hv
  have hbackr := replaces_subst_back hconf (ρ := ρ) rfl hargsnormal hv hrsub
    (fun hc => hx (Finset.mem_union_right _ hc))
  have hvnormal : Normal (Step R) v := by
    refine Normal.of_subst (σ := fun z => if z = x then Term.app h args else Term.var z) ?_
    rw [hbackr]
    exact hrnorm
  obtain ⟨c, hlc, hvc⟩ := joinable_of_eqvGen hconf hconv
  have hvc' : v = c := hvnormal.eq_of_reflTransGen hvc
  subst hvc'
  -- `v` and `r` are both normal forms of `l`, so they are equal
  have hveq : v = r := normalFormOf_unique hconf ⟨hlc, hvnormal⟩ ⟨hlr', hrnorm⟩
  have hocclt : occ h v < occ h r := occ_replaces_lt Occurs.var_inv hv hsubr
  rw [hveq] at hocclt
  omega

omit [DecidableEq S.Op] [DecidableEq α] in
/-- **Proposition 2.9, in full.** For a subterm-convergent, variant-free `R`, the
interreduction `R'` is subterm-convergent, interreduced, generates the same theory, *and*
contains no symbol free in that theory. -/
theorem prop_2_9 {nf : Term S α → Term S α} (hsc : SubtermConvergent R) (hvf : VariantFree R)
    (hnf : ∀ t, NormalFormOf (Step R) t (nf t)) :
    SubtermConvergent (thesisReduct R nf) ∧ Interreduced (thesisReduct R nf) ∧
      (∀ s t : Term S α, Conv (thesisReduct R nf) s t ↔ Conv R s t) ∧
      ∀ p ∈ thesisReduct R nf, ∀ g : S.Op, FreeSem R g → ¬ Occurs g p.1 ∧ ¬ Occurs g p.2 := by
  classical
  obtain ⟨hsc', hinter, hconvth⟩ := subtermConvergent_thesisReduct hsc hvf hnf
  refine ⟨hsc', hinter, hconvth, ?_⟩
  rintro ⟨l, r⟩ hmem g hfree
  exact not_occurs_of_canonical ⟨hsc'.1, hinter⟩
    (hfree.of_conv_iff fun a b => (hconvth a b).symm) hmem

end Main

end Preliminaires
