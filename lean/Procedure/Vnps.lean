import Procedure.Covering
import Procedure.Standard

/-!
# §4.3.5's second half: the variables a pre-resolution step can still touch

`Procedure/Standard.lean` controls the *terms* a run of pre-resolution rules leaves not
pre-resolved. §4.3.5 also controls the *variables*: `vnps(Σ)` is the set of second-order variables
whose constraint asks for a term that is not pre-resolved, or for a variable of one — a superset of
the variables a pre-resolution rule can still substitute. `lem:vnps` says a pre-resolution step can
only lower it in the stratification pre-order, and `cor:appl_relate` and `cor:appl_context` read
that along a whole run, which is what the completeness proof uses to bound the recipes a phase of
pre-resolution can build.

The pre-order has to be generalised to finite *sets* of recipes, which the thesis does by reading a
set `{M₁,…,Mₙ}` as the term `f(M₁,…,Mₙ)`. Here the sets that occur are always the images of a finite
set of variables under a substitution, so that is the shape the generalisation takes, and a single
recipe `M` is the case `var(M)` under the substitution — no symbol `f` has to be invented.

This is `lem:vnps`.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## The pre-order on finite sets of recipes -/

section PrecOf

variable [DecidableEq (Sigma α)] {Γ : XSystem S α ι}

/-- `maxpar(A)` for a finite set of recipes, read as the images of a finite set of variables. -/
def maxparOf (Γ : XSystem S α ι) (Vs : Finset (Sigma α)) (θ : Subst S α α) : ℕ :=
  Vs.sup fun q => maxpar Γ (θ q.1 q.2)

/-- `var(A)` for such a set. -/
def varsOf (Vs : Finset (Sigma α)) (θ : Subst S α α) : Finset (Sigma α) :=
  Vs.biUnion fun q => (θ q.1 q.2).varFinset

/-- **`def:ordering` for finite sets of recipes**: the thesis' generalisation of `⪯`. -/
def XPrecOf (Γ : XSystem S α ι) (As : Finset (Sigma α)) (θ : Subst S α α)
    (Bs : Finset (Sigma α)) (θ' : Subst S α α) : Prop :=
  maxparOf Γ As θ ≤ maxparOf Γ Bs θ' ∧
    ∀ p ∈ varsOf As θ, p ∈ varsOf Bs θ' ∨ dedLevel Γ p < maxparOf Γ Bs θ'

/-! ### Reading a single recipe as a set -/

theorem maxparOf_varFinset {τ : S.Srt} (M : Term S α τ) (θ : Subst S α α) :
    maxparOf Γ M.varFinset θ = maxpar Γ (M.subst θ) := (maxpar_subst M).symm

theorem varsOf_varFinset {τ : S.Srt} (M : Term S α τ) (θ : Subst S α α) :
    varsOf M.varFinset θ = (M.subst θ).varFinset := (Term.varFinset_subst M θ).symm

@[simp] theorem maxparOf_idSubst (Vs : Finset (Sigma α)) :
    maxparOf Γ Vs Term.idSubst = Vs.sup (parLevel Γ) :=
  Finset.sup_congr rfl fun q _ => by rw [Term.idSubst, maxpar_var]

@[simp] theorem varsOf_idSubst (Vs : Finset (Sigma α)) : varsOf Vs Term.idSubst = Vs := by
  ext p
  rw [varsOf, Finset.mem_biUnion]
  constructor
  · rintro ⟨q, hq, hp⟩
    rw [Term.idSubst, Term.varFinset_var, Finset.mem_singleton] at hp
    obtain rfl : p = q := hp
    exact hq
  · intro hp
    exact ⟨p, hp, by rw [Term.idSubst, Term.varFinset_var]; exact Finset.mem_singleton_self _⟩

/-! ### The pre-order -/

theorem XPrecOf.mono_left {As As' Bs : Finset (Sigma α)} {θ θ' : Subst S α α} (h : As ⊆ As')
    (hp : XPrecOf Γ As' θ Bs θ') : XPrecOf Γ As θ Bs θ' := by
  refine ⟨le_trans (Finset.sup_mono h) hp.1, fun p hpm => ?_⟩
  refine hp.2 p ?_
  rw [varsOf, Finset.mem_biUnion] at hpm ⊢
  obtain ⟨q, hq, hpq⟩ := hpm
  exact ⟨q, h hq, hpq⟩

theorem XPrecOf.refl (As : Finset (Sigma α)) (θ : Subst S α α) : XPrecOf Γ As θ As θ :=
  ⟨le_rfl, fun _ hp => Or.inl hp⟩

theorem XPrecOf.trans {As Bs Cs : Finset (Sigma α)} {θ θ' θ'' : Subst S α α}
    (h₁ : XPrecOf Γ As θ Bs θ') (h₂ : XPrecOf Γ Bs θ' Cs θ'') : XPrecOf Γ As θ Cs θ'' := by
  refine ⟨le_trans h₁.1 h₂.1, fun p hp => ?_⟩
  rcases h₁.2 p hp with hq | hq
  · exact h₂.2 p hq
  · exact Or.inr (lt_of_lt_of_le hq h₂.1)

end PrecOf

/-! ## `vnps(Σ)` -/

section Vnps

variable [DecidableEq (Sigma α)] {Γ : XSystem S α ι}

/-- `X ∈ vnps(Σ)`: the constraint on `X` asks for a value that is not pre-resolved, or for a
variable of one. Read on values, "a variable of one" is a constraint whose value is the constant
family of a variable that one of the non-pre-resolved values mentions. -/
def XVnpsAt (Γ : XSystem S α ι) (p : Sigma α) : Prop :=
  ∃ t : Val S α ι p.1, XItem.ded p.2 t ∈ Γ ∧
    ((⟨p.1, t⟩ : XVal S α ι) ∈ xNps Γ ∨
      ∃ x : α p.1, t = (fun _ => Term.var x) ∧
        ∃ q ∈ xNps Γ, (⟨p.1, x⟩ : Sigma α) ∈ Val.vars q.2)

/-- `vnps(Σ)`, as a finite set: the constraints of a system are finitely many. -/
noncomputable def xVnps (Γ : XSystem S α ι) : Finset (Sigma α) :=
  haveI : DecidablePred (XVnpsAt Γ) := fun _ => Classical.propDecidable _
  (Γ.filterMap XItem.dedVar).toFinset.filter (XVnpsAt Γ)

theorem mem_xVnps {p : Sigma α} : p ∈ xVnps Γ ↔ XVnpsAt Γ p := by
  classical
  rw [xVnps]
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filterMap]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨t, hmem, -⟩ := h
  exact ⟨XItem.ded p.2 t, hmem, rfl⟩

/-! ### What a reordering does not change, continued

The move that takes a block to the end of its arity zone exchanges two `pub`-free stretches, so it
is a permutation that keeps every level (`parLevel_move_block`, `dedLevel_move_block`). The readings
§4.3's invariants are stated in are positional only through the levels, so each of them transports —
these are the transfers the move asks of them. -/

theorem xVnps_perm (h : Γ.Perm Δ) : xVnps Γ = xVnps Δ := by
  ext p
  rw [mem_xVnps, mem_xVnps, XVnpsAt, XVnpsAt, xNps_perm h]
  exact ⟨fun ⟨t, hit, hc⟩ => ⟨t, h.mem_iff.mp hit, hc⟩,
    fun ⟨t, hit, hc⟩ => ⟨t, h.mem_iff.mpr hit, hc⟩⟩

/-- A variable of `vnps` is one the system introduces. -/
theorem mem_xDed_of_mem_xVnps {p : Sigma α} (h : p ∈ xVnps Γ) : p ∈ xDed Γ := by
  obtain ⟨t, hmem, -⟩ := mem_xVnps.mp h
  exact List.mem_map.mpr ⟨XItem.ded p.2 t, hmem, rfl⟩

/-- **The cut the restricted frame is taken at, read off `X ⪯ M₀`.** Both readings of the pre-order
put a constraint's arity under `max (maxpar M₀) (maxar M₀)`, which is the thesis' `k'` in
`cor:appl_context`; so `cor:appl_context` and `cor:appl_narrowing`'s second conclusion is exactly
the `arity` field the pre-resolution phase carries. `Narrowing`'s cut is the *strict* refinement of
this, which total stratification buys. -/
theorem dedLevel_le_of_xPrec {τ₀ : S.Srt} {M₀ : Term S α τ₀}
    (hprec : ∀ Y ∈ xVnps Γ, Y ∈ M₀.varFinset ∨ dedLevel Γ Y < maxpar Γ M₀) :
    ∀ Y ∈ xVnps Γ, dedLevel Γ Y ≤ max (maxpar Γ M₀) (maxar Γ M₀) := by
  intro Y hY
  rcases hprec Y hY with hin | hlt
  · exact le_trans (dedLevel_le_maxar hin) (le_max_right _ _)
  · omega

/-- **The shape every case of `lem:vnps` takes**: `vnps` is a set of constraint variables, which
publish no parameter, so the `maxpar` half of `⪯` is free and only the second half is at stake. -/
theorem xPrecOf_xVnps [Kinds S] (hwf : XSysWF Γ) {Bs : Finset (Sigma α)} {θ : Subst S α α}
    (h : ∀ p ∈ xVnps Γ, (∃ q ∈ Bs, p ∈ (θ q.1 q.2).varFinset) ∨
      dedLevel Γ p < maxparOf Γ Bs θ) :
    XPrecOf Γ (xVnps Γ) Term.idSubst Bs θ := by
  refine ⟨?_, fun p hp => ?_⟩
  · rw [maxparOf_idSubst]
    refine Finset.sup_le fun q hq => ?_
    have h1 : q ∉ xPars Γ := fun hc => hwf.not_mem_xDed hc (mem_xDed_of_mem_xVnps hq)
    have h2 : parLevel Γ q = 0 := by
      by_contra hc
      exact h1 ((parLevel_pos_iff Γ q).mp (by omega))
    omega
  · rw [varsOf_idSubst] at hp
    rcases h p hp with ⟨q, hq, hpq⟩ | hlt
    · exact Or.inl (Finset.mem_biUnion.mpr ⟨q, hq, hpq⟩)
    · exact Or.inr hlt

end Vnps

/-! ## `lem:vnps` for `Coalesce` and `Imitate`

Both rules keep the old constraints and add or remove nothing that was not already asked for: after
`Coalesce` the variables are old ones, after `Imitate` they are old ones or the fresh variables the
step chose — and those are the variables of the recipe it records for the one it resolved, whose
value was not pre-resolved. -/

section CoalesceImitate

/-- After `Imitate`, a value that is not pre-resolved either was, or is one of the arguments the
fresh constraints ask for. -/
theorem xNps_imitate_cases {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)} {p : XVal S α ι}
    (hp : p ∈ xNps (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
      XItem.solSo X (.app f hf fun i => .var (Xs i)) :: Γ₂)) :
    p ∈ xNps (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂) ∨
      ∃ k, p = (⟨S.argSort f k, ts k⟩ : XVal S α ι) := by
  have hnew : ∀ (υ : S.Srt) (Y : α υ) (u : Val S α ι υ),
      XItem.ded Y u ∈ Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂ →
      XItem.ded Y u ∈ Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun k => ts k j) :: Γ₂ ∨
        ∃ k, (⟨υ, u⟩ : XVal S α ι) = ⟨S.argSort f k, ts k⟩ := by
    intro υ Y u hu
    rcases List.mem_append.mp hu with h | h
    · rcases List.mem_append.mp h with h1 | h1
      · exact Or.inl (List.mem_append.mpr (Or.inl h1))
      · obtain ⟨k, hk⟩ := List.mem_ofFn.mp h1
        have hk' : XItem.ded (Xs k) (ts k) = XItem.ded Y u := hk
        simp only [XItem.ded.injEq] at hk'
        obtain ⟨rfl, -, h3⟩ := hk'
        exact Or.inr ⟨k, by rw [← eq_of_heq h3]⟩
    · rcases List.mem_cons.mp h with heq | h1
      · exact absurd heq (by simp)
      · exact Or.inl (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h1)))
  rcases hp with ⟨Y, hu, hvar⟩ | ⟨Y, Z, hY, hZ, hne⟩
  · rcases hnew _ _ _ hu with h | ⟨k, hk⟩
    · exact Or.inl (Or.inl ⟨Y, h, hvar⟩)
    · exact Or.inr ⟨k, hk⟩
  · rcases hnew _ _ _ hY with h | ⟨k, hk⟩
    · rcases hnew _ _ _ hZ with h1 | ⟨k, hk⟩
      · exact Or.inl (Or.inr ⟨Y, Z, h, h1, hne⟩)
      · exact Or.inr ⟨k, hk⟩
    · exact Or.inr ⟨k, hk⟩

theorem mem_ded_of_mem_xSubstSo {ρ : Subst S α α} {Γ : XSystem S α ι} {τ : S.Srt} {X : α τ}
    {t : Val S α ι τ} (h : XItem.ded X t ∈ xSubstSo ρ Γ) : XItem.ded X t ∈ Γ := by
  obtain ⟨it, hit, heq⟩ := List.mem_map.mp h
  cases it with
  | ded X' t' =>
    have heq' : XItem.ded X' t' = XItem.ded X t := heq
    simp only [XItem.ded.injEq] at heq'
    obtain ⟨rfl, h2, h3⟩ := heq'
    rw [← eq_of_heq h2, ← eq_of_heq h3]
    exact hit
  | _ => exact absurd heq (by simp [XItem.substSo])

variable [DecidableEq (Sigma α)]

/-- Only the constraints matter to `vnps` as well. -/
theorem xVnpsAt_mono_ded {Γ Δ : XSystem S α ι}
    (h : ∀ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Δ → XItem.ded X t ∈ Γ)
    {p : Sigma α} (hp : XVnpsAt Δ p) : XVnpsAt Γ p := by
  obtain ⟨t, hmem, hcase⟩ := hp
  refine ⟨t, h _ _ _ hmem, ?_⟩
  rcases hcase with hnp | ⟨x, rfl, q, hq, hxq⟩
  · exact Or.inl (xNps_mono_ded h hnp)
  · exact Or.inr ⟨x, rfl, q, xNps_mono_ded h hq, hxq⟩

theorem xVnps_mono_ded {Γ Δ : XSystem S α ι}
    (h : ∀ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Δ → XItem.ded X t ∈ Γ) :
    xVnps Δ ⊆ xVnps Γ :=
  fun _ hp => mem_xVnps.mpr (xVnpsAt_mono_ded h (mem_xVnps.mp hp))

section OldConstraint

variable [Nonempty ι]

/-- The `vnps` condition of an old constraint after `Imitate` held in the old system: what the new
system leaves not pre-resolved either was not pre-resolved, or is one of the arguments the fresh
constraints ask for — and the variables of those are variables of the value the resolved constraint
asked for, which was not pre-resolved. -/
theorem xVnpsAt_of_imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)} {p : Sigma α} {u : Val S α ι p.1}
    (hmem : XItem.ded p.2 u ∈ Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
    (hcase : (⟨p.1, u⟩ : XVal S α ι) ∈ xNps (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂) ∨
        ∃ x : α p.1, u = (fun _ => Term.var x) ∧
          ∃ q ∈ xNps (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
            XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂),
            (⟨p.1, x⟩ : Sigma α) ∈ Val.vars q.2) :
    XVnpsAt (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) p := by
  classical
  have hold : (⟨τ, fun j => Term.app f hf fun k => ts k j⟩ : XVal S α ι)
      ∈ xNps (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun k => ts k j) :: Γ₂) :=
    Or.inl ⟨X, List.mem_append.mpr (Or.inr (List.mem_cons_self ..)),
      fun x hx => absurd (congrFun hx (Classical.arbitrary ι)) (by simp)⟩
  have hargs : ∀ (k : Fin (S.arity f)) (r : Sigma α), r ∈ Val.vars (ts k) →
      r ∈ Val.vars (fun j => Term.app f hf fun i => ts i j : Val S α ι τ) := by
    intro k r hr
    rw [Val.vars_app]
    exact Set.mem_iUnion.mpr ⟨k, hr⟩
  refine ⟨u, hmem, ?_⟩
  rcases hcase with hnp | ⟨x, rfl, q, hq, hxq⟩
  · rcases xNps_imitate_cases hnp with h | ⟨k, hk⟩
    · exact Or.inl h
    · by_cases hv : ∃ x : α p.1, u = fun _ => Term.var x
      · obtain ⟨x, rfl⟩ := hv
        refine Or.inr ⟨x, rfl, ⟨τ, _⟩, hold, ?_⟩
        have hxu : (⟨p.1, x⟩ : Sigma α)
            ∈ Val.vars (Sigma.snd (⟨p.1, (fun _ => Term.var x : Val S α ι p.1)⟩ : XVal S α ι)) :=
          Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, by
            rw [Term.varFinset_var]
            exact Finset.mem_coe.mpr (Finset.mem_singleton_self _)⟩
        rw [hk] at hxu
        exact hargs k _ hxu
      · exact Or.inl (Or.inl ⟨p.2, hmem, fun x hx => hv ⟨x, hx⟩⟩)
  · rcases xNps_imitate_cases hq with h | ⟨k, hk⟩
    · exact Or.inr ⟨x, rfl, q, h, hxq⟩
    · refine Or.inr ⟨x, rfl, ⟨τ, _⟩, hold, ?_⟩
      rw [hk] at hxq
      exact hargs k _ hxq

end OldConstraint

variable [Kinds S]

/-- **`lem:vnps` for `Coalesce`.** Its constraints are among the old ones, and the variable it
resolves is not one of them, so the substitution leaves every variable of the new `vnps` alone. -/
theorem xPrecOf_xVnps_coalesce {A Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ}
    {t : Val S α ι τ} (hwf : XSysWF (A ++ XItem.ded X₂ t :: Γ₃))
    (hwf' : XSysWF (xSubstSo (oneSubst X₂ (Term.var X₁))
      (A ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) :
    XPrecOf (xSubstSo (oneSubst X₂ (Term.var X₁)) (A ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))
      (xVnps (xSubstSo (oneSubst X₂ (Term.var X₁)) (A ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)))
      Term.idSubst (xVnps (A ++ XItem.ded X₂ t :: Γ₃)) (oneSubst X₂ (Term.var X₁)) := by
  classical
  obtain ⟨hX₂A, hX₂Γ₃⟩ := not_mem_xDed_of_dedVar (it := XItem.ded X₂ t) hwf rfl
  -- the constraints of the new system are old ones
  have hded : ∀ (υ : S.Srt) (Y : α υ) (u : Val S α ι υ),
      XItem.ded Y u ∈ xSubstSo (oneSubst X₂ (Term.var X₁))
        (A ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃) →
      XItem.ded Y u ∈ A ++ XItem.ded X₂ t :: Γ₃ := by
    intro υ Y u hu
    have hu' := mem_ded_of_mem_xSubstSo hu
    rcases List.mem_append.mp hu' with hj | hj
    · exact List.mem_append_left _ hj
    · rcases List.mem_cons.mp hj with heq | hj
      · exact absurd heq (by simp)
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hj)
  -- and the variable the step resolves is not one of them
  have hne : ∀ p ∈ xVnps (xSubstSo (oneSubst X₂ (Term.var X₁))
      (A ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)), p ≠ (⟨τ, X₂⟩ : Sigma α) := by
    intro p hp hc
    obtain ⟨u, hu, -⟩ := mem_xVnps.mp hp
    have hu' := mem_ded_of_mem_xSubstSo hu
    rcases List.mem_append.mp hu' with hj | hj
    · exact hX₂A (List.mem_map.mpr ⟨XItem.ded p.2 u, hj, by rw [← hc]; rfl⟩)
    · rcases List.mem_cons.mp hj with heq | hj
      · exact absurd heq (by simp)
      · exact hX₂Γ₃ (List.mem_map.mpr ⟨XItem.ded p.2 u, hj, by rw [← hc]; rfl⟩)
  refine xPrecOf_xVnps hwf' fun p hp => Or.inl ⟨p, xVnps_mono_ded hded hp, ?_⟩
  rw [oneSubst_of_ne X₂ (Term.var X₁) p.2 (hne p hp), Term.varFinset_var]
  exact Finset.mem_singleton_self _

variable [Nonempty ι]

/-- **`lem:vnps` for `Imitate`.** A variable of the new `vnps` is an old one, or one of the fresh
variables — and those are the variables of the recipe the step records for the constraint it
resolved, whose value was not pre-resolved. -/
theorem xPrecOf_xVnps_imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hwf : XSysWF (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hwf' : XSysWF (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
      (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂))) :
    XPrecOf (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂))
      (xVnps (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)))
      Term.idSubst (xVnps (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
      (oneSubst X (Term.app f hf fun i => Term.var (Xs i))) := by
  classical
  obtain ⟨hXΓ₁, hXΓ₂⟩ := not_mem_xDed_of_dedVar
    (it := XItem.ded X (fun j => Term.app f hf fun i => ts i j)) hwf rfl
  have hold : (⟨τ, fun j => Term.app f hf fun k => ts k j⟩ : XVal S α ι)
      ∈ xNps (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun k => ts k j) :: Γ₂) :=
    Or.inl ⟨X, List.mem_append.mpr (Or.inr (List.mem_cons_self ..)),
      fun x hx => absurd (congrFun hx (Classical.arbitrary ι)) (by simp)⟩
  have hXvnps : (⟨τ, X⟩ : Sigma α)
      ∈ xVnps (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun k => ts k j) :: Γ₂) :=
    mem_xVnps.mpr ⟨_, List.mem_append.mpr (Or.inr (List.mem_cons_self ..)), Or.inl hold⟩
  refine xPrecOf_xVnps hwf' fun p hp => Or.inl ?_
  obtain ⟨u, hu, hcase⟩ := mem_xVnps.mp hp
  have hu' := mem_ded_of_mem_xSubstSo hu
  rw [xNps_xSubstSo] at hcase
  rcases List.mem_append.mp hu' with hj | hj
  · rcases List.mem_append.mp hj with hj | hj
    · -- an old constraint of the prefix
      have hmem : XItem.ded p.2 u ∈ Γ₁ ++
          XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂ :=
        List.mem_append.mpr (Or.inl hj)
      have hne : p ≠ (⟨τ, X⟩ : Sigma α) := by
        intro hc
        exact hXΓ₁ (List.mem_map.mpr ⟨XItem.ded p.2 u, hj, by rw [← hc]; rfl⟩)
      refine ⟨p, mem_xVnps.mpr (xVnpsAt_of_imitate hmem hcase), ?_⟩
      rw [oneSubst_of_ne X _ p.2 hne, Term.varFinset_var]
      exact Finset.mem_singleton_self _
    · -- a fresh constraint: the recipe the step records mentions its variable
      obtain ⟨k, hk⟩ := List.mem_ofFn.mp hj
      have hk' : XItem.ded (Xs k) (ts k) = XItem.ded p.2 u := hk
      simp only [XItem.ded.injEq] at hk'
      obtain ⟨hs, h2, -⟩ := hk'
      refine ⟨⟨τ, X⟩, hXvnps, ?_⟩
      rw [oneSubst_self, Term.varFinset_app, Finset.mem_biUnion]
      refine ⟨k, Finset.mem_univ k, ?_⟩
      rw [Term.varFinset_var, Finset.mem_singleton]
      exact Sigma.ext_iff.mpr ⟨hs.symm, h2.symm⟩
  · rcases List.mem_cons.mp hj with heq | hj
    · exact absurd heq (by simp)
    · have hmem : XItem.ded p.2 u ∈ Γ₁ ++
          XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂ :=
        List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hj))
      have hne : p ≠ (⟨τ, X⟩ : Sigma α) := by
        intro hc
        exact hXΓ₂ (List.mem_map.mpr ⟨XItem.ded p.2 u, hj, by rw [← hc]; rfl⟩)
      refine ⟨p, mem_xVnps.mpr (xVnpsAt_of_imitate hmem hcase), ?_⟩
      rw [oneSubst_of_ne X _ p.2 hne, Term.varFinset_var]
      exact Finset.mem_singleton_self _

end CoalesceImitate

/-! ## How `vnps` behaves under a substitution of the values

The thesis' `lem:subst_vnps`: a variable of the new `vnps` either was one, or its constraint asks
for a variable the substitution moves, or for a variable one of the images mentions. `lem:subst_nps`
is what does the work, applied twice — once to the constraint's own value, once to the value whose
variable it is. -/

section SubstFo

variable {μ : Subst S α α} {xs : List (Sigma α)}

/-- A value whose instance is a variable is, at each index, a variable the substitution sends
there. -/
theorem exists_var_of_isubst_var {τ : S.Srt} {u : Val S α ι τ} {y : α τ}
    (h : Val.isubst (diag μ) u = (fun _ => Term.var y : Val S α ι τ)) (i : ι) :
    ∃ z : α τ, u i = Term.var z ∧ μ τ z = Term.var y := by
  cases hw : u i with
  | var z =>
    refine ⟨z, rfl, ?_⟩
    have h1 := congrFun h i
    rw [isubst_diag_apply, hw, Term.subst_var] at h1
    exact h1
  | app g hg ws =>
    have h1 := congrFun h i
    rw [isubst_diag_apply, hw, Term.subst_app] at h1
    exact absurd h1 (by simp)

variable [DecidableEq (Sigma α)]

variable [Nonempty ι]

/-- **`lem:subst_vnps`.** -/
theorem xVnpsAt_substFo {Γ : XSystem S α ι}
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2) {p : Sigma α}
    (hp : XVnpsAt (xSubstFo μ Γ) p) :
    XVnpsAt Γ p ∨ ∃ y : α p.1, XItem.ded p.2 (fun _ => Term.var y) ∈ Γ ∧
      ((⟨p.1, y⟩ : Sigma α) ∈ xs ∨
        ∃ q ∈ xs, (⟨p.1, y⟩ : Sigma α) ∈ (μ q.1 q.2).varFinset) := by
  classical
  obtain ⟨pτ, px⟩ := p
  obtain ⟨v, hv, hcase⟩ := hp
  obtain ⟨s, hs, rfl⟩ := mem_xSubstFo_ded hv
  by_cases hvar : ∃ y : α pτ, s = fun _ => Term.var y
  · obtain ⟨y, rfl⟩ := hvar
    by_cases hy : (⟨pτ, y⟩ : Sigma α) ∈ xs
    · exact Or.inr ⟨y, hs, Or.inl hy⟩
    · have hfix : μ pτ y = Term.var y := hsupp ⟨pτ, y⟩ hy
      have hsi : Val.isubst (diag μ) (fun _ => Term.var y : Val S α ι pτ)
          = (fun _ => Term.var y : Val S α ι pτ) := by
        funext i
        rw [isubst_diag_apply, Term.subst_var, hfix]
      rcases hcase with hnp | ⟨z, hz, q', hq', hzq'⟩
      · -- the value is the variable itself, not pre-resolved in the new system
        rw [hsi] at hnp
        rcases xNps_xSubstFo hsupp hnp with ⟨⟨uτ, uv⟩, hu, heq⟩ | ⟨⟨qτ, qv⟩, hq, heq⟩
        · obtain ⟨rfl, h2⟩ := Sigma.ext_iff.mp heq
          obtain ⟨z, hz, hzy⟩ := exists_var_of_isubst_var (μ := μ) (eq_of_heq h2).symm
            (Classical.arbitrary ι)
          by_cases hzxs : (⟨pτ, z⟩ : Sigma α) ∈ xs
          · refine Or.inr ⟨y, hs, Or.inr ⟨⟨pτ, z⟩, hzxs, ?_⟩⟩
            rw [hzy, Term.varFinset_var]
            exact Finset.mem_singleton_self _
          · have h7 : z = y := by
              have h8 : μ pτ z = Term.var z := hsupp ⟨pτ, z⟩ hzxs
              rw [h8, Term.var.injEq] at hzy
              exact hzy
            refine Or.inl ⟨fun _ => Term.var y, hs, Or.inr ⟨y, rfl, ⟨pτ, uv⟩, hu, ?_⟩⟩
            refine Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, ?_⟩
            have hz' : uv (Classical.arbitrary ι) = Term.var z := hz
            change (⟨pτ, y⟩ : Sigma α) ∈ (uv (Classical.arbitrary ι)).varFinset
            rw [hz', Term.varFinset_var, Finset.mem_singleton, h7]
        · obtain ⟨rfl, h2⟩ := Sigma.ext_iff.mp heq
          refine Or.inr ⟨y, hs, Or.inr ⟨⟨pτ, qv⟩, hq, ?_⟩⟩
          have h3 : (fun _ => Term.var y : Val S α ι pτ) = fun _ => μ pτ qv := eq_of_heq h2
          have h4 := congrFun h3 (Classical.arbitrary ι)
          change (⟨pτ, y⟩ : Sigma α) ∈ (μ pτ qv).varFinset
          rw [← h4, Term.varFinset_var, Finset.mem_singleton]
      · -- the value is a variable of something the new system leaves not pre-resolved
        rw [hsi] at hz
        have hzy : z = y := by
          have h1 := congrFun hz (Classical.arbitrary ι)
          rw [Term.var.injEq] at h1
          exact h1.symm
        subst hzy
        rcases xNps_xSubstFo hsupp hq' with ⟨⟨uτ, uv⟩, hu, rfl⟩ | ⟨⟨qτ, qv⟩, hq, rfl⟩
        · rw [Val.vars_isubst_diag] at hzq'
          obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.mp hzq'
          by_cases hwxs : w ∈ xs
          · exact Or.inr ⟨z, hs, Or.inr ⟨w, hwxs, hzw⟩⟩
          · have hfixw : μ w.1 w.2 = Term.var w.2 := hsupp w hwxs
            rw [hfixw, Term.varFinset_var, Finset.mem_coe, Finset.mem_singleton] at hzw
            refine Or.inl ⟨fun _ => Term.var z, hs, Or.inr ⟨z, rfl, ⟨uτ, uv⟩, hu, ?_⟩⟩
            have hzw' : (⟨pτ, z⟩ : Sigma α) = w := hzw
            change (⟨pτ, z⟩ : Sigma α) ∈ Val.vars uv
            rw [hzw']
            exact hw
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hzq'
          exact Or.inr ⟨z, hs, Or.inr ⟨⟨qτ, qv⟩, hq, Finset.mem_coe.mp hi⟩⟩
  · -- the constraint asks for something that is not a variable
    exact Or.inl ⟨s, hs, Or.inl (Or.inl ⟨px, hs, fun y hy => hvar ⟨y, hy⟩⟩)⟩

end SubstFo

/-- A covering item is a constraint, and its value is what it covers. -/
theorem exists_val_of_dedVar {it : XItem S α ι} {p : Sigma α}
    (h : XItem.dedVar it = some p) : ∃ s : Val S α ι p.1, it = XItem.ded p.2 s := by
  cases it with
  | ded Z s =>
    have h1 : (some ⟨_, Z⟩ : Option (Sigma α)) = some p := h
    obtain rfl : (⟨_, Z⟩ : Sigma α) = p := Option.some.inj h1
    exact ⟨s, rfl⟩
  | _ => exact absurd h (by simp [XItem.dedVar])

/-! ## `lem:vnps` for `Project`

The case with content. The constraint the step resolves goes, and its variable `X` is the one the
step substitutes — by the recipe `M` of the environment rule it uses. A variable of the new `vnps`
is an old constraint's; `lem:subst_vnps` says that either it was already in `vnps`, or its
constraint asks for a variable the unifier touches. Such a variable is one of the two terms unified:
of the resolved value, and then the old `vnps` already had the constraint; or of the rule's
value, and then `prop:inv_strat` on that rule gives a constraint below `M`, which is `X`'s image. -/

section Project

variable {μ : Subst S α α} {xs : List (Sigma α)}

/-- The constraints of the system `Project` builds are those of the old one with the values
substituted: the record it leaves is not a constraint, nor are the records of `σ`. -/
theorem mem_ded_project_iff {Γr : XSystem S α ι} {ρ : Subst S α α} {υ : S.Srt} {Y : α υ}
    {u : Val S α ι υ} :
    XItem.ded Y u ∈ xSubstFo μ (xSubstSo ρ Γr) ++ xRecordsFo xs μ ↔
      XItem.ded Y u ∈ xSubstFo μ Γr := by
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨s, hs, rfl⟩ := mem_xSubstFo_ded h
      exact List.mem_map.mpr ⟨XItem.ded Y s, mem_ded_of_mem_xSubstSo hs, rfl⟩
    · obtain ⟨q, -, heq⟩ := List.mem_map.mp h
      exact absurd heq (by simp)
  · intro h
    obtain ⟨s, hs, rfl⟩ := mem_xSubstFo_ded h
    exact List.mem_append_left _ (List.mem_map.mpr ⟨XItem.ded Y s,
      List.mem_map.mpr ⟨XItem.ded Y s, hs, rfl⟩, rfl⟩)

variable [Kinds S] [DecidableEq (Sigma α)] [Nonempty ι]

/-- **`lem:vnps` for `Project`.** -/
theorem xPrecOf_xVnps_project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    {M : Term S α τ} {t : Val S α ι τ}
    (hwf : XSysWF (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hwf' : XSysWF (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
      ++ xRecordsFo xs μ))
    (hstrat : XStrat (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hrule : XRule (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) M t)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ Val.vars t ∪
      Val.vars (fun j => Term.app f hf fun i => ts i j : Val S α ι τ))
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ Val.vars t ∪
      Val.vars (fun j => Term.app f hf fun i => ts i j : Val S α ι τ)) :
    XPrecOf (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
        ++ xRecordsFo xs μ)
      (xVnps (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
        ++ xRecordsFo xs μ))
      Term.idSubst
      (xVnps (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
      (oneSubst X M) := by
  classical
  -- the resolved constraint asks for an application, so its variable is in the old `vnps`
  have hold : (⟨τ, fun j => Term.app f hf fun k => ts k j⟩ : XVal S α ι)
      ∈ xNps (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun k => ts k j) :: Γ₂) :=
    Or.inl ⟨X, List.mem_append.mpr (Or.inr (List.mem_cons_self ..)),
      fun x hx => absurd (congrFun hx (Classical.arbitrary ι)) (by simp)⟩
  have hXvnps : (⟨τ, X⟩ : Sigma α)
      ∈ xVnps (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun k => ts k j) :: Γ₂) :=
    mem_xVnps.mpr ⟨_, List.mem_append.mpr (Or.inr (List.mem_cons_self ..)), Or.inl hold⟩
  -- so the right-hand side needs at least the parameters of `M`
  have hMle : maxpar (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) M
      ≤ maxparOf (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
          ++ xRecordsFo xs μ)
        (xVnps (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
        (oneSubst X M) := by
    have h1 := Finset.le_sup (f := fun q : Sigma α =>
      maxpar (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
        ++ xRecordsFo xs μ) (oneSubst X M q.1 q.2)) hXvnps
    rw [oneSubst_self, maxpar_project (t₀ := fun j => Term.app f hf fun i => ts i j)
      (xs := xs) M] at h1
    exact h1
  -- the constraints of the two systems, and the variable the step resolves
  obtain ⟨hXΓ₁, hXΓ₂⟩ := not_mem_xDed_of_dedVar
    (it := XItem.ded X (fun j => Term.app f hf fun i => ts i j)) hwf rfl
  have hdedr : ∀ (υ : S.Srt) (Y : α υ) (u : Val S α ι υ),
      XItem.ded Y u ∈ Γ₁ ++ XItem.solSo X M :: Γ₂ →
      XItem.ded Y u ∈ Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂ := by
    intro υ Y u hu
    rcases List.mem_append.mp hu with hj | hj
    · exact List.mem_append_left _ hj
    · rcases List.mem_cons.mp hj with heq | hj
      · exact absurd heq (by simp)
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hj)
  refine xPrecOf_xVnps hwf' fun Y hY => ?_
  -- a constraint of the new system is an old one with its values substituted
  obtain ⟨v, hv, hcase⟩ := mem_xVnps.mp hY
  have hv' : XItem.ded Y.2 v ∈ xSubstFo μ (Γ₁ ++ XItem.solSo X M :: Γ₂) :=
    mem_ded_project_iff.mp hv
  have hYne : Y ≠ (⟨τ, X⟩ : Sigma α) := by
    intro hc
    obtain ⟨s, hs, -⟩ := mem_xSubstFo_ded hv'
    rcases List.mem_append.mp hs with hj | hj
    · exact hXΓ₁ (List.mem_map.mpr ⟨XItem.ded Y.2 s, hj, by rw [← hc]; rfl⟩)
    · rcases List.mem_cons.mp hj with heq | hj
      · exact absurd heq (by simp)
      · exact hXΓ₂ (List.mem_map.mpr ⟨XItem.ded Y.2 s, hj, by rw [← hc]; rfl⟩)
  have hfix : oneSubst X M Y.1 Y.2 = Term.var Y.2 := oneSubst_of_ne X M Y.2 hYne
  -- `vnps` of the new system, read before the unifier
  have hvnps : XVnpsAt (xSubstFo μ (Γ₁ ++ XItem.solSo X M :: Γ₂)) Y := by
    refine ⟨v, hv', ?_⟩
    have hnpseq : xNps (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
        ++ xRecordsFo xs μ) ⊆ xNps (xSubstFo μ (Γ₁ ++ XItem.solSo X M :: Γ₂)) :=
      xNps_mono_ded fun υ Z u hu => mem_ded_project_iff.mp hu
    rcases hcase with hnp | ⟨x, hx, q, hq, hxq⟩
    · exact Or.inl (hnpseq hnp)
    · exact Or.inr ⟨x, hx, q, hnpseq hq, hxq⟩
  rcases xVnpsAt_substFo hsupp hvnps with hY' | ⟨y, hy, hycase⟩
  · -- the variable was already in the old `vnps`
    refine Or.inl ⟨Y, mem_xVnps.mpr (xVnpsAt_mono_ded hdedr hY'), ?_⟩
    rw [hfix, Term.varFinset_var]
    exact Finset.mem_singleton_self _
  · -- or its constraint asks for a variable the unifier touches, which is one of the two terms
    have hyvars : (⟨Y.1, y⟩ : Sigma α) ∈ Val.vars t ∪
        Val.vars (fun j => Term.app f hf fun i => ts i j : Val S α ι τ) := by
      rcases hycase with hmem | ⟨q, hq, hmem⟩
      · exact hxs _ hmem
      · exact hμvars q hq _ hmem
    have hyded : XItem.ded Y.2 (fun _ => Term.var y)
        ∈ Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂ := hdedr _ _ _ hy
    rcases hyvars with hyt | hyf
    · -- a variable of the rule's value: `prop:inv_strat` gives a constraint below `M`
      obtain ⟨Z, hZcov, hZdisj⟩ := (xRuleOk_of_xRule hstrat hrule).2 _ hyt
      obtain ⟨jt, hjt, hjd, hjcov⟩ := hZcov
      obtain ⟨s, rfl⟩ := exists_val_of_dedVar hjd
      have hjcov' : (⟨Y.1, y⟩ : Sigma α) ∈ Val.vars s := hjcov
      by_cases hsvar : ∃ x : α Z.1, s = fun _ => Term.var x
      · obtain ⟨x, rfl⟩ := hsvar
        have hxy : (⟨Z.1, x⟩ : Sigma α) = ⟨Y.1, y⟩ := by
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hjcov'
          rw [Term.varFinset_var, Finset.mem_coe, Finset.mem_singleton] at hi
          exact hi.symm
        by_cases hZY : Z = Y
        · -- the same constraint: the invariant's own disjunction finishes it
          subst hZY
          rcases hZdisj with hin | hlt
          · refine Or.inl ⟨⟨τ, X⟩, hXvnps, ?_⟩
            rw [oneSubst_self]
            exact hin
          · refine Or.inr ?_
            rw [dedLevel_project (t₀ := fun j => Term.app f hf fun i => ts i j) (xs := xs) hYne]
            omega
        · -- two distinct constraints asking for the same variable: it is not pre-resolved
          obtain ⟨Zτ, Zv⟩ := Z
          obtain ⟨Yτ, Yv⟩ := Y
          obtain ⟨rfl, hxy2⟩ := Sigma.ext_iff.mp hxy
          have hxy3 : x = y := eq_of_heq hxy2
          subst hxy3
          have hne : Yv ≠ Zv := fun hc => hZY (by rw [hc])
          refine Or.inl ⟨⟨Zτ, Yv⟩, mem_xVnps.mpr ⟨fun _ => Term.var x, hyded,
            Or.inl (Or.inr ⟨Yv, Zv, hyded, hjt, hne⟩)⟩, ?_⟩
          rw [hfix, Term.varFinset_var]
          exact Finset.mem_singleton_self _
      · -- the covering constraint asks for something that is not a variable
        refine Or.inl ⟨Y, mem_xVnps.mpr ⟨fun _ => Term.var y, hyded, Or.inr
          ⟨y, rfl, ⟨Z.1, s⟩, Or.inl ⟨Z.2, hjt, fun x hx => hsvar ⟨x, hx⟩⟩, hjcov'⟩⟩, ?_⟩
        rw [hfix, Term.varFinset_var]
        exact Finset.mem_singleton_self _
    · -- a variable of the resolved value: the old `vnps` already had this constraint
      refine Or.inl ⟨Y, mem_xVnps.mpr ⟨fun _ => Term.var y, hyded, Or.inr
        ⟨y, rfl, ⟨τ, fun j => Term.app f hf fun i => ts i j⟩, hold, hyf⟩⟩, ?_⟩
      rw [hfix, Term.varFinset_var]
      exact Finset.mem_singleton_self _

end Project

/-! ## `lem:vnps`

The three cases together. The substitution a pre-resolution step records leaves the parameters alone
and gives each variable the system constrains a recipe legal at that variable's own arity — the
conditions `lem:ordering`(3) asks for, which is what lets the corollaries compose the steps of a
run. -/

section Rules

variable {ρ μ : Subst S α α} {Γ Γ' : XSystem S α ι}

/-- The environment rules of a substituted system come from the system's own. -/
theorem mem_know_of_mem_xSubstSo {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}
    (h : XItem.know M t ∈ xSubstSo ρ Γ) :
    ∃ M₀ : Term S α τ, XItem.know M₀ t ∈ Γ ∧ M = M₀.subst ρ := by
  obtain ⟨it, hit, heq⟩ := List.mem_map.mp h
  cases it with
  | know M' t' =>
    have heq' : XItem.know (M'.subst ρ) t' = XItem.know M t := heq
    simp only [XItem.know.injEq] at heq'
    obtain ⟨rfl, h2, h3⟩ := heq'
    exact ⟨M', by rw [← eq_of_heq h3]; exact hit, (eq_of_heq h2).symm⟩
  | _ => exact absurd heq (by simp [XItem.substSo])

theorem mem_know_of_mem_xSubstFo {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}
    (h : XItem.know M t ∈ xSubstFo μ Γ) :
    ∃ t₀ : Val S α ι τ, XItem.know M t₀ ∈ Γ ∧ t = Val.isubst (diag μ) t₀ := by
  obtain ⟨it, hit, heq⟩ := List.mem_map.mp h
  cases it with
  | know M' t' =>
    have heq' : XItem.know M' (Val.isubst (diag μ) t') = XItem.know M t := heq
    simp only [XItem.know.injEq] at heq'
    obtain ⟨rfl, h2, h3⟩ := heq'
    refine ⟨t', ?_, (eq_of_heq h3).symm⟩
    rw [← eq_of_heq h2]
    exact hit
  | _ => exact absurd heq (by simp [XItem.substFo])

/-- The equations of a substituted system come from the system's own, the binders untouched. -/
theorem mem_eqn_of_mem_xSubstSo {Zs : List (Sigma α)} {τ : S.Srt} {M N : Term S α τ}
    (h : XItem.eqn Zs M N ∈ xSubstSo ρ Γ) :
    ∃ M₀ N₀ : Term S α τ, XItem.eqn Zs M₀ N₀ ∈ Γ ∧ M = M₀.subst ρ ∧ N = N₀.subst ρ := by
  obtain ⟨it, hit, heq⟩ := List.mem_map.mp h
  cases it with
  | eqn Zs' M' N' =>
    have heq' : XItem.eqn Zs' (M'.subst ρ) (N'.subst ρ) = XItem.eqn Zs M N := heq
    simp only [XItem.eqn.injEq] at heq'
    obtain ⟨rfl, rfl, h2, h3⟩ := heq'
    exact ⟨M', N', hit, (eq_of_heq h2).symm, (eq_of_heq h3).symm⟩
  | _ => exact absurd heq (by simp [XItem.substSo])

/-- And a first-order substitution leaves them alone. -/
theorem mem_eqn_of_mem_xSubstFo {Zs : List (Sigma α)} {τ : S.Srt} {M N : Term S α τ}
    (h : XItem.eqn Zs M N ∈ xSubstFo μ Γ) : XItem.eqn Zs M N ∈ Γ := by
  obtain ⟨it, hit, heq⟩ := List.mem_map.mp h
  cases it with
  | eqn Zs' M' N' =>
    have heq' : XItem.eqn Zs' M' N' = XItem.eqn Zs M N := heq
    rw [← heq']
    exact hit
  | _ => exact absurd heq (by simp [XItem.substFo])

/-- **`Narrowing` carries no equation over**: the replacement and the unifier are both first-order,
so the equations of the system it leaves are the ones the system had. -/
theorem eqn_mem_of_narrowing {ρ₀ : ElemRepl S α} {Γ'' : XSystem S α ι} {xs : List (Sigma α)}
    (hnar : List.Forall₂ (XItem.Narrows ρ₀) Γ Γ'') {Zs : List (Sigma α)} {υ : S.Srt}
    {M N : Term S α υ}
    (hmem : (XItem.eqn Zs M N : XItem S α ι)
      ∈ xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo xs μ) :
    (XItem.eqn Zs M N : XItem S α ι) ∈ Γ := by
  rcases List.mem_append.mp hmem with hj | hj
  · rcases List.mem_append.mp (mem_eqn_of_mem_xSubstFo hj) with hk | hk
    · obtain ⟨it, hit, hnarrow⟩ := exists_mem_of_forall₂_right hnar hk
      obtain rfl : it = XItem.eqn Zs M N := by
        cases hnarrow with
        | eqn Zs M N => rfl
      exact hit
    · obtain ⟨i, heq⟩ := List.mem_ofFn.mp hk
      exact absurd heq (by simp)
  · obtain ⟨q, -, heq⟩ := List.mem_map.mp hj
    exact absurd heq (by simp)

/-- **And it keeps the ones it had**: the replacement rewrites an equation into itself, and so does
the unifier. -/
theorem mem_eqn_narrowing {ρ₀ : ElemRepl S α} {Γ'' : XSystem S α ι} {xs : List (Sigma α)}
    (hnar : List.Forall₂ (XItem.Narrows ρ₀) Γ Γ'') {Zs : List (Sigma α)} {υ : S.Srt}
    {M N : Term S α υ} (hmem : (XItem.eqn Zs M N : XItem S α ι) ∈ Γ) :
    (XItem.eqn Zs M N : XItem S α ι) ∈ xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo xs μ := by
  obtain ⟨jt, hjt, hnarrow⟩ := exists_mem_of_forall₂_left hnar hmem
  obtain rfl : jt = XItem.eqn Zs M N := by
    cases hnarrow with
    | eqn Zs M N => rfl
  exact List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_append_left _ hjt, rfl⟩)

/-- **The environment rules of the new system are the old ones, with the recipes substituted.** -/
def XKnowFrom (Γ Γ' : XSystem S α ι) (ρ : Subst S α α) : Prop :=
  ∀ {τ : S.Srt} (M : Term S α τ) (t : Val S α ι τ), XItem.know M t ∈ Γ' →
    ∃ (M₀ : Term S α τ) (t₀ : Val S α ι τ), XItem.know M₀ t₀ ∈ Γ ∧ M = M₀.subst ρ

/-- **And the equations of the new system are the old ones, with the recipes substituted.** -/
def XEqnFrom (Γ Γ' : XSystem S α ι) (ρ : Subst S α α) : Prop :=
  ∀ (Zs : List (Sigma α)) {τ : S.Srt} (M N : Term S α τ), XItem.eqn Zs M N ∈ Γ' →
    ∃ M₀ N₀ : Term S α τ, XItem.eqn Zs M₀ N₀ ∈ Γ ∧ M = M₀.subst ρ ∧ N = N₀.subst ρ

/-- **`Coalesce` offers the old rules and no other**: it replaces a constraint by a record, and a
record is not a rule. Read with `xRecordOk_coalesce` this is what carries `prop:total_strat_regles`
in its excused form across the step (`xTotStratBut_of_keeps`), at the record the step actually makes
rather than at an unnamed one — which is what a phase with a rule excused needs in order to take its
next step. -/
theorem xKnowFrom_coalesce [DecidableEq (Sigma α)] {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt}
    {X₁ X₂ : α τ} {t : Val S α ι τ} :
    XKnowFrom ((Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.ded X₂ t :: Γ₃)
      (xSubstSo (oneSubst X₂ (Term.var X₁))
        ((Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))
      (oneSubst X₂ (Term.var X₁)) := by
  intro υ M u hmem
  obtain ⟨M₀, hmem', rfl⟩ := mem_know_of_mem_xSubstSo hmem
  refine ⟨M₀, u, ?_, rfl⟩
  rcases List.mem_append.mp hmem' with hj | hj
  · exact List.mem_append_left _ hj
  · rcases List.mem_cons.mp hj with heq | hj
    · exact absurd heq (by simp)
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hj)

/-- **`Imitate`'s**: the constraints it inserts are not rules either. -/
theorem xKnowFrom_imitate [DecidableEq (Sigma α)] {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ}
    {f : S.Op} {hf : S.resSort f = τ} {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)} :
    XKnowFrom (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
      (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        ((Γ₁ ++ List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂))
      (oneSubst X (Term.app f hf fun i => Term.var (Xs i))) := by
  intro υ M u hmem
  obtain ⟨M₀, hmem', rfl⟩ := mem_know_of_mem_xSubstSo hmem
  refine ⟨M₀, u, ?_, rfl⟩
  rcases List.mem_append.mp hmem' with hj | hj
  · rcases List.mem_append.mp hj with hj | hj
    · exact List.mem_append_left _ hj
    · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hj
      exact absurd hi (by simp)
  · rcases List.mem_cons.mp hj with heq | hj
    · exact absurd heq (by simp)
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hj)

/-- **And `Project`'s**, where the unifier is applied as well and the records it appends are
first-order. -/
theorem xKnowFrom_project [DecidableEq (Sigma α)] {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ}
    {M : Term S α τ} {f : S.Op} {hf : S.resSort f = τ}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    {μ : Subst S α α} {xs : List (Sigma α)} :
    XKnowFrom (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
      (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
        ++ xRecordsFo xs μ) (oneSubst X M) := by
  intro υ N u hmem
  rcases List.mem_append.mp hmem with hj | hj
  · obtain ⟨u₀, hj', rfl⟩ := mem_know_of_mem_xSubstFo hj
    obtain ⟨N₀, hj'', rfl⟩ := mem_know_of_mem_xSubstSo hj'
    refine ⟨N₀, u₀, ?_, rfl⟩
    rcases List.mem_append.mp hj'' with hk | hk
    · exact List.mem_append_left _ hk
    · rcases List.mem_cons.mp hk with heq | hk
      · exact absurd heq (by simp)
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hk)
  · obtain ⟨q, -, heq⟩ := List.mem_map.mp hj
    exact absurd heq (by simp)

end Rules

section Levels424

variable [DecidableEq (Sigma α)]

/-- **The levels a step leaves alone**: no parameter moves, and a constraint the system already had
keeps its arity exactly for as long as it stays a constraint.

The second clause used to read `dedLevel Γ' p ≤ dedLevel Γ p` over all of `xDed Γ`. The inequality
was there for one reason only — the variable a step *resolves* leaves `xDed`, and `dedLevel` of a
non-constraint is `0` — so it conflated "the arity did not move" with "the constraint is gone".
Saying the two separately is both sharper and closer to the truth: **no rule ever changes the arity
of a constraint it keeps**, because arity counts the `pub` items before it and no rule removes or
reorders one (see §4b). `XLevelsOk.le` recovers the old form for the consumers that want a bound. -/
def XLevelsOk (Γ Γ' : XSystem S α ι) : Prop :=
  (∀ q : Sigma α, parLevel Γ' q = parLevel Γ q) ∧
    ∀ p ∈ xDed Γ, p ∈ xDed Γ' → dedLevel Γ' p = dedLevel Γ p

/-- **Moving a block inside its own arity zone keeps every level**, which is the form the §4.3
invariants read: they are positional only through `parLevel`, `dedLevel`, `maxpar` and `maxar`, and
`XLevelsOk` is what carries all four across. -/
theorem xLevelsOk_move_block {A C B Δ : XSystem S α ι} (hΔ : ∀ it ∈ Δ, XItem.par it = none)
    (hC : ∀ it ∈ C, XItem.par it = none) :
    XLevelsOk (A ++ Δ ++ C ++ B) (A ++ C ++ Δ ++ B) :=
  ⟨fun q => parLevel_move_block hΔ hC q, fun p _ _ => dedLevel_move_block hΔ hC p⟩

/-- **And the bound it used to state**: at a variable the step resolved, the new arity is `0`. -/
theorem XLevelsOk.le {Γ Γ' : XSystem S α ι} (h : XLevelsOk Γ Γ') :
    ∀ p ∈ xDed Γ, dedLevel Γ' p ≤ dedLevel Γ p := by
  intro p hp
  by_cases hc : p ∈ xDed Γ'
  · exact le_of_eq (h.2 p hp hc)
  · rw [dedLevel_eq_zero_of_not_mem hc]
    exact Nat.zero_le _

end Levels424

section Lemma424

variable [Kinds S] [DecidableEq (Sigma α)]


/-- **What a pre-resolution step's record satisfies**: the hypotheses of `lem:ordering`(3), read at
the variables the *old* system constrains, with the images' levels read in the *new* one — which is
where they have to be read, because `Imitate`'s fresh variables have their arity only there. -/
def XRecordOk (Γ Γ' : XSystem S α ι) (ρ : Subst S α α) : Prop :=
  (∀ p ∈ xPars Γ, ρ p.1 p.2 = Term.var p.2) ∧
    ∀ p ∈ xDed Γ, maxpar Γ' (ρ p.1 p.2) ≤ dedLevel Γ p ∧
      maxar Γ' (ρ p.1 p.2) ≤ dedLevel Γ p

/-- A variable the record leaves alone satisfies the conditions by itself. -/
theorem xRecordOk_of_fixed {Γ Γ' : XSystem S α ι} {ρ : Subst S α α} (hwf : XSysWF Γ)
    (hlev : XLevelsOk Γ Γ') {p : Sigma α} (hp : p ∈ xDed Γ)
    (hfix : ρ p.1 p.2 = Term.var p.2) :
    maxpar Γ' (ρ p.1 p.2) ≤ dedLevel Γ p ∧ maxar Γ' (ρ p.1 p.2) ≤ dedLevel Γ p := by
  have h1 : p ∉ xPars Γ := fun hc => hwf.not_mem_xDed hc hp
  have h2 : parLevel Γ p = 0 := by
    by_contra hc
    exact h1 ((parLevel_pos_iff Γ p).mp (by omega))
  rw [hfix, maxpar_var, maxar_var, hlev.1 p, h2]
  exact ⟨Nat.zero_le _, hlev.le p hp⟩

/-- **The record a `Coalesce` step applies is legal at the arities**: it sends the constraint
variable it resolves to the one that comes *before* it, whose arity is therefore no larger, and
leaves every parameter and every other variable alone. This is the second conclusion of `lem:vnps`
read for the one rule, and it is what lets the equations a phase carries be read at the system the
step leaves, which `lem:vnps`'s existential `ρ` cannot do. -/
theorem xRecordOk_coalesce {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ}
    {t : Val S α ι τ}
    (hwf : XSysWF ((Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.ded X₂ t :: Γ₃))
    (hlev : XLevelsOk ((Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.ded X₂ t :: Γ₃)
      (xSubstSo (oneSubst X₂ (Term.var X₁))
        ((Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) :
    XRecordOk ((Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.ded X₂ t :: Γ₃)
      (xSubstSo (oneSubst X₂ (Term.var X₁))
        ((Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))
      (oneSubst X₂ (Term.var X₁)) := by
  have hX₁ : XItem.ded X₁ t ∈ Γ₁ ++ XItem.ded X₁ t :: Γ₂ :=
    List.mem_append_right _ (List.mem_cons_self ..)
  obtain ⟨hX₂A, -⟩ := not_mem_xDed_of_dedVar (it := XItem.ded X₂ t) hwf rfl
  refine ⟨?_, ?_⟩
  · -- no parameter is a constraint's variable, so the record leaves them alone
    intro p hp
    refine oneSubst_of_ne X₂ (Term.var X₁) p.2 fun hc => hwf.not_mem_xDed hp ?_
    have h1 : (⟨τ, X₂⟩ : Sigma α)
        ∈ xDed ((Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.ded X₂ t :: Γ₃) :=
      List.mem_map.mpr ⟨XItem.ded X₂ t, List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
    rw [← hc] at h1
    exact h1
  · rintro ⟨pτ, pv⟩ hp
    by_cases hpX : (⟨pτ, pv⟩ : Sigma α) = ⟨τ, X₂⟩
    · -- the one it resolves receives the recipe of a constraint that comes before it
      obtain ⟨rfl, h0⟩ := Sigma.ext_iff.mp hpX
      obtain rfl : pv = X₂ := eq_of_heq h0
      dsimp only
      rw [oneSubst_self, maxpar_var, maxar_var]
      have h2 : parLevel ((Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.ded pv t :: Γ₃)
          (⟨pτ, X₁⟩ : Sigma α) = 0 := by
        by_contra hc
        have h3 : (⟨pτ, X₁⟩ : Sigma α)
            ∈ xPars ((Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.ded pv t :: Γ₃) :=
          (parLevel_pos_iff _ _).mp (by omega)
        refine hwf.not_mem_xDed h3 ?_
        rw [xDed_append]
        exact Or.inl (List.mem_map.mpr ⟨XItem.ded X₁ t, hX₁, rfl⟩)
      rw [hlev.1 ⟨pτ, X₁⟩]
      refine ⟨by omega, ?_⟩
      refine le_trans (hlev.le ⟨pτ, X₁⟩ (List.mem_map.mpr ⟨XItem.ded X₁ t,
        List.mem_append_left _ hX₁, rfl⟩)) ?_
      rw [dedLevel_append_of_mem _ _ _ (List.mem_map.mpr ⟨XItem.ded X₁ t, hX₁, rfl⟩),
        dedLevel_append_ded hX₂A]
      exact dedLevel_le_nPars _ _
    · exact xRecordOk_of_fixed hwf hlev hp (oneSubst_of_ne X₂ (Term.var X₁) pv hpX)

/-- **The record an `Imitate` step applies is legal at the arities**: it sends the constraint
variable it resolves to the public symbol applied to *fresh* variables, which the step inserts at
that very position, so each of them carries the resolved constraint's own arity. This is the second
conclusion of `lem:vnps` read for the one rule, at the `ρ` the rule applies rather than at an
existential one, which is what the equations a phase carries need. -/
theorem xRecordOk_imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hwf : XSysWF (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hXs : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉
      xVars (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hlev : XLevelsOk (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
      (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        ((Γ₁ ++ List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂))) :
    XRecordOk (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
      (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        ((Γ₁ ++ List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂))
      (oneSubst X (Term.app f hf fun i => Term.var (Xs i))) := by
  have hblist : (Γ₁ ++ List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
      XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂
      = Γ₁ ++ ((List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        [XItem.solSo X (Term.app f hf fun i => Term.var (Xs i))]) ++ Γ₂ := by simp
  have hBpar : ∀ jt ∈ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
      [XItem.solSo (ι := ι) X (Term.app f hf fun i => Term.var (Xs i))], XItem.par jt = none := by
    intro jt hjt
    rcases List.mem_append.mp hjt with hj | hj
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
      rfl
    · obtain rfl : jt = XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) := by
        simpa using hj
      rfl
  have hXfresh : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉
      xDed (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) :=
    fun i hc => hXs i (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ hc)))
  have hXi : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∈
      xDed ((List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        [XItem.solSo (ι := ι) X (Term.app f hf fun i => Term.var (Xs i))]) := fun i =>
    List.mem_map.mpr ⟨XItem.ded (Xs i) (ts i),
      List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩), rfl⟩
  obtain ⟨hXΓ₁, -⟩ := not_mem_xDed_of_dedVar
    (it := XItem.ded X (fun j => Term.app f hf fun i => ts i j)) hwf rfl
  refine ⟨?_, ?_⟩
  · intro p hp
    refine oneSubst_of_ne X _ p.2 fun hc => hwf.not_mem_xDed hp ?_
    have h1 : (⟨τ, X⟩ : Sigma α)
        ∈ xDed (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) :=
      List.mem_map.mpr ⟨XItem.ded X (fun j => Term.app f hf fun i => ts i j),
        List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
    rw [← hc] at h1
    exact h1
  · rintro ⟨pτ, pv⟩ hp
    by_cases hpX : (⟨pτ, pv⟩ : Sigma α) = ⟨τ, X⟩
    · obtain ⟨rfl, h0⟩ := Sigma.ext_iff.mp hpX
      obtain rfl : pv = X := eq_of_heq h0
      dsimp only
      rw [oneSubst_self]
      refine ⟨?_, ?_⟩
      · rw [maxpar_app]
        refine Finset.sup_le fun i _ => ?_
        rw [maxpar_var, hlev.1 ⟨S.argSort f i, Xs i⟩]
        have h1 : parLevel (Γ₁ ++ XItem.ded pv (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
            (⟨S.argSort f i, Xs i⟩ : Sigma α) = 0 := by
          by_contra hc
          exact hXs i (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xPars_subset_xBound _
            ((parLevel_pos_iff _ _).mp (by omega)))))
        omega
      · rw [maxar_app]
        refine Finset.sup_le fun i _ => ?_
        rw [maxar_var, dedLevel_forall₂ (forall₂_substSo _ _) ⟨S.argSort f i, Xs i⟩, hblist,
          dedLevel_append_block hBpar (fun hc => hXfresh i (by
            rw [xDed_append]
            exact Or.inl hc)) (hXi i)]
        exact le_of_eq (dedLevel_append_ded hXΓ₁).symm
    · exact xRecordOk_of_fixed hwf hlev hp (oneSubst_of_ne X _ pv hpX)

/-- **The record a `Project` step applies is legal at the arities**: the recipe it puts at the
constraint it resolves is *legal at that constraint's position* — the thesis' `maxpar(M), maxar(M) ≤
ar(X)`, which is the rule's own premise — and every other variable is left alone. This is the second
conclusion of `lem:vnps` read for the one rule, at the `ρ` the rule applies. -/
theorem xRecordOk_project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {M : Term S α τ}
    {f : S.Op} {hf : S.resSort f = τ} {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    {μ : Subst S α α} {xs : List (Sigma α)}
    (hwf : XSysWF (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hwf' : XSysWF (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
        ++ xRecordsFo xs μ))
    (hleg : XRecipeOpen Γ₁ M)
    (hlev : XLevelsOk (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
      (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
        ++ xRecordsFo xs μ)) :
    XRecordOk (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
      (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
        ++ xRecordsFo xs μ) (oneSubst X M) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    refine oneSubst_of_ne X M p.2 fun hc => hwf.not_mem_xDed hp ?_
    have h1 : (⟨τ, X⟩ : Sigma α)
        ∈ xDed (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) :=
      List.mem_map.mpr ⟨XItem.ded X (fun j => Term.app f hf fun i => ts i j),
        List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
    rw [← hc] at h1
    exact h1
  · rintro ⟨pτ, pv⟩ hp
    by_cases hpX : (⟨pτ, pv⟩ : Sigma α) = ⟨τ, X⟩
    · obtain ⟨rfl, h0⟩ := Sigma.ext_iff.mp hpX
      obtain rfl : pv = X := eq_of_heq h0
      dsimp only
      rw [oneSubst_self]
      refine ⟨?_, ?_⟩
      · have h1 : maxpar (xSubstFo μ (xSubstSo (oneSubst pv M) (Γ₁ ++ XItem.solSo pv M :: Γ₂))
            ++ xRecordsFo xs μ) M
            = maxpar (Γ₁ ++ XItem.ded pv (fun j => Term.app f hf fun i => ts i j) :: Γ₂) M :=
          Finset.sup_congr rfl fun q _ => hlev.1 q
        rw [h1]
        exact maxpar_le_dedLevel_of_recipeOpen hwf hleg
      · refine Finset.sup_le fun q hq => ?_
        rcases hleg.2 (Finset.mem_coe.mpr hq) with hqp | hqd
        · have h2 : q ∈ xPars (xSubstFo μ (xSubstSo (oneSubst pv M)
              (Γ₁ ++ XItem.solSo pv M :: Γ₂)) ++ xRecordsFo xs μ) := by
            rw [xPars_project (t₀ := fun j => Term.app f hf fun i => ts i j) (xs := xs),
              xPars_append]
            exact Or.inl hqp
          rw [dedLevel_eq_zero_of_not_mem (fun hc => hwf'.not_mem_xDed h2 hc)]
          exact Nat.zero_le _
        · refine le_trans (hlev.le q (by rw [xDed_append]; exact Or.inl hqd)) ?_
          exact le_trans (dedLevel_le_maxar hq) (maxar_le_dedLevel_of_recipeOpen hwf hleg)
    · exact xRecordOk_of_fixed hwf hlev hp (oneSubst_of_ne X M pv hpX)

variable [Nonempty ι]

/-- **What a pre-resolution step does, read for a replay that keeps one rule out.** Its frame list
is the old one substituted, item by item; it resolves one constraint `X ▷? v`, the record fixing
every other variable and carrying every other constraint across; and the recipe it puts at `X`
derives `vμ` either from constraints alone (`Coalesce`, `Imitate`) or by a rule of the old system
whose recipe is legal at the constraint's position and does not mention it (`Project`). The last
clause is what lets a replay avoid a named rule: `cor:appl_context`'s second conclusion puts every
constraint the run resolves `⪯` that rule's recipe, which no legal recipe at the constraint is. -/
def XResolveData (Γ Γ' : XSystem S α ι) (ρ μ : Subst S α α) : Prop :=
  xFrameList Γ' = xSubstFo μ (xSubstSo ρ (xFrameList Γ)) ∧
    ∃ (τ₀ : S.Srt) (X : α τ₀) (v : Val S α ι τ₀), XItem.ded X v ∈ Γ ∧
      (∀ p : Sigma α, p ≠ ⟨τ₀, X⟩ → ρ p.1 p.2 = Term.var p.2) ∧
      (∀ (υ : S.Srt) (Y : α υ) (u : Val S α ι υ), XItem.ded Y u ∈ Γ →
        (⟨υ, Y⟩ : Sigma α) ≠ ⟨τ₀, X⟩ → XItem.ded Y (Val.isubst (diag μ) u) ∈ Γ') ∧
      (∀ (υ : S.Srt) (u : Val S α ι υ), XItem.norm u ∈ Γ →
        XItem.norm (Val.isubst (diag μ) u) ∈ Γ') ∧
      ↑(ρ τ₀ X).varFinset ⊆ xPars Γ' ∪ xDed Γ' ∧
      (XDed (xFactsDed Γ') (ρ τ₀ X) (Val.isubst (diag μ) v) ∨
        ∃ (M : Term S α τ₀) (t : Val S α ι τ₀) (Γ₁ Γ₂ : XSystem S α ι),
          Γ = Γ₁ ++ XItem.ded X v :: Γ₂ ∧ XItem.know M t ∈ Γ ∧ ρ τ₀ X = M ∧
          XRecipeOpen Γ₁ M ∧ (⟨τ₀, X⟩ : Sigma α) ∉ M.varFinset ∧
          (∀ x : α τ₀, v ≠ fun _ => Term.var x) ∧
          Val.isubst (diag μ) t = Val.isubst (diag μ) v)

/-- **`lem:vnps`.** A pre-resolution step can only lower, in the stratification pre-order, the
variables a further pre-resolution step could touch. -/
theorem exists_xPrecOf_xVnps_of_step {Γ Γ' : XSystem S α ι} (hwf : XSysWF Γ) (hwf' : XSysWF Γ')
    (hstrat : XStrat Γ) (hstep : XStep Γ (some Γ')) :
    ∃ ρ μ : Subst S α α, XLevelsOk Γ Γ' ∧ XRecordOk Γ Γ' ρ ∧ XKnowFrom Γ Γ' ρ ∧
      (XRuleTo Γ Γ' ρ μ ∧ XCarriesDed Γ Γ' ρ μ ∧ XEqnTo Γ Γ' ρ) ∧
      XPrecOf Γ' (xVnps Γ') Term.idSubst (xVnps Γ) ρ ∧
      (XEqnFrom Γ Γ' ρ ∧ (∀ Zs ∈ xBinders Γ, SoAvoids ρ Zs) ∧ XResolveData Γ Γ' ρ μ) := by
  classical
  cases hstep with
  | @coalesce Γ₁ Γ₂ Γ₃ τ X₁ X₂ t hne =>
    have hlist : Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)
        = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.ded X₂ t :: Γ₃ := by simp
    have hlist' : Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)
        = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃ := by simp
    rw [hlist] at hwf hstrat
    rw [hlist'] at hwf'
    rw [hlist, hlist']
    have hX₁ : XItem.ded X₁ t ∈ Γ₁ ++ XItem.ded X₁ t :: Γ₂ :=
      List.mem_append_right _ (List.mem_cons_self ..)
    obtain ⟨hX₂A, -⟩ := not_mem_xDed_of_dedVar (it := XItem.ded X₂ t) hwf rfl
    have hX₂Ded : (⟨τ, X₂⟩ : Sigma α) ∈ xDed ((Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.ded X₂ t :: Γ₃)
        := List.mem_map.mpr ⟨XItem.ded X₂ t,
          List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
    obtain ⟨-, hX₂Γ₃⟩ := not_mem_xDed_of_dedVar (it := XItem.ded X₂ t) hwf rfl
    -- the constraints of the new system are old ones, and `X₂` is not among them
    have hdedr : ∀ (υ : S.Srt) (Y : α υ) (u : Val S α ι υ),
        XItem.ded Y u ∈ xSubstSo (oneSubst X₂ (Term.var X₁))
          ((Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃) →
        XItem.ded Y u ∈ (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.ded X₂ t :: Γ₃ := by
      intro υ Y u hu
      have hu' := mem_ded_of_mem_xSubstSo hu
      rcases List.mem_append.mp hu' with hj | hj
      · exact List.mem_append_left _ hj
      · rcases List.mem_cons.mp hj with heq | hj
        · exact absurd heq (by simp)
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hj)
    have hlev : XLevelsOk ((Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.ded X₂ t :: Γ₃)
        (xSubstSo (oneSubst X₂ (Term.var X₁))
          ((Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)) := by
      refine ⟨fun q => ?_, fun p hp hp' => ?_⟩
      · rw [parLevel_forall₂ (List.Forall₂.imp (fun _ _ hit => hit.1) (forall₂_substSo _ _)) q,
          parLevel, parLevel, parLevel?_insert (it := XItem.solSo X₂ (Term.var X₁))
            (by simp [XItem.par]) _ Γ₃ q,
          parLevel?_insert (it := XItem.ded X₂ t) (by simp [XItem.par]) _ Γ₃ q]
      · by_cases hpX : p = (⟨τ, X₂⟩ : Sigma α)
        · subst hpX
          refine absurd hp' ?_
          intro hc
          obtain ⟨jt, hjt, hjd⟩ := List.mem_map.mp hc
          obtain ⟨s, rfl⟩ := exists_val_of_dedVar hjd
          have hjt' := mem_ded_of_mem_xSubstSo hjt
          rcases List.mem_append.mp hjt' with hj | hj
          · obtain ⟨hX₂A, -⟩ := not_mem_xDed_of_dedVar (it := XItem.ded X₂ t) hwf rfl
            exact hX₂A (List.mem_map.mpr ⟨XItem.ded X₂ s, hj, rfl⟩)
          · rcases List.mem_cons.mp hj with heq | hj
            · exact absurd heq (by simp)
            · exact hX₂Γ₃ (List.mem_map.mpr ⟨XItem.ded X₂ s, hj, rfl⟩)
        · rw [dedLevel_forall₂ (forall₂_substSo _ _) p]
          have h1 := dedLevel_replace_block (Γ₁ := Γ₁ ++ XItem.ded X₁ t :: Γ₂) (Γ₂ := Γ₃)
            (Δ := [XItem.solSo X₂ (Term.var X₁)]) (it := XItem.ded X₂ t) (p := p)
            (by simp [XItem.par]) (by simpa [XItem.dedVar] using fun hc => hpX hc.symm)
            (by simp [XItem.par, XItem.dedVar])
          simpa using h1
    refine ⟨oneSubst X₂ (Term.var X₁), Term.idSubst, hlev, xRecordOk_coalesce hwf hlev, ?_,
      xRuleTo_carries_of_resolve hwf (List.mem_append_right _ (List.mem_cons_self ..)) ?_ ?_,
      xPrecOf_xVnps_coalesce hwf hwf', ⟨?_, ?_, ?_⟩⟩
    · intro υ M t hmem
      obtain ⟨M₀, hmem', rfl⟩ := mem_know_of_mem_xSubstSo hmem
      refine ⟨M₀, t, ?_, rfl⟩
      rcases List.mem_append.mp hmem' with hj | hj
      · exact List.mem_append_left _ hj
      · rcases List.mem_cons.mp hj with heq | hj
        · exact absurd heq (by simp)
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hj)
    · intro it hit
      rw [XItem.substFo_id]
      refine Or.imp_right (fun h1 => List.mem_map.mpr ⟨it, h1, rfl⟩) ?_
      rcases List.mem_append.mp hit with h1 | h1
      · exact Or.inr (List.mem_append_left _ h1)
      rcases List.mem_cons.mp h1 with rfl | h1
      · exact Or.inl rfl
      · exact Or.inr (List.mem_append_right _ (List.mem_cons_of_mem _ h1))
    · rw [isubst_diag_id]
      exact xDed_of_ded (List.mem_map.mpr ⟨XItem.ded X₁ t, List.mem_append_left _ hX₁, rfl⟩)
    · intro Zs υ N₁ N₂ hmem
      obtain ⟨M₀, N₀, hmem', rfl, rfl⟩ := mem_eqn_of_mem_xSubstSo hmem
      refine ⟨M₀, N₀, ?_, rfl, rfl⟩
      rcases List.mem_append.mp hmem' with hj | hj
      · exact List.mem_append_left _ hj
      · rcases List.mem_cons.mp hj with heq | hj
        · exact absurd heq (by simp)
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hj)
    · intro Zs hZs
      refine soAvoids_oneSubst hwf hX₂Ded hZs fun p hp => ?_
      rw [Term.varFinset_var, Finset.mem_singleton] at hp
      subst hp
      exact fun hc => not_mem_xDed_of_binder hwf hZs hc
        (mem_xDed_of_mem (List.mem_append_left _ hX₁))
    · have hX₁' : XItem.ded X₁ t ∈ xSubstSo (oneSubst X₂ (Term.var X₁))
          ((Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃) :=
        List.mem_map.mpr ⟨XItem.ded X₁ t, List.mem_append_left _ hX₁, rfl⟩
      refine ⟨?_, τ, X₂, t, List.mem_append_right _ (List.mem_cons_self ..),
        fun p hp => oneSubst_of_ne X₂ _ p.2 fun hc => hp ((Sigma.eta p).symm.trans hc),
        fun υ Y u hu hne => ?_, fun υ u hu => ?_, ?_, Or.inl ?_⟩
      · rw [show xSubstFo Term.idSubst (xSubstSo (oneSubst X₂ (Term.var X₁)) (xFrameList _))
            = xSubstSo (oneSubst X₂ (Term.var X₁)) (xFrameList _) from
            (List.map_congr_left (g := id) fun it _ => XItem.substFo_id it).trans (List.map_id _),
          xFrameList_xSubstSo]
        congr 1
        simp only [xFrameList_append, xFrameList_cons_ded,
          xFrameList_cons_slack (rfl : XItem.isSlack (XItem.solSo X₂ (Term.var X₁)) = true)]
      · rw [isubst_diag_id]
        refine List.mem_map.mpr ⟨XItem.ded Y u, ?_, rfl⟩
        rcases List.mem_append.mp hu with hj | hj
        · exact List.mem_append_left _ hj
        · rcases List.mem_cons.mp hj with heq | hj
          · exfalso
            rw [XItem.ded.injEq] at heq
            obtain ⟨rfl, hY, -⟩ := heq
            exact hne (by rw [eq_of_heq hY])
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hj)
      · rw [isubst_diag_id]
        refine List.mem_map.mpr ⟨XItem.norm u, ?_, rfl⟩
        rcases List.mem_append.mp hu with hj | hj
        · exact List.mem_append_left _ hj
        · rcases List.mem_cons.mp hj with heq | hj
          · exact absurd heq (by simp)
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hj)
      · rw [oneSubst_self, Term.varFinset_var, Finset.coe_singleton, Set.singleton_subset_iff]
        exact Or.inr (mem_xDed_of_mem hX₁')
      · rw [oneSubst_self, isubst_diag_id]
        exact .fact ⟨X₁, rfl, hX₁'⟩
  | @imitate Γ₁ Γ₂ τ X f hf hpub Xs ts hXs hXsnd =>
    have hblist : (Γ₁ ++ List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂
        = Γ₁ ++ ((List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          [XItem.solSo X (Term.app f hf fun i => Term.var (Xs i))]) ++ Γ₂ := by simp
    have hBpar : ∀ jt ∈ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        [XItem.solSo X (Term.app f hf fun i => Term.var (Xs i))], XItem.par jt = none := by
      intro jt hjt
      rcases List.mem_append.mp hjt with hj | hj
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
        rfl
      · obtain rfl : jt = XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) := by
          simpa using hj
        rfl
    have hXfresh : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉
        xDed (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) :=
      fun i hc => hXs i (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ hc)))
    have hXi : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∈
        xDed ((List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          [XItem.solSo X (Term.app f hf fun i => Term.var (Xs i))]) := fun i =>
      List.mem_map.mpr ⟨XItem.ded (Xs i) (ts i),
        List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩), rfl⟩
    obtain ⟨hXΓ₁, hXΓ₂⟩ := not_mem_xDed_of_dedVar
      (it := XItem.ded X (fun j => Term.app f hf fun i => ts i j)) hwf rfl
    have hlev : XLevelsOk (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
        (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
          ((Γ₁ ++ List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
            XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)) := by
      refine ⟨fun q => ?_, fun p hp hp' => ?_⟩
      · rw [parLevel_forall₂ (List.Forall₂.imp (fun _ _ hit => hit.1) (forall₂_substSo _ _)) q,
          hblist]
        exact parLevel_replace_block (by simp [XItem.par]) hBpar q
      · by_cases hpX : p = (⟨τ, X⟩ : Sigma α)
        · subst hpX
          refine absurd hp' ?_
          intro hc
          obtain ⟨jt, hjt, hjd⟩ := List.mem_map.mp hc
          obtain ⟨s, rfl⟩ := exists_val_of_dedVar hjd
          have hjt' := mem_ded_of_mem_xSubstSo hjt
          rcases List.mem_append.mp hjt' with hj | hj
          · rcases List.mem_append.mp hj with hj | hj
            · exact hXΓ₁ (List.mem_map.mpr ⟨XItem.ded X s, hj, rfl⟩)
            · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hj
              have hi' : XItem.ded (Xs i) (ts i) = XItem.ded X s := hi
              simp only [XItem.ded.injEq] at hi'
              obtain ⟨hs, h2, -⟩ := hi'
              have heq2 : (⟨S.argSort f i, Xs i⟩ : Sigma α) = ⟨τ, X⟩ :=
                Sigma.ext_iff.mpr ⟨hs, h2⟩
              refine hXfresh i ?_
              rw [heq2]
              exact List.mem_map.mpr ⟨XItem.ded X (fun j => Term.app f hf fun i => ts i j),
                List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
          · rcases List.mem_cons.mp hj with heq | hj
            · exact absurd heq (by simp)
            · exact hXΓ₂ (List.mem_map.mpr ⟨XItem.ded X s, hj, rfl⟩)
        · rw [dedLevel_forall₂ (forall₂_substSo _ _) p, hblist]
          refine dedLevel_replace_block (by simp [XItem.par])
            (by simpa [XItem.dedVar] using fun hc => hpX hc.symm) fun jt hjt => ⟨hBpar jt hjt, ?_⟩
          rcases List.mem_append.mp hjt with hj | hj
          · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
            intro hc
            obtain rfl : (⟨S.argSort f i, Xs i⟩ : Sigma α) = p := Option.some.inj hc
            exact hXfresh i hp
          · obtain rfl : jt = XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) := by
              simpa using hj
            simp [XItem.dedVar]
    refine ⟨oneSubst X (Term.app f hf fun i => Term.var (Xs i)), Term.idSubst, hlev,
      xRecordOk_imitate hwf hXs hlev, ?_,
      xRuleTo_carries_of_resolve hwf (List.mem_append_right _ (List.mem_cons_self ..)) ?_ ?_,
      xPrecOf_xVnps_imitate hwf hwf', ⟨?_, ?_, ?_⟩⟩
    · intro υ M t hmem
      obtain ⟨M₀, hmem', rfl⟩ := mem_know_of_mem_xSubstSo hmem
      refine ⟨M₀, t, ?_, rfl⟩
      rcases List.mem_append.mp hmem' with hj | hj
      · rcases List.mem_append.mp hj with hj | hj
        · exact List.mem_append_left _ hj
        · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hj
          exact absurd hi (by simp)
      · rcases List.mem_cons.mp hj with heq | hj
        · exact absurd heq (by simp)
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hj)
    · intro it hit
      rw [XItem.substFo_id]
      refine Or.imp_right (fun h1 => List.mem_map.mpr ⟨it, h1, rfl⟩) ?_
      rcases List.mem_append.mp hit with h1 | h1
      · exact Or.inr (List.mem_append_left _ (List.mem_append_left _ h1))
      rcases List.mem_cons.mp h1 with rfl | h1
      · exact Or.inl rfl
      · exact Or.inr (List.mem_append_right _ (List.mem_cons_of_mem _ h1))
    · rw [isubst_diag_id]
      refine .app hf hpub _ _ fun i => xDed_of_ded (List.mem_map.mpr
        ⟨XItem.ded (Xs i) (ts i), ?_, rfl⟩)
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
    · intro Zs υ N₁ N₂ hmem
      obtain ⟨M₀, N₀, hmem', rfl, rfl⟩ := mem_eqn_of_mem_xSubstSo hmem
      refine ⟨M₀, N₀, ?_, rfl, rfl⟩
      rcases List.mem_append.mp hmem' with hj | hj
      · rcases List.mem_append.mp hj with hj | hj
        · exact List.mem_append_left _ hj
        · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hj
          exact absurd hi (by simp)
      · rcases List.mem_cons.mp hj with heq | hj
        · exact absurd heq (by simp)
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hj)
    · intro Zs hZs
      refine soAvoids_oneSubst hwf (List.mem_map.mpr
        ⟨XItem.ded X (fun j => Term.app f hf fun i => ts i j),
          List.mem_append_right _ (List.mem_cons_self ..), rfl⟩) hZs fun p hp => ?_
      rw [Term.varFinset_app, Finset.mem_biUnion] at hp
      obtain ⟨i, -, hp⟩ := hp
      rw [Term.varFinset_var, Finset.mem_singleton] at hp
      subst hp
      exact fun hc => hXs i (mem_xVars_of_mem_xIntro (mem_xIntro_of_binder hZs hc))
    · have hXi' : ∀ i, XItem.ded (Xs i) (ts i) ∈
          xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
            ((Γ₁ ++ List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
              XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂) := fun i =>
        List.mem_map.mpr ⟨XItem.ded (Xs i) (ts i),
          List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩)), rfl⟩
      refine ⟨?_, τ, X, fun j => Term.app f hf fun i => ts i j,
        List.mem_append_right _ (List.mem_cons_self ..),
        fun p hp => oneSubst_of_ne X _ p.2 fun hc => hp ((Sigma.eta p).symm.trans hc),
        fun υ Y u hu hne => ?_, fun υ u hu => ?_, ?_, Or.inl ?_⟩
      · have hofn : xFrameList (List.ofFn fun i => XItem.ded (ι := ι) (Xs i) (ts i)) = [] :=
          xFrameList_eq_nil fun it hit => by
            obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hit
            exact Or.inr rfl
        rw [show xSubstFo Term.idSubst
              (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i))) (xFrameList _))
            = xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i))) (xFrameList _) from
            (List.map_congr_left (g := id) fun it _ => XItem.substFo_id it).trans (List.map_id _),
          xFrameList_xSubstSo]
        congr 1
        simp only [xFrameList_append, xFrameList_cons_ded, hofn, List.append_nil,
          xFrameList_cons_slack
            (rfl : XItem.isSlack (XItem.solSo X (Term.app f hf fun i => Term.var (Xs i))) = true)]
      · rw [isubst_diag_id]
        refine List.mem_map.mpr ⟨XItem.ded Y u, ?_, rfl⟩
        rcases List.mem_append.mp hu with hj | hj
        · exact List.mem_append_left _ (List.mem_append_left _ hj)
        · rcases List.mem_cons.mp hj with heq | hj
          · exfalso
            rw [XItem.ded.injEq] at heq
            obtain ⟨rfl, hY, -⟩ := heq
            exact hne (by rw [eq_of_heq hY])
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hj)
      · rw [isubst_diag_id]
        refine List.mem_map.mpr ⟨XItem.norm u, ?_, rfl⟩
        rcases List.mem_append.mp hu with hj | hj
        · exact List.mem_append_left _ (List.mem_append_left _ hj)
        · rcases List.mem_cons.mp hj with heq | hj
          · exact absurd heq (by simp)
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hj)
      · rw [oneSubst_self]
        intro p hp
        rw [Finset.mem_coe, Term.varFinset_app, Finset.mem_biUnion] at hp
        obtain ⟨i, -, hp⟩ := hp
        rw [Term.varFinset_var, Finset.mem_singleton] at hp
        subst hp
        exact Or.inr (mem_xDed_of_mem (hXi' i))
      · rw [oneSubst_self, isubst_diag_id]
        exact .app hf hpub _ _ fun i => .fact ⟨Xs i, rfl, hXi' i⟩
  | @project Γ₁ Γ₂ τ X t M f hf ts μ xs hrule hleg hX hcovt hunif hμ hsupp hxs hxsnd hxsfresh
      hμimg hμvars =>
    obtain ⟨hXΓ₁, hXΓ₂⟩ := not_mem_xDed_of_dedVar
      (it := XItem.ded X (fun j => Term.app f hf fun i => ts i j)) hwf rfl
    have hlev : XLevelsOk (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
        (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
          ++ xRecordsFo xs μ) := by
      refine ⟨fun q => parLevel_project (t₀ := fun j => Term.app f hf fun i => ts i j)
        (xs := xs) q, fun p hp hp' => ?_⟩
      by_cases hpX : p = (⟨τ, X⟩ : Sigma α)
      · subst hpX
        refine absurd hp' ?_
        intro hc
        obtain ⟨jt, hjt, hjd⟩ := List.mem_map.mp hc
        obtain ⟨s, rfl⟩ := exists_val_of_dedVar hjd
        obtain ⟨s', hs', -⟩ := mem_xSubstFo_ded (mem_ded_project_iff.mp hjt)
        rcases List.mem_append.mp hs' with hj | hj
        · exact hXΓ₁ (List.mem_map.mpr ⟨XItem.ded X s', hj, rfl⟩)
        · rcases List.mem_cons.mp hj with heq | hj
          · exact absurd heq (by simp)
          · exact hXΓ₂ (List.mem_map.mpr ⟨XItem.ded X s', hj, rfl⟩)
      · exact dedLevel_project (t₀ := fun j => Term.app f hf fun i => ts i j) (xs := xs) hpX
    have hMfix : M.subst (oneSubst X M) = M :=
      Term.subst_eq_self_of_eq_var fun p hp => oneSubst_of_ne X M p.2 fun hc => hX (by
        rw [← hc]
        exact hp)
    refine ⟨oneSubst X M, μ, hlev, xRecordOk_project hwf hwf' hleg hlev, ?_,
      xRuleTo_carries_of_resolve hwf (List.mem_append_right _ (List.mem_cons_self ..)) ?_ ?_,
      xPrecOf_xVnps_project hwf hwf' hstrat hrule hsupp hxs hμvars, ⟨?_, ?_, ?_⟩⟩
    · intro υ N u hmem
      rcases List.mem_append.mp hmem with hj | hj
      · obtain ⟨u₀, hj', rfl⟩ := mem_know_of_mem_xSubstFo hj
        obtain ⟨N₀, hj'', rfl⟩ := mem_know_of_mem_xSubstSo hj'
        refine ⟨N₀, u₀, ?_, rfl⟩
        rcases List.mem_append.mp hj'' with hk | hk
        · exact List.mem_append_left _ hk
        · rcases List.mem_cons.mp hk with heq | hk
          · exact absurd heq (by simp)
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hk)
      · obtain ⟨q, -, heq⟩ := List.mem_map.mp hj
        exact absurd heq (by simp)
    · intro it hit
      refine Or.imp_right (fun h1 => List.mem_append_left _ (List.mem_map.mpr
        ⟨XItem.substSo (oneSubst X M) it, List.mem_map.mpr ⟨it, h1, rfl⟩, rfl⟩)) ?_
      rcases List.mem_append.mp hit with h1 | h1
      · exact Or.inr (List.mem_append_left _ h1)
      rcases List.mem_cons.mp h1 with rfl | h1
      · exact Or.inl rfl
      · exact Or.inr (List.mem_append_right _ (List.mem_cons_of_mem _ h1))
    · rw [← hunif]
      refine xDed_of_know (List.mem_append_left _ (List.mem_map.mpr
        ⟨XItem.substSo (oneSubst X M) (XItem.know M t), List.mem_map.mpr
          ⟨XItem.know M t, ?_, rfl⟩, by simp [XItem.substSo, XItem.substFo, hMfix]⟩))
      rcases List.mem_append.mp hrule with h1 | h1
      · exact List.mem_append_left _ h1
      rcases List.mem_cons.mp h1 with h2 | h2
      · exact absurd h2 (by simp)
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
    · intro Zs υ N₁ N₂ hmem
      rcases List.mem_append.mp hmem with hj | hj
      · obtain ⟨M₀, N₀, hj', rfl, rfl⟩ := mem_eqn_of_mem_xSubstSo (mem_eqn_of_mem_xSubstFo hj)
        refine ⟨M₀, N₀, ?_, rfl, rfl⟩
        rcases List.mem_append.mp hj' with hk | hk
        · exact List.mem_append_left _ hk
        · rcases List.mem_cons.mp hk with heq | hk
          · exact absurd heq (by simp)
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hk)
      · obtain ⟨q, -, heq⟩ := List.mem_map.mp hj
        exact absurd heq (by simp)
    · intro Zs hZs
      refine soAvoids_oneSubst hwf (List.mem_map.mpr
        ⟨XItem.ded X (fun j => Term.app f hf fun i => ts i j),
          List.mem_append_right _ (List.mem_cons_self ..), rfl⟩) hZs fun p hp => ?_
      rcases hleg.2 hp with hpar | hded
      · refine fun hc => not_mem_xPars_of_binder hwf hZs hc ?_
        rw [show Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂
          = Γ₁ ++ [XItem.ded X (fun j => Term.app f hf fun i => ts i j)] ++ Γ₂ by simp,
          xPars_append, xPars_append]
        exact Or.inl (Or.inl hpar)
      · refine fun hc => not_mem_xDed_of_binder hwf hZs hc ?_
        rw [show Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂
          = Γ₁ ++ [XItem.ded X (fun j => Term.app f hf fun i => ts i j)] ++ Γ₂ by simp,
          xDed_append, xDed_append]
        exact Or.inl (Or.inl hded)
    · refine ⟨?_, τ, X, fun j => Term.app f hf fun i => ts i j,
        List.mem_append_right _ (List.mem_cons_self ..),
        fun p hp => oneSubst_of_ne X _ p.2 fun hc => hp ((Sigma.eta p).symm.trans hc),
        fun υ Y u hu hne => ?_, fun υ u hu => ?_, ?_,
        Or.inr ⟨M, t, Γ₁, Γ₂, rfl, hrule, oneSubst_self X M, hleg, hX, fun x hc => ?_, hunif⟩⟩
      · rw [xFrameList_append, xFrameList_xRecordsFo, List.append_nil, xFrameList_xSubstFo,
          xFrameList_xSubstSo]
        congr 2
        simp only [xFrameList_append, xFrameList_cons_ded,
          xFrameList_cons_slack (rfl : XItem.isSlack (XItem.solSo X M) = true)]
      · refine List.mem_append_left _ (List.mem_map.mpr
          ⟨XItem.substSo (oneSubst X M) (XItem.ded Y u), List.mem_map.mpr ⟨XItem.ded Y u, ?_, rfl⟩,
            rfl⟩)
        rcases List.mem_append.mp hu with hj | hj
        · exact List.mem_append_left _ hj
        · rcases List.mem_cons.mp hj with heq | hj
          · exfalso
            rw [XItem.ded.injEq] at heq
            obtain ⟨rfl, hY, -⟩ := heq
            exact hne (by rw [eq_of_heq hY])
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hj)
      · refine List.mem_append_left _ (List.mem_map.mpr
          ⟨XItem.substSo (oneSubst X M) (XItem.norm u), List.mem_map.mpr ⟨XItem.norm u, ?_, rfl⟩,
            rfl⟩)
        rcases List.mem_append.mp hu with hj | hj
        · exact List.mem_append_left _ hj
        · rcases List.mem_cons.mp hj with heq | hj
          · exact absurd heq (by simp)
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hj)
      · -- the recipe is legal at the constraint, whose prefix the new system keeps
        rw [oneSubst_self]
        intro p hp
        rcases hleg.2 hp with hpar | hded
        · refine Or.inl ?_
          rw [xPars_append, xPars_substFo, xPars_substSo, xPars_xRecordsFo, Set.union_empty,
            xPars_append]
          exact Or.inl hpar
        · refine Or.inr ?_
          rw [xDed_append, xDed_substFo, xDed_substSo, xDed_append]
          exact Or.inl (Or.inl hded)
      · have := congrFun hc (Classical.arbitrary ι)
        simp at this

/-- **The arity bound on what a step leaves not pre-resolved travels along the step**, which is the
second conclusion of `cor:appl_context` and `cor:appl_narrowing` read at one pre-resolution rule.
`lem:vnps` puts every variable the new system leaves unresolved below the old ones in the
stratification pre-order, and the record the step applies is legal at *their* arities (`XRecordOk`),
so either way the new arity is under the same bound. This is what lets the frame the phase reads
`Rfun*` over stay restricted to the rules of `≤ k` parameters — the thesis' `Φ₁`. -/
theorem dedLevel_le_of_step {Γ Γ' : XSystem S α ι} {k : ℕ} (hwf : XSysWF Γ) (hwf' : XSysWF Γ')
    (hstrat : XStrat Γ) (hstep : XStep Γ (some Γ'))
    (harity : ∀ p ∈ xVnps Γ, dedLevel Γ p ≤ k) : ∀ p ∈ xVnps Γ', dedLevel Γ' p ≤ k := by
  obtain ⟨ρ, μ, -, hrec, -, -, hprec, -⟩ := exists_xPrecOf_xVnps_of_step hwf hwf' hstrat hstep
  -- the record's images need no more parameters, and no more arity, than the constraints they go to
  have hbound : ∀ q ∈ xVnps Γ, maxar Γ' (ρ q.1 q.2) ≤ k ∧ maxpar Γ' (ρ q.1 q.2) ≤ k := by
    intro q hq
    obtain ⟨t, hit, -⟩ := mem_xVnps.mp hq
    have hqd : q ∈ xDed Γ := mem_xDed_of_mem hit
    exact ⟨le_trans (hrec.2 q hqd).2 (harity q hq), le_trans (hrec.2 q hqd).1 (harity q hq)⟩
  intro p hp
  have hpv : p ∈ varsOf (xVnps Γ') Term.idSubst := by
    refine Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩
    simp [Term.idSubst]
  rcases hprec.2 p hpv with hc | hc
  · obtain ⟨q, hq, hpq⟩ := Finset.mem_biUnion.mp hc
    exact le_trans (dedLevel_le_maxar hpq) (hbound q hq).1
  · refine le_of_lt (lt_of_lt_of_le hc ?_)
    exact Finset.sup_le fun q hq => (hbound q hq).2

end Lemma424

/-! ### What the main rules do to the levels

Five of the six main rules move no level at all: they insert items that publish nothing and bind
fresh variables, or replace one item by another of the same two selectors. These are the readings
the two `prop:total_strat_*` and `cor:appl_narrowing` use. -/

section Levels

variable {μ : Subst S α α} {xs : List (Sigma α)}

/-- And conversely, which is what reading the assignment *away from* the constraints needs. -/
theorem mem_xDed_constrain' {τ : S.Srt} {u : Val S α ι τ} {Γ₁ Γ₂ : XSystem S α ι}
    {p : Sigma α} (hp : p ∈ xDed (Γ₁ ++ Γ₂)) :
    p ∈ xDed (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) := by
  rw [xDed_append, xDed_substFo]
  obtain ⟨jt, hjt, hjd⟩ := List.mem_map.mp hp
  exact Or.inl (List.mem_map.mpr ⟨jt, List.mem_append_left _ hjt, hjd⟩)

/-- **The constraints of the system `Constrain` leaves are the old ones**: the records it appends
are first-order and bind nothing, and the equality it solves was never a constraint. -/
theorem mem_xDed_constrain {τ : S.Srt} {u : Val S α ι τ} {Γ₁ Γ₂ : XSystem S α ι}
    {p : Sigma α}
    (hp : p ∈ xDed (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ)) :
    p ∈ xDed (Γ₁ ++ Γ₂) := by
  rw [xDed_append, xDed_substFo] at hp
  rcases hp with hp | hp
  · obtain ⟨jt, hjt, hjd⟩ := List.mem_map.mp hp
    rcases List.mem_append.mp hjt with hj | hj
    · rcases List.mem_append.mp hj with hk | hk
      · exact List.mem_map.mpr ⟨jt, List.mem_append_left _ hk, hjd⟩
      · exact List.mem_map.mpr ⟨jt, List.mem_append_right _ hk, hjd⟩
    · obtain rfl : jt = XItem.norm u := by simpa using hj
      exact absurd hjd (by simp [XItem.dedVar])
  · obtain ⟨jt, hjt, hjd⟩ := List.mem_map.mp hp
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hjt
    exact absurd hjd (by simp [XItem.dedVar])

variable [DecidableEq (Sigma α)] {Γ Γ' : XSystem S α ι}

/-- **The levels a rule that inserts a block leaves alone**: a block that publishes nothing moves no
parameter, and if the constraints it introduces are fresh, no old constraint gains arity. This is
what both `Context` rules, and `Relate` as the case `Γ₂ = []`, do to the levels. -/
theorem xLevelsOk_block {Γ₁ Γ₂ Δ : XSystem S α ι} (hpar : ∀ jt ∈ Δ, XItem.par jt = none)
    (hfr : ∀ jt ∈ Δ, ∀ p : Sigma α, XItem.dedVar jt = some p → p ∉ xDed (Γ₁ ++ Γ₂)) :
    XLevelsOk (Γ₁ ++ Γ₂) (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂) ++ xRecordsFo xs μ) :=
  ⟨fun q => parLevel_insert_substFo hpar q,
    fun _ hp _ => dedLevel_insert_substFo hpar hfr hp⟩

/-- **Relate** appends a constraint, an equation and a normalisation condition — none of them a
parameter, and its constraint is fresh. -/
theorem xLevelsOk_relate {τ : S.Srt} {X₀ : α τ} {M₀ : Term S α τ} {t₀ : Val S α ι τ} :
    XLevelsOk Γ (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) := by
  have hpar : ∀ jt ∈ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀],
      XItem.par jt = none := by
    intro jt hjt
    rcases List.mem_cons.mp hjt with rfl | hjt
    · rfl
    · rcases List.mem_cons.mp hjt with rfl | hjt
      · rfl
      · rcases List.mem_cons.mp hjt with rfl | hjt
        · rfl
        · exact absurd hjt (by simp)
  refine ⟨fun q => ?_, fun p hp _ => dedLevel_append_of_mem Γ _ p hp⟩
  have h1 := parLevel_insert_block hpar Γ [] q
  simpa using h1

/-- **Discard** replaces one item by another that publishes nothing and binds nothing, so no level
moves at all. -/
theorem xLevelsOk_discard {τ : S.Srt} {M N : Term S α τ} {t : Val S α ι τ}
    {Γ₁ Γ₂ : XSystem S α ι} :
    XLevelsOk (Γ₁ ++ XItem.know M t :: Γ₂) (Γ₁ ++ XItem.eqn [] N M :: Γ₂) := by
  have hf := forall₂_replace (Γ₁ := Γ₁) (Γ₂ := Γ₂) (it := XItem.know M t)
    (it' := XItem.eqn [] N M) rfl rfl
  exact ⟨fun q => parLevel_forall₂ (List.Forall₂.imp (fun _ _ hit => hit.1) hf) q,
    fun p _ _ => dedLevel_forall₂ hf p⟩

/-- **Constrain** drops the equation it solves and appends a normalisation condition, then
substitutes the values: no parameter moves and no constraint gains arity. -/
theorem xLevelsOk_constrain {τ : S.Srt} {u v : Val S α ι τ} {Γ₁ Γ₂ : XSystem S α ι} :
    XLevelsOk (Γ₁ ++ XItem.eq u v :: Γ₂)
      (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) := by
  have hnorm : ∀ jt ∈ [XItem.norm (ι := ι) u], XItem.par jt = none := by
    intro jt hjt
    obtain rfl : jt = XItem.norm u := by simpa using hjt
    rfl
  have hnormd : ∀ (p : Sigma α), ∀ jt ∈ [XItem.norm (ι := ι) u],
      XItem.par jt = none ∧ XItem.dedVar jt ≠ some p := by
    intro p jt hjt
    obtain rfl : jt = XItem.norm u := by simpa using hjt
    exact ⟨rfl, by simp [XItem.dedVar]⟩
  refine ⟨fun q => ?_, fun p hp hp' => ?_⟩
  · -- the levels of the parameters are those of the old system
    have h1 : parLevel (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) q
        = parLevel (Γ₁ ++ Γ₂ ++ [XItem.norm u]) q := by
      have h2 := parLevel_insert_substFo (Γ₁ := Γ₁ ++ Γ₂ ++ [XItem.norm u])
        (Γ₂ := ([] : XSystem S α ι)) (Δ := ([] : XSystem S α ι)) (μ := μ) (xs := xs)
        (by simp) q
      simpa using h2
    have h3 : parLevel (Γ₁ ++ Γ₂ ++ [XItem.norm u]) q = parLevel (Γ₁ ++ Γ₂) q := by
      have h4 := parLevel_insert_block hnorm (Γ₁ ++ Γ₂) [] q
      simpa using h4
    have h5 : parLevel (Γ₁ ++ Γ₂) q = parLevel (Γ₁ ++ XItem.eq u v :: Γ₂) q := by
      rw [parLevel, parLevel, parLevel?_insert (it := XItem.eq u v) (by simp [XItem.par]) Γ₁ Γ₂ q]
    rw [h1, h3, h5]
  · -- and no constraint of the old system gains arity
    have hpold : p ∈ xDed (Γ₁ ++ Γ₂) := by
      obtain ⟨jt, hjt, hjd⟩ := List.mem_map.mp hp
      rcases List.mem_append.mp hjt with hj | hj
      · exact List.mem_map.mpr ⟨jt, List.mem_append_left _ hj, hjd⟩
      · rcases List.mem_cons.mp hj with rfl | hj
        · exact absurd hjd (by simp [XItem.dedVar])
        · exact List.mem_map.mpr ⟨jt, List.mem_append_right _ hj, hjd⟩
    have h1 : dedLevel (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) p
        = dedLevel (Γ₁ ++ Γ₂ ++ [XItem.norm u]) p := by
      have h2 := dedLevel_insert_substFo (Γ₁ := Γ₁ ++ Γ₂ ++ [XItem.norm u])
        (Γ₂ := ([] : XSystem S α ι)) (Δ := ([] : XSystem S α ι)) (μ := μ) (xs := xs)
        (by simp) (by simp) (p := p) (by
          have h6 : p ∈ xDed (Γ₁ ++ Γ₂) := hpold
          simp only [xDed_append] at h6 ⊢
          tauto)
      simpa using h2
    have h3 : dedLevel (Γ₁ ++ Γ₂ ++ [XItem.norm u]) p = dedLevel (Γ₁ ++ Γ₂) p := by
      have h4 := dedLevel_insert_block (hnormd p) (Γ₁ ++ Γ₂) []
      simpa using h4
    have h5 : dedLevel (Γ₁ ++ Γ₂) p = dedLevel (Γ₁ ++ XItem.eq u v :: Γ₂) p := by
      rw [dedLevel, dedLevel, dedLevel?_insert (it := XItem.eq u v) (by simp [XItem.par])
        (by simp [XItem.dedVar]) Γ₁ Γ₂]
    rw [h1, h3, h5]

/-- **And their arities are the old ones**, which `XLevelsOk`'s inequality states only one way. -/
theorem dedLevel_constrain {τ : S.Srt} {u v : Val S α ι τ} {Γ₁ Γ₂ : XSystem S α ι}
    {p : Sigma α} (hp : p ∈ xDed (Γ₁ ++ Γ₂)) :
    dedLevel (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) p
      = dedLevel (Γ₁ ++ XItem.eq u v :: Γ₂) p := by
  have hnormd : ∀ (q : Sigma α), ∀ jt ∈ [XItem.norm (ι := ι) u],
      XItem.par jt = none ∧ XItem.dedVar jt ≠ some q := by
    intro q jt hjt
    obtain rfl : jt = XItem.norm u := by simpa using hjt
    exact ⟨rfl, by simp [XItem.dedVar]⟩
  have h1 : dedLevel (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) p
      = dedLevel (Γ₁ ++ Γ₂ ++ [XItem.norm u]) p := by
    have h2 := dedLevel_insert_substFo (Γ₁ := Γ₁ ++ Γ₂ ++ [XItem.norm u])
      (Γ₂ := ([] : XSystem S α ι)) (Δ := ([] : XSystem S α ι)) (μ := μ) (xs := xs)
      (by simp) (by simp) (p := p) (by
        simp only [xDed_append] at hp ⊢
        tauto)
    simpa using h2
  have h3 : dedLevel (Γ₁ ++ Γ₂ ++ [XItem.norm u]) p = dedLevel (Γ₁ ++ Γ₂) p := by
    have h4 := dedLevel_insert_block (hnormd p) (Γ₁ ++ Γ₂) []
    simpa using h4
  have h5 : dedLevel (Γ₁ ++ Γ₂) p = dedLevel (Γ₁ ++ XItem.eq u v :: Γ₂) p := by
    rw [dedLevel, dedLevel, dedLevel?_insert (it := XItem.eq u v) (by simp [XItem.par])
      (by simp [XItem.dedVar]) Γ₁ Γ₂]
  rw [h1, h3, h5]

/-- **And they keep their arity.** This is the equality `XLevelsOk` reads as an inequality, and the
form the invariant's arity bound needs. -/
theorem dedLevel_narrowing {ρ₀ : ElemRepl S α} {Γ Γ'' : XSystem S α ι}
    (hnar : List.Forall₂ (XItem.Narrows ρ₀) Γ Γ'') {p : Sigma α} (hp : p ∈ xDed Γ) :
    dedLevel (xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo (ι := ι) xs μ) p = dedLevel Γ p := by
  have hNded : ∀ (q : Sigma α), ∀ jt ∈ xNorms (ι := ι) ρ₀,
      XItem.par jt = none ∧ XItem.dedVar jt ≠ some q := by
    intro q jt hjt
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hjt
    exact ⟨rfl, by simp [XItem.dedVar]⟩
  have hsel : List.Forall₂ (fun it jt => XItem.par it = XItem.par jt ∧
      XItem.dedVar it = XItem.dedVar jt) Γ Γ'' :=
    hnar.imp fun _ _ hit => ⟨(XItem.par_narrows hit).symm, (XItem.dedVar_narrows hit).symm⟩
  have hp'' : p ∈ xDed Γ'' := by
    rw [xDed_forall₂ hnar]
    exact hp
  have h1 : dedLevel (xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo (ι := ι) xs μ) p
      = dedLevel (Γ'' ++ xNorms ρ₀) p := by
    have h2 := dedLevel_insert_substFo (Γ₁ := Γ'' ++ xNorms ρ₀)
      (Γ₂ := ([] : XSystem S α ι)) (Δ := ([] : XSystem S α ι)) (μ := μ) (xs := xs)
      (by simp) (by simp) (p := p) (by
        simp only [xDed_append] at *
        tauto)
    simpa using h2
  have h3 : dedLevel (Γ'' ++ xNorms (ι := ι) ρ₀) p = dedLevel Γ'' p := by
    have h4 := dedLevel_insert_block (hNded p) Γ'' []
    simpa using h4
  rw [h1, h3, dedLevel_forall₂ hsel p]

/-- **Narrowing** replaces a term inside the values, appends the normalisation conditions and
substitutes: the two selectors the levels are read off do not move. -/
theorem xLevelsOk_narrowing {ρ₀ : ElemRepl S α} {Γ Γ'' : XSystem S α ι}
    (hnar : List.Forall₂ (XItem.Narrows ρ₀) Γ Γ'') :
    XLevelsOk Γ (xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo xs μ) := by
  have hNpar : ∀ jt ∈ xNorms (ι := ι) ρ₀, XItem.par jt = none := by
    intro jt hjt
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hjt
    rfl
  have hsel : List.Forall₂ (fun it jt => XItem.par it = XItem.par jt ∧
      XItem.dedVar it = XItem.dedVar jt) Γ Γ'' :=
    hnar.imp fun _ _ hit => ⟨(XItem.par_narrows hit).symm, (XItem.dedVar_narrows hit).symm⟩
  refine ⟨fun q => ?_, fun p hp hp' => ?_⟩
  · have h1 : parLevel (xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo (ι := ι) xs μ) q
        = parLevel (Γ'' ++ xNorms ρ₀) q := by
      have h2 := parLevel_insert_substFo (Γ₁ := Γ'' ++ xNorms ρ₀)
        (Γ₂ := ([] : XSystem S α ι)) (Δ := ([] : XSystem S α ι)) (μ := μ) (xs := xs) (by simp) q
      simpa using h2
    have h3 : parLevel (Γ'' ++ xNorms (ι := ι) ρ₀) q = parLevel Γ'' q := by
      have h4 := parLevel_insert_block hNpar Γ'' [] q
      simpa using h4
    rw [h1, h3, parLevel_forall₂ (List.Forall₂.imp (fun _ _ hit => hit.1) hsel) q]
  · exact dedLevel_narrowing hnar hp

end Levels


/-! ## `lem:vnps` along a run

The composition. A recipe that the variables of `vnps` lie below stays one when the step's record is
applied to it: a variable of the new `vnps` comes from an old one, whose image the recipe's instance
contains, or whose arity bounds it — which is the thesis' "`⪯` étant un pré-ordre stable par
substitution", read at a single recipe on the right so that no set-level stability is needed. -/

section Run

variable [DecidableEq (Sigma α)]

/-- **One step of the induction of `cor:appl_relate` and `cor:appl_context`.** -/
theorem xPrec_xVnps_step {Γ Γ' : XSystem S α ι} {ρ : Subst S α α} {τ : S.Srt} {N : Term S α τ}
    (hlev : XLevelsOk Γ Γ') (hrec : XRecordOk Γ Γ' ρ)
    (hprec : XPrecOf Γ' (xVnps Γ') Term.idSubst (xVnps Γ) ρ)
    (hstart : ∀ Y ∈ xVnps Γ, Y ∈ N.varFinset ∨ dedLevel Γ Y < maxpar Γ N) :
    ∀ Y ∈ xVnps Γ', Y ∈ (N.subst ρ).varFinset ∨
      dedLevel Γ' Y < maxpar Γ' (N.subst ρ) := by
  have hNle : maxpar Γ N ≤ maxpar Γ' (N.subst ρ) := by
    have h1 : maxpar Γ N ≤ maxpar Γ (N.subst ρ) := maxpar_le_maxpar_subst hrec.1 N
    have h2 : maxpar Γ (N.subst ρ) = maxpar Γ' (N.subst ρ) :=
      Finset.sup_congr rfl fun q _ => (hlev.1 q).symm
    omega
  have hbound : maxparOf Γ' (xVnps Γ) ρ ≤ maxpar Γ' (N.subst ρ) := by
    refine Finset.sup_le fun Z hZ => ?_
    rcases hstart Z hZ with hin | hlt
    · rw [maxpar_subst]
      exact Finset.le_sup (f := fun q : Sigma α => maxpar Γ' (ρ q.1 q.2)) hin
    · have h3 := (hrec.2 Z (mem_xDed_of_mem_xVnps hZ)).1
      omega
  intro Y hY
  rcases hprec.2 Y (by rw [varsOf_idSubst]; exact hY) with hin | hlt
  · rw [varsOf, Finset.mem_biUnion] at hin
    obtain ⟨Z, hZ, hYZ⟩ := hin
    rcases hstart Z hZ with hZin | hZlt
    · exact Or.inl (mem_varFinset_subst_of_mem hZin hYZ)
    · refine Or.inr ?_
      have h4 : dedLevel Γ' Y ≤ maxar Γ' (ρ Z.1 Z.2) := dedLevel_le_maxar hYZ
      have h5 := (hrec.2 Z (mem_xDed_of_mem_xVnps hZ)).2
      omega
  · exact Or.inr (lt_of_lt_of_le hlt hbound)

/-- **What a phase with one rule excused carries about that rule**, beyond `prop:total_strat_regles`
in its excused form: `cor:appl_relate`'s second conclusion read at the excused recipe — everything
the system leaves unresolved is `⪯` it — together with the one thing `lem:ordering`'s occurs-check
needs, that a recipe which is a bare variable is a *parameter* and so no constraint's. Between them
they are exactly the input `exists_dedF_of_xVnps` turns into the restricted derivation the dispatch
inverts, and the arity bound they used to carry with them is the phase's own (`XPreData.arity`).

Nothing is asked where nothing is excused, which is why the three cases of `lem:comp_prio` that
publish no recipe can hand this over for free. -/
def XAwayOk (Γ : XSystem S α ι) (exc : Option ((ν : S.Srt) × Term S α ν)) : Prop :=
  ∀ q ∈ exc, (∀ Y ∈ xVnps Γ, Y ∈ q.2.varFinset ∨ dedLevel Γ Y < maxpar Γ q.2) ∧
    ∀ y : α q.1, q.2 = Term.var y → (⟨q.1, y⟩ : Sigma α) ∈ xPars Γ

/-- **And it travels by the step's record.** The first clause is `xPrec_xVnps_step`,
`cor:appl_relate`'s own induction; the second is the record leaving the parameters alone — so a
recipe that was a parameter still is, and one that was an application still is. -/
theorem xAwayOk_of_record {Γ Γ' : XSystem S α ι} {ρ : Subst S α α} (hlev : XLevelsOk Γ Γ')
    (hrec : XRecordOk Γ Γ' ρ) (hprec : XPrecOf Γ' (xVnps Γ') Term.idSubst (xVnps Γ) ρ)
    {exc : Option ((ν : S.Srt) × Term S α ν)} (h : XAwayOk Γ exc) :
    XAwayOk Γ' (exc.map fun q => ⟨q.1, (q.2).subst ρ⟩) := by
  rintro ⟨ν, M⟩ hq
  obtain ⟨⟨ν₀, M₀⟩, hq₀, heq⟩ := Option.mem_map.mp hq
  obtain ⟨rfl, hM⟩ := Sigma.mk.injEq .. ▸ heq
  obtain rfl : M = M₀.subst ρ := (eq_of_heq hM).symm
  obtain ⟨hstart, hpar⟩ := h _ hq₀
  refine ⟨xPrec_xVnps_step hlev hrec hprec hstart, fun y hy => ?_⟩
  -- a bare variable is a parameter, which the record fixes and the levels keep
  cases M₀ with
  | var z =>
    rw [Term.subst_var, hrec.1 _ (hpar z rfl)] at hy
    rw [Term.var.injEq] at hy
    subst hy
    refine (parLevel_pos_iff Γ' _).mp ?_
    rw [hlev.1]
    exact (parLevel_pos_iff Γ _).mpr (hpar z rfl)
  | app f hf Ns => exact absurd hy (by rw [Term.subst_app]; simp)

variable [Kinds S]

/-- A pre-resolution step keeps a system well formed. -/
theorem xSysWF_of_step {Γ Γ' : XSystem S α ι} (hwf : XSysWF Γ) (hstep : XStep Γ (some Γ')) :
    XSysWF Γ' := by
  cases hstep with
  | coalesce hne => exact xSysWF_coalesce hne hwf
  | imitate hf hpub Xs ts hXs hXsnd =>
    exact xSysWF_imitate hpub (fun i hc => hXs i (mem_xVars_of_mem_xIntro hc)) hXsnd hwf
  | project hf ts hrule hleg hX hcovt hunif hμ hsupp hxs hxsnd hxsfresh =>
    exact xSysWF_project hwf hleg hX (imgVars_of_unif hunif hcovt) hxsnd hxsfresh

/-- And stratified. -/
theorem xStrat_of_step {Γ Γ' : XSystem S α ι} (hwf : XSysWF Γ) (hstrat : XStrat Γ)
    (hstep : XStep Γ (some Γ')) : XStrat Γ' := by
  cases hstep with
  | @coalesce Γ₁ Γ₂ Γ₃ τ X₁ X₂ t hne =>
    have h1 : Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)
        = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.ded X₂ t :: Γ₃ := by simp
    have h2 : Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)
        = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃ := by simp
    rw [h2]
    exact xStrat_coalesce hne (List.mem_append_right _ (List.mem_cons_self ..))
      (h1 ▸ hwf) (h1 ▸ hstrat)
  | @imitate Γ₁ Γ₂ τ X f hf hpub Xs ts hXs hXsnd =>
    exact xStrat_imitate (fun i hc => hXs i (mem_xVars_of_mem_xIntro hc)) hwf hstrat
  | @project Γ₁ Γ₂ τ X t M f hf ts μ xs hrule hleg hX hcovt hunif =>
    exact xStrat_project hwf hstrat hrule hleg hX hunif

/-- **Well-formedness and stratification along a run of `Discard` steps.** -/
theorem xSysWF_of_discardStar {Γ Γ' : XSystem S α ι} (hwf : XSysWF Γ)
    (hrun : XDiscardStar Γ Γ') : XSysWF Γ' := by
  induction hrun with
  | refl => exact hwf
  | tail _ hstep ih =>
    cases hstep with
    | mk hded hN hprec => exact ih.discard hN

theorem xStrat_of_discardStar {Γ Γ' : XSystem S α ι} (hstrat : XStrat Γ)
    (hrun : XDiscardStar Γ Γ') : XStrat Γ' := by
  induction hrun with
  | refl => exact hstrat
  | tail _ hstep ih =>
    cases hstep with
    | mk hded hN hprec => exact ih.discard

/-- **And so does a `Discard` step**, which only turns a rule into an equation. -/
theorem xSysWF_of_prioStep {Γ Γ' : XSystem S α ι} (hwf : XSysWF Γ) (hstep : XPrioStep Γ Γ') :
    XSysWF Γ' := by
  cases hstep with
  | pre h => exact xSysWF_of_step hwf h
  | discard hded hN hprec => exact hwf.discard hN

theorem xStrat_of_prioStep {Γ Γ' : XSystem S α ι} (hwf : XSysWF Γ) (hstrat : XStrat Γ)
    (hstep : XPrioStep Γ Γ') : XStrat Γ' := by
  cases hstep with
  | pre h => exact xStrat_of_step hwf hstrat h
  | discard hded hN hprec => exact hstrat.discard

/-- **Well-formedness and stratification along a run of the four priority rules.** -/
theorem xSysWF_of_prioStar {Γ Γ' : XSystem S α ι} (hwf : XSysWF Γ) (hrun : XPrioStar Γ Γ') :
    XSysWF Γ' := by
  induction hrun with
  | refl => exact hwf
  | tail _ hstep ih => exact xSysWF_of_prioStep ih hstep

theorem xStrat_of_prioStar {Γ Γ' : XSystem S α ι} (hwf : XSysWF Γ) (hstrat : XStrat Γ)
    (hrun : XPrioStar Γ Γ') : XStrat Γ' := by
  induction hrun with
  | refl => exact hstrat
  | @tail Δ Θ hrun hstep ih =>
    exact xStrat_of_prioStep (xSysWF_of_prioStar hwf hrun) ih hstep

/-- **A run of pre-resolution rules is a run of priority rules**, so both invariants travel along it
for free. Proving them of the wider relation and reading them off here is what it costs to keep
`tab:proc_rules1`/4.2's split — by what a rule does to the answer — apart from the priority order,
which is about when a rule may fire; `Discard` sits on the main side of the first and the priority
side of the second. -/
theorem xSysWF_of_preStar {Γ Γ' : XSystem S α ι} (hwf : XSysWF Γ) (hrun : XPreStar Γ Γ') :
    XSysWF Γ' := xSysWF_of_prioStar hwf hrun.toPrioStar

theorem xStrat_of_preStar {Γ Γ' : XSystem S α ι} (hwf : XSysWF Γ) (hstrat : XStrat Γ)
    (hrun : XPreStar Γ Γ') : XStrat Γ' := xStrat_of_prioStar hwf hstrat hrun.toPrioStar

variable [Nonempty ι]

/-- **`lem:vnps` along a run of pre-resolution rules**: the variables the run leaves stay below the
recipe it started under, instantiated by what the run records. -/
theorem exists_xPrec_xVnps_of_preStar {Γ Γ' : XSystem S α ι} (hwf : XSysWF Γ) (hstrat : XStrat Γ)
    (hrun : XPreStar Γ Γ') {τ : S.Srt} {N : Term S α τ}
    (hstart : ∀ Y ∈ xVnps Γ, Y ∈ N.varFinset ∨ dedLevel Γ Y < maxpar Γ N) :
    ∃ θ : Subst S α α, ∀ Y ∈ xVnps Γ',
      Y ∈ (N.subst θ).varFinset ∨ dedLevel Γ' Y < maxpar Γ' (N.subst θ) := by
  induction hrun with
  | refl =>
    refine ⟨Term.idSubst, ?_⟩
    simpa using hstart
  | @tail Δ Θ hrun hstep ih =>
    obtain ⟨θ, hθ⟩ := ih
    obtain ⟨ρ, -, hlev, hrec, -, -, hprec, -⟩ :=
      exists_xPrecOf_xVnps_of_step (xSysWF_of_preStar hwf hrun)
      (xSysWF_of_step (xSysWF_of_preStar hwf hrun) hstep)
      (xStrat_of_preStar hwf hstrat hrun) hstep
    refine ⟨compSo θ ρ, ?_⟩
    have h1 := xPrec_xVnps_step hlev hrec hprec hθ
    intro Y hY
    have h2 : (N.subst θ).subst ρ = N.subst (compSo θ ρ) := Term.subst_subst N θ ρ
    rw [← h2]
    exact h1 Y hY

end Run

/-! ## `cor:appl_context`'s second conclusion

The run is handled; what is left is the system the `Context` step itself produces. Before the
unifier that system is still pre-resolved — the constraints the step inserts ask for the variable
holes of the decomposition, which are distinct and fresh for the system — so everything `vnps` can
hold comes from the unifier; and the two terms it unifies are the matched values, whose own
constraints `prop:inv_strat` puts below the recipes the step reuses, and the matched left-hand
sides, whose variables are the system's only through the fresh constraints, which the offered
recipe mentions. -/

section Holes

variable [Kinds S] [DecidableEq (Sigma α)] {τ₀ : S.Srt} {l : Term S α τ₀}

/-- A constraint the `Context` rules insert asks for a variable hole of the decomposition. -/
theorem exists_hole_of_mem_constraints (d : Decomp l) {Ys : (q : Sigma (Hole S α)) → α q.1}
    {υ : S.Srt} {Y : α υ} {u : Val S α ι υ} (h : XItem.ded Y u ∈ d.constraints (ι := ι) Ys) :
    ∃ qt : Term S α υ, (⟨υ, qt⟩ : Sigma (Hole S α)) ∈ d.ys ∧ Y = Ys ⟨υ, qt⟩ ∧
      u = fun _ => qt := by
  obtain ⟨q, hq, heq⟩ := List.mem_map.mp h
  obtain ⟨qτ, qt⟩ := q
  have heq' : XItem.ded (Ys ⟨qτ, qt⟩) (fun _ => qt : Val S α ι qτ) = XItem.ded Y u := heq
  simp only [XItem.ded.injEq] at heq'
  obtain ⟨rfl, h2, h3⟩ := heq'
  exact ⟨qt, hq, (eq_of_heq h2).symm, (eq_of_heq h3).symm⟩


end Holes

section Context

variable {μ : Subst S α α} {xs : List (Sigma α)} {τ₀ : S.Srt} {l : Term S α τ₀}
  {Γ₁ Γ₂ : XSystem S α ι}

/-- Records are not constraints. -/
theorem mem_ded_records_iff {Γ : XSystem S α ι} {υ : S.Srt} {Y : α υ} {u : Val S α ι υ} :
    XItem.ded Y u ∈ Γ ++ xRecordsFo xs μ ↔ XItem.ded Y u ∈ Γ := by
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h
    · exact h
    · obtain ⟨q, -, heq⟩ := List.mem_map.mp h
      exact absurd heq (by simp)
  · exact fun h => List.mem_append_left _ h

variable [DecidableEq (Sigma α)] [Nonempty ι]

/-- **In a pre-resolved system, one constraint asks for a given variable.** -/
theorem eq_of_covers_of_preResolved {Γ : XSystem S α ι} (hpre : XPreResolved Γ) {υ : S.Srt}
    {Y y : α υ} (hY : XItem.ded Y (fun _ => Term.var y) ∈ Γ) {Zτ : S.Srt} {Zv : α Zτ}
    {s : Val S α ι Zτ} (hZ : XItem.ded Zv s ∈ Γ) (hy : (⟨υ, y⟩ : Sigma α) ∈ Val.vars s) :
    (⟨υ, Y⟩ : Sigma α) = ⟨Zτ, Zv⟩ := by
  classical
  obtain ⟨z, hz⟩ := hpre.varRhs _ hZ
  subst hz
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
  rw [Term.varFinset_var, Finset.mem_coe, Finset.mem_singleton] at hi
  obtain ⟨rfl, h2⟩ := Sigma.ext_iff.mp hi
  obtain rfl : y = z := eq_of_heq h2
  by_contra hne
  have hne' : Y ≠ Zv := fun hc => hne (by rw [hc])
  have hmem : (⟨υ, fun _ => Term.var y⟩ : XVal S α ι) ∈ xNps Γ := Or.inr ⟨Y, Zv, hY, hZ, hne'⟩
  rw [xNps_eq_empty_of_preResolved hpre] at hmem
  exact absurd hmem (Set.notMem_empty _)

variable [Kinds S]

/-- **The system a `Context` step builds is pre-resolved before the unifier**: the constraints it
inserts ask for variables, distinct from one another and from what the system already asked for. -/
theorem xNps_context_eq_empty (d : Decomp l) {Ys : (q : Sigma (Hole S α)) → α q.1}
    {Δ : XSystem S α ι} (hpre : XPreResolved (Γ₁ ++ Γ₂))
    (hblock : ∀ (υ : S.Srt) (Y : α υ) (u : Val S α ι υ), XItem.ded Y u ∈ Δ →
      XItem.ded Y u ∈ d.constraints (ι := ι) Ys)
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xValVars (Γ₁ ++ Γ₂)) :
    xNps (Γ₁ ++ Δ ++ Γ₂) = ∅ := by
  classical
  have hmid : ∀ (υ : S.Srt) (Y : α υ) (u : Val S α ι υ), XItem.ded Y u ∈ Γ₁ ++ Δ ++ Γ₂ →
      XItem.ded Y u ∈ d.constraints (ι := ι) Ys ∨ XItem.ded Y u ∈ Γ₁ ++ Γ₂ := by
    intro υ Y u hmem
    rcases List.mem_append.mp hmem with h | h
    · rcases List.mem_append.mp h with h' | h'
      · exact Or.inr (List.mem_append_left _ h')
      · exact Or.inl (hblock _ _ _ h')
    · exact Or.inr (List.mem_append_right _ h)
  -- a hole's variable is not one the system's values mention
  have hmixed : ∀ (υ : S.Srt) (Y Z : α υ) (u : Val S α ι υ),
      XItem.ded Y u ∈ d.constraints (ι := ι) Ys → XItem.ded Z u ∈ Γ₁ ++ Γ₂ → False := by
    intro υ Y Z u hfr hold
    obtain ⟨qt, hqt, -, rfl⟩ := exists_hole_of_mem_constraints d hfr
    obtain ⟨y, hy⟩ := d.exists_var_of_mem (List.mem_append_left _ hqt)
    have hy' : qt = Term.var y := hy
    refine hqfresh ⟨υ, qt⟩ ?_ ⟨υ, y⟩ ?_ ?_
    · rw [Decomp.pars]
      exact List.mem_append_left _ (List.mem_append_right _ hqt)
    · change (⟨υ, y⟩ : Sigma α) ∈ qt.varFinset
      rw [hy', Term.varFinset_var]
      exact Finset.mem_singleton_self _
    · refine Set.mem_biUnion hold (Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, ?_⟩)
      change (⟨υ, y⟩ : Sigma α) ∈ ↑qt.varFinset
      rw [hy', Term.varFinset_var]
      exact Finset.mem_coe.mpr (Finset.mem_singleton_self _)
  refine Set.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
  obtain ⟨υ, u⟩ := p
  rcases hp with ⟨Y, hmem, hvar⟩ | ⟨Y, Z, hY, hZ, hYZ⟩
  · rcases hmid _ _ _ hmem with hfr | hold
    · obtain ⟨qt, hqt, -, hu⟩ := exists_hole_of_mem_constraints d hfr
      obtain ⟨y, hy⟩ := d.exists_var_of_mem (List.mem_append_left _ hqt)
      have hy' : qt = Term.var y := hy
      refine hvar y ?_
      rw [hu, hy']
    · obtain ⟨y, hy⟩ := hpre.varRhs _ hold
      exact hvar y hy
  · rcases hmid _ _ _ hY with hfrY | holdY
    · rcases hmid _ _ _ hZ with hfrZ | holdZ
      · -- two fresh constraints asking for the same value: the same hole
        obtain ⟨qt, hqt, hYq, hu⟩ := exists_hole_of_mem_constraints d hfrY
        obtain ⟨qt', hqt', hZq, hu'⟩ := exists_hole_of_mem_constraints d hfrZ
        refine hYZ ?_
        have hqq : qt = qt' := congrFun (hu.symm.trans hu') (Classical.arbitrary ι)
        rw [hYq, hZq, hqq]
      · exact absurd (hmixed _ _ _ _ hfrY holdZ) not_false
    · rcases hmid _ _ _ hZ with hfrZ | holdZ
      · exact absurd (hmixed _ _ _ _ hfrZ holdY) not_false
      · have hmem' : (⟨υ, u⟩ : XVal S α ι) ∈ xNps (Γ₁ ++ Γ₂) := Or.inr ⟨Y, Z, holdY, holdZ, hYZ⟩
        rw [xNps_eq_empty_of_preResolved hpre] at hmem'
        exact absurd hmem' (Set.notMem_empty _)

/-- **`cor:appl_context`'s second conclusion, for the system the `Context` step itself builds**:
every variable a further pre-resolution step could touch lies below the recipe the step offers. -/
theorem xPrec_xVnps_context (d : Decomp l) {Ys : (q : Sigma (Hole S α)) → α q.1}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {rcp rcp' : Subst S (Hole S α) α}
    {Δ : XSystem S α ι} (hpre : XPreResolved (Γ₁ ++ Γ₂)) (hstrat : XStrat (Γ₁ ++ Γ₂))
    (hblock : ∀ (υ : S.Srt) (Y : α υ) (u : Val S α ι υ), XItem.ded Y u ∈ Δ →
      XItem.ded Y u ∈ d.constraints (ι := ι) Ys)
    (hΔpar : ∀ jt ∈ Δ, XItem.par jt = none)
    (hΔfresh : ∀ jt ∈ Δ, ∀ p : Sigma α, XItem.dedVar jt = some p → p ∉ xDed (Γ₁ ++ Γ₂))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = Term.var (Ys q))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hμvars : ∀ p ∈ xs, ∀ r ∈ (μ p.1 p.2).varFinset,
      ∃ q ∈ d.ls, r ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xValVars (Γ₁ ++ Γ₂)) :
    ∀ Y ∈ xVnps (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂) ++ xRecordsFo xs μ),
      Y ∈ (d.ctx.subst rcp').varFinset ∨
        dedLevel (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂) ++ xRecordsFo xs μ) Y
          < maxpar (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂) ++ xRecordsFo xs μ) (d.ctx.subst rcp') := by
  classical
  have hempty : xNps (Γ₁ ++ Δ ++ Γ₂) = ∅ := xNps_context_eq_empty d hpre hblock hqfresh
  -- a fresh constraint's variable is one the offered recipe mentions
  have hfreshvar : ∀ (υ : S.Srt) (Y : α υ) (u : Val S α ι υ), XItem.ded Y u ∈ Δ →
      (⟨υ, Y⟩ : Sigma α) ∈ (d.ctx.subst rcp').varFinset := by
    intro υ Y u hu
    obtain ⟨qt, hqt, hYq, -⟩ := exists_hole_of_mem_constraints d (hblock _ _ _ hu)
    have hhole : HoleIn (⟨υ, qt⟩ : Sigma (Hole S α)) d.ctx :=
      d.holeIn_of_mem_pars (by
        rw [Decomp.pars]
        exact List.mem_append_left _ (List.mem_append_right _ hqt))
    have hrcp : rcp' υ qt = Term.var (Ys ⟨υ, qt⟩) := by
      rw [hsame ⟨υ, qt⟩ (List.mem_append_right _ hqt),
        hfresh ⟨υ, qt⟩ (List.mem_append_left _ hqt)]
    have h1 := varFinset_subset_of_holeIn (rc := rcp') hhole
    rw [hrcp, Term.varFinset_var] at h1
    rw [hYq]
    exact h1 (Finset.mem_singleton_self _)
  -- the levels of the new system are those of the old
  have hdedlev : ∀ p ∈ xDed (Γ₁ ++ Γ₂),
      dedLevel (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂) ++ xRecordsFo xs μ) p = dedLevel (Γ₁ ++ Γ₂) p :=
    fun p hp => dedLevel_insert_substFo hΔpar hΔfresh hp
  have hmaxeq : ∀ {υ : S.Srt} (N : Term S α υ),
      maxpar (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂) ++ xRecordsFo xs μ) N = maxpar (Γ₁ ++ Γ₂) N :=
    fun N => maxpar_insert_substFo hΔpar N
  intro Y hY
  -- the constraint is an old one or one of the fresh ones, with its values substituted
  obtain ⟨v, hv, hcase⟩ := mem_xVnps.mp hY
  have hv' : XItem.ded Y.2 v ∈ xSubstFo μ (Γ₁ ++ Δ ++ Γ₂) := mem_ded_records_iff.mp hv
  have hvnps : XVnpsAt (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂)) Y := by
    refine ⟨v, hv', ?_⟩
    have hnpseq : xNps (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂) ++ xRecordsFo xs μ)
        ⊆ xNps (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂)) :=
      xNps_mono_ded fun υ Z u hu => mem_ded_records_iff.mp hu
    rcases hcase with hnp | ⟨x, hx, q, hq, hxq⟩
    · exact Or.inl (hnpseq hnp)
    · exact Or.inr ⟨x, hx, q, hnpseq hq, hxq⟩
  rcases xVnpsAt_substFo hsupp hvnps with hY' | ⟨y, hy, hycase⟩
  · -- the system before the unifier is pre-resolved, so this cannot happen
    obtain ⟨u, -, hcase'⟩ := hY'
    rcases hcase' with hnp | ⟨-, -, q, hq, -⟩
    · rw [hempty] at hnp
      exact absurd hnp (Set.notMem_empty _)
    · rw [hempty] at hq
      exact absurd hq (Set.notMem_empty _)
  · -- so the variable its constraint asks for is one the unifier touches
    obtain ⟨q, hq, hyq⟩ : ∃ q ∈ d.ls, (⟨Y.1, y⟩ : Sigma α)
        ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset := by
      rcases hycase with hmem | ⟨r, hr, hmem⟩
      · exact hxs _ hmem
      · exact hμvars r hr _ hmem
    -- either its constraint is one of the fresh ones, or it is the system's own
    have hyold : XItem.ded Y.2 (fun _ => Term.var y) ∈ Γ₁ ++ Γ₂ ∨
        XItem.ded Y.2 (fun _ => Term.var y) ∈ Δ := by
      rcases List.mem_append.mp hy with hj | hj
      · rcases List.mem_append.mp hj with hj | hj
        · exact Or.inl (List.mem_append_left _ hj)
        · exact Or.inr hj
      · exact Or.inl (List.mem_append_right _ hj)
    rcases hyold with hyold | hyfr
    · -- an old constraint
      have hYded : Y ∈ xDed (Γ₁ ++ Γ₂) :=
        List.mem_map.mpr ⟨XItem.ded Y.2 (fun _ => Term.var y), hyold, rfl⟩
      have hqpars : q ∈ d.pars := by
        rw [Decomp.pars]
        exact List.mem_append_left _ (List.mem_append_left _ hq)
      have hhole : HoleIn q d.ctx := d.holeIn_of_mem_pars hqpars
      have hrcp : rcp' q.1 q.2 = rcp q.1 q.2 := hsame q (List.mem_append_left _ hq)
      rcases hyq with hyt | hyl
      · -- `y` is a variable of the matched value, and `prop:inv_strat` covers it below `rcp q`
        obtain ⟨Z, hZcov, hZdisj⟩ := (xRuleOk_of_xRule hstrat (hrules q hq)).2 _ hyt
        obtain ⟨jt, hjt, hjd, hjcov⟩ := hZcov
        obtain ⟨sZ, rfl⟩ := exists_val_of_dedVar hjd
        have hjcov' : (⟨Y.1, y⟩ : Sigma α) ∈ Val.vars sZ := hjcov
        have hYZ : Y = Z := eq_of_covers_of_preResolved hpre hyold hjt hjcov'
        rcases hZdisj with hin | hlt
        · refine Or.inl ?_
          have h1 := varFinset_subset_of_holeIn (rc := rcp') hhole
          rw [hrcp] at h1
          rw [hYZ]
          exact h1 hin
        · refine Or.inr ?_
          have h2 := maxpar_le_of_holeIn (Γ := Γ₁ ++ Γ₂) (rc := rcp') hhole
          rw [hrcp] at h2
          rw [hdedlev Y hYded, hmaxeq (d.ctx.subst rcp'), hYZ]
          omega
      · -- `y` is a variable of a matched left-hand side, which the system does not mention
        exfalso
        refine hqfresh q hqpars ⟨Y.1, y⟩ (Finset.mem_coe.mp hyl) ?_
        refine Set.mem_biUnion hyold (Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, ?_⟩)
        rw [Term.varFinset_var]
        exact Finset.mem_coe.mpr (Finset.mem_singleton_self _)
    · exact Or.inl (hfreshvar _ _ _ hyfr)

/-- **`cor:appl_context`'s second conclusion**: after a `Context` step and the run of pre-resolution
rules that follows it, every variable a further pre-resolution step could touch lies below the
recipe the step offered, instantiated by what the run recorded — the thesis' `vnps(Σ') ⪯ M₀σ'`. -/
theorem exists_xPrec_xVnps_of_context (d : Decomp l) {Ys : (q : Sigma (Hole S α)) → α q.1}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {rcp rcp' : Subst S (Hole S α) α}
    {Δ Γ' : XSystem S α ι} (hpre : XPreResolved (Γ₁ ++ Γ₂)) (hstrat : XStrat (Γ₁ ++ Γ₂))
    (hblock : ∀ (υ : S.Srt) (Y : α υ) (u : Val S α ι υ), XItem.ded Y u ∈ Δ →
      XItem.ded Y u ∈ d.constraints (ι := ι) Ys)
    (hΔpar : ∀ jt ∈ Δ, XItem.par jt = none)
    (hΔfresh : ∀ jt ∈ Δ, ∀ p : Sigma α, XItem.dedVar jt = some p → p ∉ xDed (Γ₁ ++ Γ₂))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = Term.var (Ys q))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hμvars : ∀ p ∈ xs, ∀ r ∈ (μ p.1 p.2).varFinset,
      ∃ q ∈ d.ls, r ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xValVars (Γ₁ ++ Γ₂))
    (hwf' : XSysWF (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂) ++ xRecordsFo xs μ))
    (hstrat' : XStrat (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂) ++ xRecordsFo xs μ))
    (hrun : XPreStar (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂) ++ xRecordsFo xs μ) Γ') :
    ∃ θ : Subst S α α, ∀ Y ∈ xVnps Γ',
      Y ∈ ((d.ctx.subst rcp').subst θ).varFinset ∨
        dedLevel Γ' Y < maxpar Γ' ((d.ctx.subst rcp').subst θ) :=
  exists_xPrec_xVnps_of_preStar hwf' hstrat' hrun
    (xPrec_xVnps_context d hpre hstrat hblock hΔpar hΔfresh hrules hsame hfresh hsupp hxs
      hμvars hqfresh)


end Context

/-! ## `cor:appl_narrowing`'s second conclusion

`Narrowing` is the third rule §4.3.5 reads this way, and the shortest: it inserts no block at all,
only replaces a term inside the values and records the unifier. So the constraints of the system it
produces are the old ones — the redex is an application, and a pre-resolved system's constraints ask
for variables, which no replacement reaches — and everything `vnps` can hold comes from the unifier,
whose support and images stay inside the redex and the rewrite rule's left-hand side. A variable of
the latter the system does not mention; one of the former is a variable of the value of any rule
whose value contains the redex, and `prop:inv_strat` on that rule puts its constraint below the
rule's recipe.
-/

section AfterNarrowing

variable [DecidableEq (Sigma α)] {μ : Subst S α α} {xs : List (Sigma α)}

/-- **What the unifier of a `Narrowing` step puts there is a subterm of one of the arguments the
step records.** -/
theorem valsIn_varImg_narrowing {ρ₀ : ElemRepl S α} {l : Term S α (S.resSort ρ₀.head)}
    (hl : ∀ y : α (S.resSort ρ₀.head), l ≠ Term.var y)
    (hunif : (Term.app ρ₀.head rfl ρ₀.args).subst μ = l.subst μ)
    (hxs : ∀ p ∈ xs, p ∈ (Term.app ρ₀.head rfl ρ₀.args).varFinset ∪ l.varFinset) :
    ValsIn (varImg μ xs) (valImg μ (xNormVals (xNorms (ι := ι) ρ₀))) := by
  rintro p ⟨⟨rτ, rx⟩, hr, rfl⟩ i
  -- the image is a subterm of the redex instantiated, and a strictly smaller term
  have hsub : (⟨rτ, μ rτ rx⟩ : (τ : S.Srt) × Term S α τ)
      ∈ ((Term.app ρ₀.head rfl ρ₀.args).subst μ).subterms ∧
      (μ rτ rx).size < ((Term.app ρ₀.head rfl ρ₀.args).subst μ).size := by
    rcases Finset.mem_union.mp (hxs ⟨rτ, rx⟩ hr) with hv | hv
    · exact ⟨mem_subterms_of_mem_varFinset hv, Term.size_subst_lt_of_mem hv⟩
    · cases l with
      | var y => exact absurd rfl (hl y)
      | app g hg ls =>
        refine ⟨?_, ?_⟩
        · rw [hunif]
          exact mem_subterms_of_mem_varFinset hv
        · rw [hunif]
          exact Term.size_subst_lt_of_mem hv
  -- so it is a subterm of one of the arguments
  have hsub1 : (⟨rτ, μ rτ rx⟩ : STerm S α) ∈
      (Term.app ρ₀.head rfl fun i => (ρ₀.args i).subst μ).subterms := by
    simpa only [Term.subst_app] using hsub.1
  rcases Set.mem_insert_iff.mp hsub1 with heq | hmem
  · exfalso
    rw [Sigma.mk.injEq] at heq
    obtain ⟨rfl, h2⟩ := heq
    have h3 := hsub.2
    rw [eq_of_heq h2, Term.subst_app] at h3
    omega
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmem
    refine ⟨⟨S.argSort ρ₀.head k, Val.isubst (diag μ) fun _ => ρ₀.args k⟩,
      mem_valImg (p := (⟨S.argSort ρ₀.head k, fun _ => ρ₀.args k⟩ : XVal S α ι))
        (List.mem_ofFn.mpr ⟨k, rfl⟩), i, ?_⟩
    dsimp only
    rw [isubst_diag_apply]
    exact hk

variable [Nonempty ι]

/-- **`cor:appl_narrowing`'s second conclusion, for the system the `Narrowing` step itself builds**:
every variable a further pre-resolution step could touch lies below the recipe of any rule whose
value contains the redex. -/
theorem xPrec_xVnps_narrowing {ρ₀ : ElemRepl S α} {Γ Γ'' : XSystem S α ι}
    {l : Term S α (S.resSort ρ₀.head)} {τ₀ : S.Srt} {M₀ : Term S α τ₀} {t₀ : Val S α ι τ₀}
    (hpre : XPreResolved Γ) (hstrat : XStrat Γ)
    (hnar : List.Forall₂ (XItem.Narrows ρ₀) Γ Γ'') (hrule₀ : XRule Γ M₀ t₀)
    (hredex : ∃ i : ι, (⟨S.resSort ρ₀.head, Term.app ρ₀.head rfl ρ₀.args⟩ :
      (υ : S.Srt) × Term S α υ) ∈ (t₀ i).subterms)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ (Term.app ρ₀.head rfl ρ₀.args).varFinset ∪ l.varFinset)
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ (Term.app ρ₀.head rfl ρ₀.args).varFinset ∪ l.varFinset)
    (hlfresh : ∀ p ∈ l.varFinset, p ∉ xValVars Γ) :
    ∀ Y ∈ xVnps (xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo xs μ),
      Y ∈ M₀.varFinset ∨
        dedLevel (xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo xs μ) Y
          < maxpar (xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo xs μ) M₀ := by
  classical
  -- the constraints of the narrowed system are the old ones: the redex is no variable
  have hdedeq : ∀ (υ : S.Srt) (Y : α υ) (u : Val S α ι υ),
      XItem.ded Y u ∈ Γ'' ++ xNorms ρ₀ → XItem.ded Y u ∈ Γ := by
    intro υ Y u hu
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨it, hit, hnarrow⟩ := exists_mem_of_forall₂_right hnar hu
      obtain ⟨t, rfl, hrep⟩ := hnarrow.ded_inv
      obtain ⟨x, hx⟩ := hpre.varRhs _ hit
      have hut : u = t := by
        funext i
        refine eq_of_synReplaces (hrep i) ?_
        have hti : t i = Term.var x := by rw [hx]
        rw [hti]
        simp only [Term.subterms_var, Set.mem_singleton_iff, Sigma.mk.injEq, not_and]
        rintro rfl h
        simp at h
      rw [hut]
      exact hit
    · obtain ⟨i, heq⟩ := List.mem_ofFn.mp hu
      exact absurd heq (by simp)
  have hempty : xNps (Γ'' ++ xNorms ρ₀) = ∅ :=
    Set.eq_empty_of_subset_empty ((xNps_mono_ded hdedeq).trans
      (le_of_eq (xNps_eq_empty_of_preResolved hpre)))
  have hlev : XLevelsOk Γ (xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo xs μ) :=
    xLevelsOk_narrowing hnar
  intro Y hY
  obtain ⟨v, hv, hcase⟩ := mem_xVnps.mp hY
  have hvnps : XVnpsAt (xSubstFo μ (Γ'' ++ xNorms ρ₀)) Y := by
    refine ⟨v, mem_ded_records_iff.mp hv, ?_⟩
    have hnpseq : xNps (xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo xs μ)
        ⊆ xNps (xSubstFo μ (Γ'' ++ xNorms ρ₀)) :=
      xNps_mono_ded fun υ Z u hu => mem_ded_records_iff.mp hu
    rcases hcase with hnp | ⟨x, hx, q, hq, hxq⟩
    · exact Or.inl (hnpseq hnp)
    · exact Or.inr ⟨x, hx, q, hnpseq hq, hxq⟩
  rcases xVnpsAt_substFo hsupp hvnps with hY' | ⟨y, hy, hycase⟩
  · -- before the unifier nothing is left unresolved, so this cannot happen
    obtain ⟨u, -, hcase'⟩ := hY'
    rcases hcase' with hnp | ⟨-, -, q, hq, -⟩
    · rw [hempty] at hnp
      exact absurd hnp (Set.notMem_empty _)
    · rw [hempty] at hq
      exact absurd hq (Set.notMem_empty _)
  · -- so its constraint asks for a variable the unifier touches
    have hyin : (⟨Y.1, y⟩ : Sigma α)
        ∈ (Term.app ρ₀.head rfl ρ₀.args).varFinset ∪ l.varFinset := by
      rcases hycase with hmem | ⟨r, hr, hmem⟩
      · exact hxs _ hmem
      · exact hμvars r hr _ hmem
    have hyold : XItem.ded Y.2 (fun _ => Term.var y) ∈ Γ := hdedeq _ _ _ hy
    rcases Finset.mem_union.mp hyin with hyt | hyl
    · -- a variable of the redex, hence of the value of the rule
      have hyval : (⟨Y.1, y⟩ : Sigma α) ∈ Val.vars t₀ := by
        obtain ⟨i, hi⟩ := hredex
        exact Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr
          (Term.varFinset_subset_of_mem_subterms hi hyt)⟩
      obtain ⟨Z, hZcov, hZdisj⟩ := (xRuleOk_of_xRule hstrat hrule₀).2 _ hyval
      obtain ⟨jt, hjt, hjd, hjcov⟩ := hZcov
      obtain ⟨sZ, rfl⟩ := exists_val_of_dedVar hjd
      have hjcov' : (⟨Y.1, y⟩ : Sigma α) ∈ Val.vars sZ := hjcov
      have hYZ : Y = Z := eq_of_covers_of_preResolved hpre hyold hjt hjcov'
      rcases hZdisj with hin | hlt
      · exact Or.inl (hYZ ▸ hin)
      · refine Or.inr ?_
        have hmaxeq : maxpar (xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo xs μ) M₀
            = maxpar Γ M₀ := Finset.sup_congr rfl fun q _ => hlev.1 q
        have hYded : Y ∈ xDed Γ :=
          List.mem_map.mpr ⟨XItem.ded Y.2 (fun _ => Term.var y), hyold, rfl⟩
        have h1 := hlev.le Y hYded
        rw [← hYZ] at hlt
        rw [hmaxeq]
        omega
    · -- a variable of the rewrite rule's left-hand side, which the system does not mention
      exfalso
      refine hlfresh ⟨Y.1, y⟩ (Finset.mem_coe.mp hyl) ?_
      refine Set.mem_biUnion hyold (Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, ?_⟩)
      rw [Term.varFinset_var]
      exact Finset.mem_coe.mpr (Finset.mem_singleton_self _)

variable [Kinds S]

/-- **`cor:appl_narrowing`'s second conclusion**: after a `Narrowing` step and the run of
pre-resolution rules that follows it, every variable a further step could touch lies below the
recipe of any rule whose value contained the redex, instantiated by what the run recorded. -/
theorem exists_xPrec_xVnps_of_narrowing {ρ₀ : ElemRepl S α} {Γ Γ'' Γ' : XSystem S α ι}
    {l : Term S α (S.resSort ρ₀.head)} {τ₀ : S.Srt} {M₀ : Term S α τ₀} {t₀ : Val S α ι τ₀}
    (hpre : XPreResolved Γ) (hstrat : XStrat Γ)
    (hnar : List.Forall₂ (XItem.Narrows ρ₀) Γ Γ'') (hrule₀ : XRule Γ M₀ t₀)
    (hredex : ∃ i : ι, (⟨S.resSort ρ₀.head, Term.app ρ₀.head rfl ρ₀.args⟩ :
      (υ : S.Srt) × Term S α υ) ∈ (t₀ i).subterms)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ (Term.app ρ₀.head rfl ρ₀.args).varFinset ∪ l.varFinset)
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ (Term.app ρ₀.head rfl ρ₀.args).varFinset ∪ l.varFinset)
    (hlfresh : ∀ p ∈ l.varFinset, p ∉ xValVars Γ)
    (hwf' : XSysWF (xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo xs μ))
    (hstrat' : XStrat (xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo xs μ))
    (hrun : XPreStar (xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo xs μ) Γ') :
    ∃ θ : Subst S α α, ∀ Y ∈ xVnps Γ',
      Y ∈ (M₀.subst θ).varFinset ∨ dedLevel Γ' Y < maxpar Γ' (M₀.subst θ) :=
  exists_xPrec_xVnps_of_preStar hwf' hstrat' hrun
    (xPrec_xVnps_narrowing hpre hstrat hnar hrule₀ hredex hsupp hxs hμvars hlfresh)

/-! ## `cor:appl_narrowing`'s first conclusion

`Narrowing` replaces the redex and records its arguments as normalised. The system it produces has
nothing not pre-resolved but what the unifier put there — the redex is an application, and a
pre-resolved system's constraints ask for variables, which no replacement reaches — and what the
unifier put there is a *strict* subterm of the redex instantiated, since a variable of either of the
two terms it unifies became something strictly smaller than they did. Strict subterms of the redex
are subterms of its arguments, which are exactly the terms the step records.
-/

/-- **`cor:appl_narrowing`'s first conclusion**: after a `Narrowing` step, nothing the system leaves
not pre-resolved is more than an instance of a subterm of the arguments it recorded — and the
pre-resolution rules that follow keep it so. -/
theorem xNps_of_narrowing {ρ₀ : ElemRepl S α} {Γ Γ'' Γ' : XSystem S α ι}
    {l : Term S α (S.resSort ρ₀.head)} (hpre : XPreResolved Γ)
    (hnar : List.Forall₂ (XItem.Narrows ρ₀) Γ Γ'')
    (hl : ∀ y : α (S.resSort ρ₀.head), l ≠ Term.var y)
    (hunif : (Term.app ρ₀.head rfl ρ₀.args).subst μ = l.subst μ)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ (Term.app ρ₀.head rfl ρ₀.args).varFinset ∪ l.varFinset)
    (hder : XPreStar (xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo xs μ) Γ') :
    ∃ μ' : Subst S α α, ValsIn (xNps Γ') (valImg μ' (xNormVals (xNorms (ι := ι) ρ₀))) := by
  -- the constraints of the narrowed system are the old ones, so before the unifier nothing is left
  have hdedeq : ∀ (υ : S.Srt) (Y : α υ) (u : Val S α ι υ),
      XItem.ded Y u ∈ Γ'' ++ xNorms ρ₀ → XItem.ded Y u ∈ Γ := by
    intro υ Y u hu
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨it, hit, hnarrow⟩ := exists_mem_of_forall₂_right hnar hu
      obtain ⟨t, rfl, hrep⟩ := hnarrow.ded_inv
      obtain ⟨x, hx⟩ := hpre.varRhs _ hit
      have hut : u = t := by
        funext j
        refine eq_of_synReplaces (hrep j) ?_
        have htj : t j = Term.var x := by rw [hx]
        rw [htj]
        simp only [Term.subterms_var, Set.mem_singleton_iff, Sigma.mk.injEq, not_and]
        rintro rfl h
        simp at h
      rw [hut]
      exact hit
    · obtain ⟨k, heq⟩ := List.mem_ofFn.mp hu
      exact absurd heq (by simp)
  have hbase : ValsIn (xNps (xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo xs μ))
      (valImg μ (xNormVals (xNorms (ι := ι) ρ₀))) := by
    have hrec : xNps (xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo xs μ)
        ⊆ xNps (xSubstFo μ (Γ'' ++ xNorms ρ₀)) := by
      refine xNps_mono_ded fun υ Y u hmem => ?_
      rcases List.mem_append.mp hmem with h | h
      · exact h
      · obtain ⟨q, -, hq⟩ := List.mem_map.mp h
        exact absurd hq (by simp)
    have hempty : xNps (Γ'' ++ xNorms ρ₀) = ∅ :=
      Set.eq_empty_of_subset_empty ((xNps_mono_ded hdedeq).trans
        (le_of_eq (xNps_eq_empty_of_preResolved hpre)))
    intro p hp i
    rcases (xNps_xSubstFo hsupp) (hrec hp) with hcase | hcase
    · obtain ⟨q, hq, rfl⟩ := hcase
      rw [hempty] at hq
      exact absurd hq (Set.notMem_empty _)
    · exact valsIn_varImg_narrowing hl hunif hxs _ hcase i
  induction hder with
  | refl => exact ⟨μ, hbase⟩
  | tail _ hstep ih =>
    obtain ⟨μ', hin⟩ := ih
    obtain ⟨μ'', hin'⟩ := xNps_of_pre hstep
    refine ⟨compSo μ' μ'', ?_⟩
    rw [← valImg_comp]
    exact hin'.trans (hin.subst μ'')

end AfterNarrowing

/-! ## Standard derivations, read as phases

The thesis' standard derivations are those respecting §4.4's priority order, whose point (1)
says a rule fires only on a system saturated by the rules above it. For everything §4.3.5 and §4.4
ask of standardness that comes to one thing: a main rule is applied to a *pre-resolved* system, and
the run of pre-resolution rules that follows it goes on until the system is pre-resolved again. That
is the reading here. The order in full — `Coalesce > Project > Fail`, `Fail > Discard`, and the
stopping condition — belongs with §4.5's termination, which is the only place that needs it.

`Procedure/Resolved.lean`'s `xPreResolved_iff` is what ties the two readings together: a well-formed
system is pre-resolved exactly when no pre-resolution rule applies to it. -/

section Standard

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α}

/-- **A standard derivation, phase by phase.** -/
inductive XStdStar (R : Rules S α) : XSystem S α ι → XSystem S α ι → Prop
  | /-- The priority rules run **before** the first main rule too: the order puts them above it, so
    a derivation opens with them, and from an *initial* — hence pre-resolved — system that is a run
    of `Discard` alone (`procedure.tex:5913`). The reflexive case is the empty run. -/
    start {Γ Λ : XSystem S α ι} (hdisc : XDiscardStar Γ Λ) : XStdStar R Γ Λ
  | /-- One phase: a main rule on a pre-resolved system, then the priority rules to the end — the
    pre-resolution rules to saturation and then `Discard`, which is the order the thesis runs them
    in and the one `cor:appl_relate` to `cor:appl_narrowing` are stated for. -/
    phase {Γ Δ Θ Λ₁ Λ : XSystem S α ι} (h : XStdStar R Γ Δ) (hpre : XPreResolved Δ)
      (hstep : XMainStep R Δ Θ) (hrun : XPreStar Θ Λ₁) (hres : XPreResolved Λ₁)
      (hdisc : XDiscardStar Λ₁ Λ) : XStdStar R Γ Λ

/-- **The empty derivation**, which is the opening run taken to be of length zero. -/
theorem XStdStar.refl (Γ : XSystem S α ι) : XStdStar R Γ Γ := .start (.refl Γ)

/-- **And a `Discard` run extends the one a derivation ends with**, whether that is the opening run
or the one closing its last phase. -/
theorem XStdStar.tailDiscard {Γ Δ Θ : XSystem S α ι} (h : XStdStar R Γ Δ)
    (hd : XDiscardStar Δ Θ) : XStdStar R Γ Θ := by
  cases h with
  | start hdisc => exact .start (hdisc.trans hd)
  | phase h hpre hstep hrun hres hdisc => exact .phase h hpre hstep hrun hres (hdisc.trans hd)

/-- **A standard derivation no phase of which takes `Discard` as its main rule.** §4.5 asks this of
the derivations `lem:term_princ` is iterated along: `Discard` is a main rule of the procedure and
the one case of the lemma that is not about the measure at all, so the termination argument reads
the condition off the derivation rather than off a step. It is `XStdStar` with that one premise
added to each phase, and it is what the completeness construction delivers — none of the five rules
`lem:comp_prio` fires drops the number of environment rules, which `Discard` does
(`not_discardStep_of_xKnowSize_le`).

The condition is not a *restriction* on the derivations completeness builds: a phase that took
`Discard` would be a run of priority rules (`xPrioStar_of_discardPhase`), which the phase it sits in
already allows. -/
inductive XStdNoDisc (R : Rules S α) : XSystem S α ι → XSystem S α ι → Prop
  | /-- The opening run of `Discard`, which is not a phase. -/
    start {Γ Λ : XSystem S α ι} (hdisc : XDiscardStar Γ Λ) : XStdNoDisc R Γ Λ
  | /-- One phase, whose main rule is not `Discard`. -/
    phase {Γ Δ Θ Λ₁ Λ : XSystem S α ι} (h : XStdNoDisc R Γ Δ) (hpre : XPreResolved Δ)
      (hstep : XMainStep R Δ Θ) (hnd : ¬ XDiscardStep Δ Θ) (hrun : XPreStar Θ Λ₁)
      (hres : XPreResolved Λ₁) (hdisc : XDiscardStar Λ₁ Λ) : XStdNoDisc R Γ Λ

/-- **It is a standard derivation.** -/
theorem XStdNoDisc.toStdStar {Γ Λ : XSystem S α ι} (h : XStdNoDisc R Γ Λ) : XStdStar R Γ Λ := by
  induction h with
  | start hdisc => exact .start hdisc
  | phase _ hpre hstep _ hrun hres hdisc ih => exact .phase ih hpre hstep hrun hres hdisc

/-- **The empty one.** -/
theorem XStdNoDisc.refl (Γ : XSystem S α ι) : XStdNoDisc R Γ Γ := .start (.refl Γ)

/-- **A `Discard` run extends the one it ends with.** -/
theorem XStdNoDisc.tailDiscard {Γ Δ Θ : XSystem S α ι} (h : XStdNoDisc R Γ Δ)
    (hd : XDiscardStar Δ Θ) : XStdNoDisc R Γ Θ := by
  cases h with
  | start hdisc => exact .start (hdisc.trans hd)
  | phase h hpre hstep hnd hrun hres hdisc =>
    exact .phase h hpre hstep hnd hrun hres (hdisc.trans hd)

/-- **And two compose**, as two standard derivations do. -/
theorem XStdNoDisc.trans {Γ Δ Θ : XSystem S α ι} (h : XStdNoDisc R Γ Δ)
    (h' : XStdNoDisc R Δ Θ) : XStdNoDisc R Γ Θ := by
  induction h' with
  | start hdisc => exact h.tailDiscard hdisc
  | phase _ hpre hstep hnd hrun hres hdisc ih => exact .phase ih hpre hstep hnd hrun hres hdisc

/-- A system such a derivation passes through: the end of a phase, or a point inside the run of the
one it is in. -/
inductive XStdReach (R : Rules S α) : XSystem S α ι → XSystem S α ι → Prop
  | phases {Γ Δ : XSystem S α ι} (h : XStdStar R Γ Δ) : XStdReach R Γ Δ
  | inside {Γ Δ Θ Λ : XSystem S α ι} (h : XStdStar R Γ Δ) (hpre : XPreResolved Δ)
      (hstep : XMainStep R Δ Θ) (hrun : XPreStar Θ Λ) : XStdReach R Γ Λ
  | /-- Or inside the `Discard` run that closes it. -/
    discarding {Γ Δ Θ Λ₁ Λ : XSystem S α ι} (h : XStdStar R Γ Δ) (hpre : XPreResolved Δ)
      (hstep : XMainStep R Δ Θ) (hrun : XPreStar Θ Λ₁) (hdisc : XDiscardStar Λ₁ Λ) :
      XStdReach R Γ Λ

/-- A standard derivation is a derivation. -/
theorem XStdStar.toTransStar {Γ Γ' : XSystem S α ι} (h : XStdStar R Γ Γ') :
    XTransStar R Γ Γ' := by
  induction h with
  | start hdisc => exact hdisc.toTransStar
  | phase _ hpre hstep hrun hres hdisc ih =>
    exact ((ih.tail (.main hstep)).trans hrun.toTransStar).trans hdisc.toTransStar

/-- And so is a point inside one. -/
theorem XStdReach.toTransStar {Γ Γ' : XSystem S α ι} (h : XStdReach R Γ Γ') :
    XTransStar R Γ Γ' := by
  cases h with
  | phases h => exact h.toTransStar
  | inside h hpre hstep hrun =>
    exact ((h.toTransStar).tail (.main hstep)).trans hrun.toTransStar
  | discarding h hpre hstep hrun hdisc =>
    exact (((h.toTransStar).tail (.main hstep)).trans hrun.toTransStar).trans hdisc.toTransStar

end Standard

end Procedure
