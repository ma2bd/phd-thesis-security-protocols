import Procedure.Decomp
import Mathlib.Data.List.Permutation

/-!
# A rule has finitely many decompositions

§4.5's measure counts, among other things, the equations a `Context` rule could record, and the
thesis' proof that there are finitely many of them rests on a fact it asserts in passing: "dans le
cas où `𝓡` --- et par conséquent le nombre de décompositions de règles dans `𝓡` --- est fini"
(procedure.tex:1700–1704). Nothing in §4.1 to §4.4 needed it, so it was never proved here. This
file proves it.

The argument is two steps, and the first carries the content.

**The contexts over a term are finitely many.** A decomposition's `ctx` is a term over *holes that
are the terms they stand for* (finding 16), and the one condition that ties it to `l` is that
reading every hole as its term gives `l` back. So a context over `l` is `l` with some occurrences
of subterms abstracted, and the induction on `l` is immediate: over a variable the only context is
the bare hole, and over `f(u₁,…,uₙ)` a context is either the bare hole or `f` applied to contexts
over the `uᵢ`. That is `ctxsOver_finite`, and it is where the thesis' "finitely many
decompositions" really lives — the bound is `2^|pos(l)|`.

**And the three lists are determined by the context, up to order.** The fields `lsApp`, `ysVar` and
`zsVar` pin them down: `ls` holds the holes that are not variables, and every non-variable hole is
in it, since `ys` and `zs` hold variables only; a variable hole is in `ys` exactly when it occurs
in one of the `lᵢ`, and in `zs` exactly when it does not. With `nodup` and `mem_pars` that leaves
finitely many triples per context — the permutations of one finite set, split in three.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type}

/-! ## The contexts over a term -/

section Ctxs

/-- **The contexts over `l`**: the terms over holes that give `l` back when every hole is read as
the term it stands for. A decomposition's `ctx` is one of these (`Decomp.inst`). -/
def ctxsOver {τ : S.Srt} (l : Term S α τ) : Set (Term S (Hole S α) τ) :=
  {c | c.subst (fun _ m => m) = l}

/-- The bare hole is a context over any term. -/
theorem var_mem_ctxsOver {τ : S.Srt} (l : Term S α τ) :
    (Term.var l : Term S (Hole S α) τ) ∈ ctxsOver l := Term.subst_var _ _

/-- **And there are finitely many of them**, which is the thesis' "le nombre de décompositions de
règles dans `𝓡` est fini" at its root: over a variable the only context is the bare hole, and over
an application it is the bare hole or the symbol applied to contexts over the arguments. -/
theorem ctxsOver_finite {τ : S.Srt} (l : Term S α τ) : (ctxsOver l).Finite := by
  induction l with
  | var x =>
    refine Set.Finite.subset (Set.finite_singleton (Term.var (Term.var x))) ?_
    intro c hc
    cases c with
    | var m =>
      rw [ctxsOver, Set.mem_ofPred_eq, Term.subst_var] at hc
      exact congrArg Term.var hc
    | app g hg cs =>
      rw [ctxsOver, Set.mem_ofPred_eq, Term.subst_app] at hc
      exact absurd hc (by simp)
  | @app τ' f hf us ih =>
    refine Set.Finite.subset (Set.Finite.union
      (Set.finite_singleton (Term.var (Term.app f hf us)))
      (Set.Finite.image (fun cs => Term.app f hf cs)
        (Set.Finite.pi fun i => ih i))) ?_
    intro c hc
    cases c with
    | var m =>
      rw [ctxsOver, Set.mem_ofPred_eq, Term.subst_var] at hc
      exact Or.inl (congrArg Term.var hc)
    | app g hg cs =>
      rw [ctxsOver, Set.mem_ofPred_eq, Term.subst_app] at hc
      -- the head is the term's, and the arguments are contexts over its arguments
      obtain ⟨rfl, hcs⟩ : g = f ∧
          HEq (fun i => (cs i).subst fun _ m => m) us := by simpa using hc
      obtain rfl : (fun i => (cs i).subst fun _ m => m) = us := eq_of_heq hcs
      exact Or.inr ⟨cs, fun i _ => rfl, by rw [Subsingleton.elim hg hf]⟩

end Ctxs

/-! ## Substituting carries the subterms along -/

section Subterms

/-- **A subterm substituted is a subterm of the substituted term.** `Bounds.subterms_subst` is the
other inclusion — where a subterm of `tσ` can come from; this is the one `Qadd`'s bound needs: the
value `σ` puts at a variable of `lᵢ` is a subterm of `lᵢσ`, which the clause has made the value of a
rule of `Φ`. -/
theorem mem_subterms_subst_of_mem (σ : Subst S α α) :
    ∀ {τ : S.Srt} {t : Term S α τ} {q : (υ : S.Srt) × Term S α υ}, q ∈ t.subterms →
      (⟨q.1, q.2.subst σ⟩ : (υ : S.Srt) × Term S α υ) ∈ (t.subst σ).subterms := by
  intro τ t
  induction t with
  | var x =>
    intro q hq
    rw [Term.subterms_var, Set.mem_singleton_iff] at hq
    subst hq
    exact Term.self_mem_subterms _
  | app f hf ts ih =>
    intro q hq
    rw [Term.subterms_app] at hq
    rcases hq with hq | hq
    · subst hq
      rw [Term.subst_app]
      exact Term.self_mem_subterms _
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hq
      rw [Term.subst_app, Term.subterms_app]
      exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, ih i hi⟩)

/-- **And so is the value put at one of a term's variables.** -/
theorem mem_subterms_subst_of_mem_varFinset [DecidableEq (Sigma α)] (σ : Subst S α α)
    {τ υ : S.Srt} {t : Term S α τ} {y : α υ} (hy : (⟨υ, y⟩ : Sigma α) ∈ t.varFinset) :
    (⟨υ, σ υ y⟩ : (ν : S.Srt) × Term S α ν) ∈ (t.subst σ).subterms :=
  mem_subterms_subst_of_mem σ (Term.var_mem_subterms hy)

end Subterms

/-- **For a first-order term, a hole is a variable occurrence.** `substsFrom` is stated over an
arbitrary variable type so that it serves both the contexts and the terms; read at the terms, its
hole condition is this. -/
theorem holeIn_of_mem_varFinset [DecidableEq (Sigma α)] {τ : S.Srt} {t : Term S α τ}
    {p : Sigma α} (hp : p ∈ t.varFinset) : HoleIn p t := by
  obtain ⟨q, hq, hpq⟩ := exists_holeIn_of_mem_varFinset (θ := Term.idSubst) t
    (by rwa [Term.subst_id])
  rw [Term.idSubst, Term.varFinset_var, Finset.mem_singleton] at hpq
  exact hpq ▸ hq

/-- **And conversely.** -/
theorem mem_varFinset_of_holeIn [DecidableEq (Sigma α)] {τ : S.Srt} {t : Term S α τ}
    {p : Sigma α} (hp : HoleIn p t) : p ∈ t.varFinset := by
  have h := mem_varFinset_subst_of_holeIn (θ := Term.idSubst) hp
    (p := p) (by rw [Term.idSubst, Term.varFinset_var]; exact Finset.mem_singleton_self _)
  rwa [Term.subst_id] at h

/-! ## Filling a term's holes from a finite set -/

section Fills

variable {β : S.Srt → Type}

/-- **The instances of `t` whose values at the holes come from `C`.** Read at `β = Hole S α` this is
"the recipes `D[M₁,…,Mₙ]` with each `Mᵢ` drawn from `C`", which is how `Qadd`'s clauses build the
recipe for a rule's left-hand side; read at `β = α` it is "the instances `rμ` with `μ` drawn from
`C`", which is how they reach its right-hand side. Both are needed, and both are finite as soon as
`C` is — which is the combinatorial content of the thesis' bound on `Qadd(Σ)`. -/
def substsFrom {τ : S.Srt} (t : Term S β τ) (C : Set ((υ : S.Srt) × Term S α υ)) :
    Set (Term S α τ) :=
  {u | ∃ σ : Subst S β α,
    (∀ q : Sigma β, HoleIn q t → (⟨q.1, σ q.1 q.2⟩ : (υ : S.Srt) × Term S α υ) ∈ C) ∧
    u = t.subst σ}

/-- **And there are finitely many of them**: at a hole the instance is one of `C`'s own terms, and
at an application it is the symbol applied to instances of the arguments. -/
theorem substsFrom_finite {C : Set ((υ : S.Srt) × Term S α υ)} (hC : C.Finite) :
    ∀ {τ : S.Srt} (t : Term S β τ), (substsFrom (α := α) t C).Finite := by
  intro τ t
  induction t with
  | @var τ' x =>
    have hfin : {u : Term S α τ' | (⟨τ', u⟩ : (υ : S.Srt) × Term S α υ) ∈ C}.Finite := by
      refine Set.Finite.of_finite_image (f := fun u : Term S α τ' =>
        (⟨τ', u⟩ : (υ : S.Srt) × Term S α υ)) (hC.subset ?_) ?_
      · rintro q ⟨u, hu, rfl⟩
        exact hu
      · intro u _ u' _ h
        simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using h
    refine hfin.subset ?_
    rintro u ⟨σ, hσ, rfl⟩
    exact hσ ⟨τ', x⟩ ((holeIn_var x).mpr rfl)
  | @app τ' f hf ts ih =>
    refine Set.Finite.subset (Set.Finite.image (fun us => Term.app f hf us)
      (Set.Finite.pi fun i => ih i)) ?_
    rintro u ⟨σ, hσ, rfl⟩
    refine ⟨fun i => (ts i).subst σ, fun i _ => ⟨σ, fun q hq => hσ q ?_, rfl⟩, ?_⟩
    · exact (holeIn_app f hf ts).mpr ⟨i, hq⟩
    · rw [Term.subst_app]

end Fills

/-! ## The lists a decomposition carries -/

section Lists

/-- **Finitely many lists are repetition-free over a given list.** Each is a permutation of one of
its sublists (`List.subperm_of_subset`), and both of those are finitely many. This is what bounds
the three lists a decomposition carries once its context is fixed: `mem_pars` makes their
concatenation range over the holes of the context, and `nodup` keeps it repetition-free, so only
the order they are written in is left free. -/
theorem finite_nodup_subset {X : Type} (L : List X) :
    {m : List X | m.Nodup ∧ ∀ a ∈ m, a ∈ L}.Finite := by
  refine Set.Finite.subset (Set.Finite.biUnion L.sublists.finite_toSet
    fun s _ => s.permutations.finite_toSet) ?_
  rintro m ⟨hnd, hsub⟩
  obtain ⟨s, hperm, hsl⟩ := List.subperm_of_subset hnd hsub
  exact Set.mem_biUnion (List.mem_sublists.mpr hsl) (List.mem_permutations.mpr hperm.symm)

variable [Kinds S] [DecidableEq (Sigma α)] {τ₀ : S.Srt}

theorem Decomp.pars_eq {l : Term S α τ₀} (d : Decomp l) :
    d.pars = d.ls ++ d.ys ++ d.zs := rfl

/-- **A list a decomposition carries is repetition-free over the holes of its context.** -/
theorem Decomp.nodup_holeList {l : Term S α τ₀} (d : Decomp l)
    {m : List (Sigma (Hole S α))} (hm : m.Sublist d.pars) :
    m.Nodup ∧ ∀ q ∈ m, q ∈ holeList d.ctx :=
  ⟨hm.nodup d.nodup, fun _ hq => mem_holeList.mpr (d.holeIn_of_mem_pars (hm.subset hq))⟩

/-- **The `z̄`'s own variables.** A hole of `d.zs` holds a variable, so this is the set
`{z₁,…,z_q}` itself, written the way `Decomp.lsVars` writes `var(l₁,…,lₙ)`. -/
def Decomp.zsVars {l : Term S α τ₀} (d : Decomp l) : Set (Sigma α) :=
  ⋃ q ∈ d.zs, ↑(q.2).varFinset

/-- **`var(l) ⊆ var(l̄) ∪ {z̄}`.** Every variable of the decomposed term is a variable of one of the
`lᵢ` or one of the `z_j`; the `yⱼ` contribute nothing of their own, being variables of the `lᵢ`
already (`ysVar`). The reading of `l` off the holes is `varFinset_subst_holes`, applied at the
substitution that sends every hole to the term it stands for — which is `Decomp.inst`.

This is what `Qadd`'s `Context-2` clause needs of its `μ`: `μ` is the identity on the `z̄`, and on
`var(l̄)` it carries each variable into a subterm of the value of a rule of `Φ`, so `rμ` is built
from a finite set of terms whenever `var(r) ⊆ var(l)` — which subterm-convergence gives. -/
theorem Decomp.varFinset_subset_lsVars_union_zsVars {l : Term S α τ₀} (d : Decomp l) :
    (↑l.varFinset : Set (Sigma α)) ⊆ d.lsVars ∪ d.zsVars := by
  have h := varFinset_subst_holes (σ := fun _ m => m) (V := d.lsVars ∪ d.zsVars) (D := d.ctx)
    (allHoles_iff.mpr fun q hq => ?_)
  · rw [d.inst] at h
    exact h
  have hmem : q ∈ d.pars := d.mem_pars_of_holeIn hq
  rw [Decomp.pars_eq, List.mem_append, List.mem_append] at hmem
  rcases hmem with (hq' | hq') | hq'
  · exact fun p hp => Or.inl (Set.mem_biUnion hq' hp)
  · obtain ⟨p, hp, y, hy, hyp⟩ := d.ysVar q hq'
    refine fun r hr => Or.inl (Set.mem_biUnion hp ?_)
    rw [hy, Term.varFinset_var, Finset.coe_singleton, Set.mem_singleton_iff] at hr
    rw [hr]
    exact Finset.mem_coe.mpr hyp
  · exact fun p hp => Or.inr (Set.mem_biUnion hq' hp)

/-- **A rule has finitely many decompositions**, which is the fact §4.5 asserts in passing
(procedure.tex:1700–1704). The context is one of finitely many (`ctxsOver_finite`), the three lists
are repetition-free over its holes, and everything else the structure carries is a proposition — so
the data determines it. -/
theorem decomp_univ_finite (l : Term S α τ₀) : (Set.univ : Set (Decomp l)).Finite := by
  classical
  have himg : ((fun d : Decomp l => ((d.ctx, d.ls, d.ys, d.zs) :
      Term S (Hole S α) τ₀ × List (Sigma (Hole S α)) × List (Sigma (Hole S α)) ×
        List (Sigma (Hole S α)))) '' Set.univ).Finite := by
    refine Set.Finite.subset (Set.Finite.biUnion (ctxsOver_finite l) fun ctx _ =>
      (Set.finite_singleton ctx).prod ((finite_nodup_subset (holeList ctx)).prod
        ((finite_nodup_subset (holeList ctx)).prod
          (finite_nodup_subset (holeList ctx))))) ?_
    rintro p ⟨d, -, rfl⟩
    have h₁ : d.ls.Sublist d.pars := by
      rw [Decomp.pars_eq]
      exact (List.sublist_append_left _ _).trans (List.sublist_append_left _ _)
    have h₂ : d.ys.Sublist d.pars := by
      rw [Decomp.pars_eq]
      exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
    have h₃ : d.zs.Sublist d.pars := by
      rw [Decomp.pars_eq]
      exact List.sublist_append_right _ _
    exact Set.mem_biUnion (x := d.ctx) d.inst
      ⟨rfl, d.nodup_holeList h₁, d.nodup_holeList h₂, d.nodup_holeList h₃⟩
  refine Set.Finite.of_finite_image himg ?_
  intro d₁ _ d₂ _ h
  cases d₁
  cases d₂
  simp only [Prod.mk.injEq] at h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  subst h₁
  subst h₂
  subst h₃
  subst h₄
  rfl

/-- And so the decompositions of a term form a finite type. -/
instance Decomp.finite (l : Term S α τ₀) : Finite (Decomp l) :=
  Set.finite_univ_iff.mp (decomp_univ_finite l)

end Lists

end Procedure
