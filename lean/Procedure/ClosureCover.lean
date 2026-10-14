import Procedure.TermPrinc

/-!
# The branching covers at the closure

`exists_finite_cover_context₂` and its siblings count a rule's successors at a **finite** rule set,
because the branching datum names the rule — the rule with its decomposition and, at `Context-2`,
its second context. The derivations the criterion is about take their rules in `renClosureInj ℛ`,
every fresh copy of every rule of `ℛ`, which is not finite, and over it that datum ranges over
infinitely many rules. The thesis' "modulo renommage" is what absorbs the difference: the
equivalence the covers are stated at, `XRenEq (xResvdSet ℛ Z)`, reserves the witnesses and the
variables of **`ℛ`'s** rules and may move any other name, and a copy's fresh names are other names.

So the datum stays a rule of `ℛ` — the same finite set as before — and what a successor records
beside it is the invertible renaming `ρ'` carrying the rule onto the copy the step fired at, read
off the step's decomposition by `exists_decomp_ren_of_injOnVars`. Two successors at one datum then
differ in that renaming and in the fresh family the block binds, and the renaming carrying one onto
the other sends `ρ'₁x ↦ ρ'₂x` on the rule's variables and `Ys₁ ↦ Ys₂` on the block's, built by
`exists_renInv_of_injOn_fix` on the union of the two finite sets exactly as the covers at `ℛ`
build it on the second alone.

Two points need care. A copy's names are not reserved *because the target is*: a variable of one of
the `lᵢ` is either solved by the unifier and recorded, or left alone and then a variable of the
unified value of the item the step reused at the hole — either way a variable of the target
(`mem_xVars_target_of_unif`). The `z_j`'s names are another matter: the block replaces them by the
fresh recipe variables and they vanish from the target, so nothing says their copies are unreserved,
and the renaming between two successors cannot be asked to carry one copy's onto the other's. It
need not: the block does not depend on which holes stand for the `z_j`, only on the names bound at
them (`Decomp.block₂_eq_of_agree`).
-/

open Preliminaires Specification

namespace Procedure

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section RenVars

variable [DecidableEq (Sigma α)]

/-- **A variable of a term is, renamed, a variable of the renamed term.** -/
theorem mem_varFinset_subst_ren (ρ : Ren S α) {υ : S.Srt} {t : Term S α υ} {w : Sigma α}
    (hw : w ∈ t.varFinset) :
    (⟨w.1, ρ w.1 w.2⟩ : Sigma α) ∈ (t.subst ρ.toSubst).varFinset := by
  rw [Term.varFinset_subst]
  refine Finset.mem_biUnion.mpr ⟨w, hw, ?_⟩
  rw [Ren.toSubst_apply, Term.varFinset_var]
  exact Finset.mem_singleton_self _

/-- **And conversely**: a variable of a renamed term is a renamed variable of the term. -/
theorem exists_of_mem_varFinset_subst_ren (ρ : Ren S α) {υ : S.Srt} {t : Term S α υ}
    {p : Sigma α} (hp : p ∈ (t.subst ρ.toSubst).varFinset) :
    ∃ w ∈ t.varFinset, p = ⟨w.1, ρ w.1 w.2⟩ := by
  rw [Term.varFinset_subst] at hp
  obtain ⟨w, hw, hpw⟩ := Finset.mem_biUnion.mp hp
  rw [Ren.toSubst_apply, Term.varFinset_var, Finset.mem_singleton] at hpw
  exact ⟨w, hw, hpw⟩

end RenVars

/-- **A family indexed by holes, read at two equal holes.** Stated because the index is dependent,
which `congrArg` cannot take. -/
theorem ys_congr {Ys : (q : Sigma (Hole S α)) → α q.1} {τ : S.Srt} {m m' : Hole S α τ}
    (h : m = m') : Ys ⟨τ, m⟩ = Ys ⟨τ, m'⟩ := by
  cases h
  rfl

section Block

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **What the `Context-2` block depends on.** The constraints read the `yᵢ` holes and the names
bound at them, the normalisation conditions the `lᵢ` holes, and the equation the names bound at the
`z_j` holes and the two contexts with the holes filled by their recipes — never the `z_j` holes
themselves. So two decompositions, possibly of different terms, that agree on these give the same
block, which is what lets a renaming between two successors leave the `z_j`'s copies alone. -/
theorem Decomp.block₂_eq_of_agree {τ₀ : S.Srt} {l l' : Term S α τ₀} (d : Decomp l)
    (d' : Decomp l') {Ys Ys' : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α}
    {ctx' ctx'' : Term S (Hole S α) τ₀} (hls : d.ls = d'.ls) (hys : d.ys = d'.ys)
    (hYs : ∀ q ∈ d.ys, Ys q = Ys' q) (hbind : d.binders Ys = d'.binders Ys')
    (hctx : d.ctx.subst rcp = d'.ctx.subst rcp') (hctx' : ctx'.subst rcp = ctx''.subst rcp') :
    d.block₂ (ι := ι) Ys rcp ctx' = d'.block₂ Ys' rcp' ctx'' := by
  have hc : d.constraints (ι := ι) Ys = d'.constraints Ys' := by
    change d.ys.map _ = d'.ys.map _
    rw [← hys]
    exact List.map_congr_left fun q hq => by rw [hYs q hq]
  have hn : d.norms (ι := ι) = d'.norms := by
    change d.ls.map _ = d'.ls.map _
    rw [hls]
  change d.constraints Ys ++ d.norms ++
      [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (ctx'.subst rcp)]
    = d'.constraints Ys' ++ d'.norms ++
      [XItem.eqn (d'.binders Ys') (d'.ctx.subst rcp') (ctx''.subst rcp')]
  rw [hc, hn, hbind, hctx, hctx']

end Block

section Survive

variable [DecidableEq (Sigma α)]

/-- **A variable of a term the unifier equates with a value of the system survives into the
target.** If the unifier solves it, the target records it; if not, the unifier fixes it and it is a
variable of the unified value, which the unified item still carries. At a `Context` step the term is
one of the `lᵢ` and the value that of the item reused at its hole; this is what makes the step's
fresh copy of the rule unreserved once the target is, a reserved name being a variable of no
system. -/
theorem mem_xVars_target_of_unif {Θ : XSystem S α ι} {τ : S.Srt} {M : Term S α τ}
    {t : Val S α ι τ} {u : Term S α τ} {μ : Subst S α α} {xs : List (Sigma α)} (i : ι)
    (hmem : XItem.know M t ∈ Θ)
    (hunif : Val.isubst (diag μ) t = Val.isubst (diag μ) (fun _ => u))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2) {p : Sigma α}
    (hp : p ∈ u.varFinset) :
    p ∈ xVars (xSubstFo μ Θ ++ xRecordsFo xs μ) := by
  by_cases hpxs : p ∈ xs
  · -- solved: recorded
    refine mem_xVars_of_mem_xIntro
      (Set.mem_biUnion (x := XItem.solFo (ι := ι) p.2 (fun _ => μ p.1 p.2)) ?_ rfl)
    exact List.mem_append_right _ (List.mem_map.mpr ⟨p, hpxs, rfl⟩)
  · -- fixed: a variable of the unified value
    have hu : p ∈ ((Val.isubst (diag μ) (fun _ => u) : Val S α ι τ) i).varFinset := by
      change p ∈ (u.subst fun υ y => μ υ y).varFinset
      rw [Term.varFinset_subst]
      refine Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩
      rw [hsupp p hpxs, Term.varFinset_var]
      exact Finset.mem_singleton_self _
    rw [← hunif] at hu
    refine mem_xVars_of_mem_xValVars
      (Set.mem_biUnion (x := XItem.know M (Val.isubst (diag μ) t)) ?_ ?_)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨XItem.know M t, hmem, rfl⟩)
    · exact Set.mem_iUnion.mpr ⟨i, hu⟩

end Survive

section Context₂

variable [Kinds S] [DecidableEq (Sigma α)] [Finite ι] {R : Rules S α}
  {Z : (q : Sigma (Hole S α)) → α q.1}

/-- **`Context-2` branches finitely up to renaming at the closure.** The datum is the one the cover
at `ℛ` reads — the split, a rule of `ℛ` with a decomposition and a second context, the items reused
at the holes, and a list `xs₀` — and a successor records beside it the invertible renaming `ρ'` of
the rule onto the copy the step fired at, with the step's decomposition, context and list `xs`
read as `d₀.ren hinv`, `ctx'₀[holeRen ρ']` and `xs₀.map ρ'`. The renaming is the transport
`exists_decomp_ren_of_injOnVars` gives; the context pulls back along its inverse, and lands over the
rule's own right-hand side because the subterm property puts that side's variables among the
left-hand side's.

Two successors at one datum are carried onto each other by the renaming sending `ρ'₁x ↦ ρ'₂x` on the
variables of the `lᵢ` and `Ys₁ ↦ Ys₂` on the block's fresh family, extended to a bijection by
`exists_renInv_of_injOn_fix`. It fixes the system's variables and the reserved names because both
image sets are fresh — the `lᵢ`'s copies by `mem_xVars_target_of_unif` — and it leaves the `z_j`'s
copies alone, which `Decomp.block₂_eq_of_agree` allows. The two unifiers are conjugate rather than
equal, `μ₂ = rcRen ρ σ μ₁` by `Mgu.ren` and `Mgu.eq_of_suppIn`. -/
theorem exists_finite_cover_context₂_renClosureInj [∀ τ : S.Srt, Infinite (α τ)] (i₀ : ι)
    (hR : R.Finite) (hsubt : SubtermProperty R) (Γ : XSystem S α ι) :
    ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Δ, XContext₂Step (renClosureInj R) Γ Δ → XResvd R Z Δ →
        ∃ Δ₀ ∈ T, XRenEq (xResvdSet R Z) Δ Δ₀ := by
  classical
  suffices h : ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Δ, (XContext₂Step (renClosureInj R) Γ Δ ∧ XResvd R Z Δ) →
        ∃ Δ₀ ∈ T, XRenEq (xResvdSet R Z) Δ Δ₀ by
    obtain ⟨T, hT, hcov⟩ := h
    exact ⟨T, hT, fun Δ h₁ h₂ => hcov Δ ⟨h₁, h₂⟩⟩
  refine exists_finite_cover_of_data
    (D := {q : (XSystem S α ι × XSystem S α ι) × CtxData (S := S) (α := α) ×
        List (XItem S α ι) × List (Sigma α) |
      (Γ = q.1.1 ++ q.1.2) ∧
      (∃ r : Term S α q.2.1.1, (⟨q.2.1.1, q.2.1.2.1, r⟩ : Rule S α) ∈ R ∧
        q.2.1.2.2.2 ∈ ctxsOver r) ∧
      (q.2.2.1.length ≤ (q.2.1.2.2.1).ls.length ∧ ∀ it ∈ q.2.2.1, it ∈ Γ) ∧
      (q.2.2.2.Nodup ∧ ∀ p ∈ q.2.2.2, p ∈ xVars Γ ∪ ⋃ rule ∈ R,
        (↑(Rule.lhs rule).varFinset ∪ ↑(Rule.rhs rule).varFinset : Set (Sigma α)))})
    ?_
    (P := fun Δ q => ∃ (ρ' σ' : Ren S α) (hinv : RenInv ρ' σ')
      (Ys : (q' : Sigma (Hole S α)) → α q'.1) (rcp : Subst S (Hole S α) α)
      (tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ) (μ : Subst S α α),
      Γ = q.1.1 ++ q.1.2 ∧
      (∀ q' ∈ (q.2.1.2.2.1).ls, ∀ p ∈ (q'.2).varFinset,
        (⟨p.1, ρ' p.1 p.2⟩ : Sigma α) ∉ xVars Γ ∧
          (⟨p.1, ρ' p.1 p.2⟩ : Sigma α) ∉ xResvdSet R Z) ∧
      (∀ p ∈ q.2.2.2, (p ∉ (q.2.1.2.1).varFinset ∧ p ∈ xVars Γ ∧ ρ' p.1 p.2 = p.2) ∨
        ∃ q' ∈ (q.2.1.2.2.1).ls, p ∈ (q'.2).varFinset) ∧
      List.Forall₂ (fun q' it => it = XItem.know (rcp q'.1 q'.2) (tv q'.1 q'.2))
        ((q.2.1.2.2.1).ren hinv).ls q.2.2.1 ∧
      (∀ q' ∈ ((q.2.1.2.2.1).ren hinv).ls, XItem.know (rcp q'.1 q'.2) (tv q'.1 q'.2) ∈ Γ) ∧
      (∀ q' ∈ ((q.2.1.2.2.1).ren hinv).ys ++ ((q.2.1.2.2.1).ren hinv).zs,
        rcp q'.1 q'.2 = Term.var (Ys q')) ∧
      (∀ q' ∈ ((q.2.1.2.2.1).ren hinv).ys ++ ((q.2.1.2.2.1).ren hinv).zs,
        (⟨q'.1, Ys q'⟩ : Sigma α) ∉ xVars Γ) ∧
      (∀ q' ∈ ((q.2.1.2.2.1).ren hinv).ys ++ ((q.2.1.2.2.1).ren hinv).zs,
        (⟨q'.1, Ys q'⟩ : Sigma α) ∉ xResvdSet R Z) ∧
      (∀ q' ∈ ((q.2.1.2.2.1).ren hinv).ys ++ ((q.2.1.2.2.1).ren hinv).zs,
        ∀ q'' ∈ ((q.2.1.2.2.1).ren hinv).pars,
        (⟨q'.1, Ys q'⟩ : Sigma α) ∉ (↑(q''.2).varFinset : Set (Sigma α))) ∧
      (∀ q' ∈ ((q.2.1.2.2.1).ren hinv).ys ++ ((q.2.1.2.2.1).ren hinv).zs,
        ∀ q'' ∈ ((q.2.1.2.2.1).ren hinv).ys ++ ((q.2.1.2.2.1).ren hinv).zs,
        (⟨q'.1, Ys q'⟩ : Sigma α) = ⟨q''.1, Ys q''⟩ → q' = q'') ∧
      (∀ q' : Sigma (Hole S α), HoleIn q' (q.2.1.2.2.2) → q' ∈ (q.2.1.2.2.1).pars) ∧
      Mgu μ (((q.2.1.2.2.1).ren hinv).ls.map fun q' =>
        (⟨q'.1, tv q'.1 q'.2 i₀, q'.2⟩ : Rule S α)) ∧
      (∀ p : Sigma α, p ∉ q.2.2.2.map (fun p : Sigma α => (⟨p.1, ρ' p.1 p.2⟩ : Sigma α)) →
        μ p.1 p.2 = Term.var p.2) ∧
      (∀ p ∈ q.2.2.2.map (fun p : Sigma α => (⟨p.1, ρ' p.1 p.2⟩ : Sigma α)),
        ∀ w ∈ (μ p.1 p.2).varFinset,
          w ∉ q.2.2.2.map (fun p : Sigma α => (⟨p.1, ρ' p.1 p.2⟩ : Sigma α))) ∧
      Δ = xSubstFo μ (q.1.1 ++ ((q.2.1.2.2.1).ren hinv).block₂ Ys rcp
          ((q.2.1.2.2.2).subst (holeRen ρ').toSubst) ++ q.1.2) ++
        xRecordsFo (q.2.2.2.map fun p : Sigma α => (⟨p.1, ρ' p.1 p.2⟩ : Sigma α)) μ)
    ?_ ?_
  · -- the datum set is finite: it is the one the cover at `ℛ` reads
    have hvarsfin : (xVars Γ ∪ ⋃ rule ∈ R,
        (↑(Rule.lhs rule).varFinset ∪ ↑(Rule.rhs rule).varFinset : Set (Sigma α))).Finite :=
      (xVars_finite Γ).union (hR.biUnion fun rule _ =>
        (Rule.lhs rule).varFinset.finite_toSet.union (Rule.rhs rule).varFinset.finite_toSet)
    refine ((finite_ctxData hR).biUnion fun c _ =>
      (((finite_splits₂ Γ).prod ((finite_lists_of_finite Γ.finite_toSet
          (c.2.2.1).ls.length).prod (finite_nodup_lists hvarsfin))).image
        (fun p => (p.1, c, p.2.1, p.2.2)))).subset ?_
    rintro q ⟨hsplit, hc, ⟨hlen, hitems⟩, hxsnd, hxs⟩
    exact Set.mem_biUnion hc ⟨(q.1, q.2.2.1, q.2.2.2),
      ⟨hsplit, ⟨hlen, hitems⟩, hxsnd, hxs⟩, rfl⟩
  · -- every successor arises at such a datum
    rintro Δ ⟨hstep, hres⟩
    cases hstep with
    | @mk Γ₁ Γ₂ τ₀ l r hR' d hproper ctx' hpub' hinst' hvars' rcp tv Ys hrules hfresh μ xs
        hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars
        hmgu hμfix =>
      -- the rule is a fresh copy of a rule of `ℛ`; transport the decomposition back
      obtain ⟨l₀, r₀, θ, hR₀, hθ, hinj, rfl, rfl⟩ := mem_renClosureInj_iff.mp hR'
      obtain ⟨ρ', σ', hinv, d₀, hagree, hfix, hctx, hls, hys, hzs⟩ :=
        exists_decomp_ren_of_injOnVars hθ hinj d
      have hpars : d.pars = (d₀.ren hinv).pars := by
        change d.ls ++ d.ys ++ d.zs = (d₀.ren hinv).ls ++ (d₀.ren hinv).ys ++ (d₀.ren hinv).zs
        rw [hls, hys, hzs]
      have hl : l₀.subst θ = l₀.subst ρ'.toSubst :=
        Term.subst_congr fun p hp => (hagree p hp).symm
      -- the copy's variables are the holes', hence not the system's
      have hcopyΓ : ∀ p ∈ (l₀.subst θ).varFinset, p ∉ xVars (Γ₁ ++ Γ₂) := by
        intro p hp
        obtain ⟨q, hq, hpq⟩ := d.exists_mem_pars_of_mem_varFinset hp
        exact hqfresh q hq p hpq
      -- what the target carries is unreserved
      have hresΔ : ∀ p ∈ xVars (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++
          xRecordsFo xs μ), p ∉ xResvdSet R Z := by
        rintro p hp (⟨qz, hqz⟩ | ⟨rule, hrule, hp'⟩)
        · exact hres.zed qz (hqz ▸ hp)
        · exact hres.rules rule hrule _ hp' hp
      -- the variables of the copied `lᵢ` survive into the target
      have hΔ : ∀ q ∈ d.ls, ∀ p ∈ (q.2).varFinset,
          p ∈ xVars (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) := by
        intro q hq p hp
        refine mem_xVars_target_of_unif (M := rcp q.1 q.2) i₀ ?_ (hunif q hq) hsupp hp
        rcases List.mem_append.mp (hrules q hq) with h | h
        · exact List.mem_append_left _ (List.mem_append_left _ h)
        · exact List.mem_append_right _ h
      -- so do the recorded variables
      have hxsΔ : ∀ p ∈ xs,
          p ∈ xVars (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) := by
        intro p hp
        refine mem_xVars_of_mem_xIntro
          (Set.mem_biUnion (x := XItem.solFo (ι := ι) p.2 (fun _ => μ p.1 p.2)) ?_ rfl)
        exact List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
      -- the invented variables are the target's own, so the reservations miss them
      have hYsΔ : ∀ q' ∈ d.ys ++ d.zs, (⟨q'.1, Ys q'⟩ : Sigma α) ∉ xResvdSet R Z := by
        intro q' hq'
        refine hresΔ _ (mem_xVars_of_mem_xIntro ?_)
        rcases List.mem_append.mp hq' with hq'' | hq''
        · refine Set.mem_biUnion
            (x := XItem.substFo μ (XItem.ded (ι := ι) (Ys q') (fun _ => q'.2))) ?_ rfl
          refine List.mem_append_left _ (List.mem_map.mpr
            ⟨XItem.ded (Ys q') (fun _ => q'.2), ?_, rfl⟩)
          refine List.mem_append_left _ (List.mem_append_right _
            (List.mem_append_left _ (List.mem_append_left _ ?_)))
          exact List.mem_map.mpr ⟨q', hq'', rfl⟩
        · refine Set.mem_biUnion
            (x := XItem.substFo μ (XItem.eqn (ι := ι) (d.binders Ys) (d.ctx.subst rcp)
              (ctx'.subst rcp))) ?_ ?_
          · refine List.mem_append_left _ (List.mem_map.mpr
              ⟨XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (ctx'.subst rcp), ?_, rfl⟩)
            refine List.mem_append_left _ (List.mem_append_right _
              (List.mem_append_right _ ?_))
            exact List.mem_cons_self ..
          · exact List.mem_map.mpr ⟨q', hq'', rfl⟩
      -- the copies of the `lᵢ`'s variables: fresh for the system and unreserved
      have hcopy : ∀ q' ∈ d₀.ls, ∀ p ∈ (q'.2).varFinset,
          (⟨p.1, ρ' p.1 p.2⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂) ∧
            (⟨p.1, ρ' p.1 p.2⟩ : Sigma α) ∉ xResvdSet R Z := by
        intro q' hq' p hp
        have hmem : (⟨q'.1, holeRen ρ' q'.1 q'.2⟩ : Sigma (Hole S α)) ∈ d.ls := by
          rw [hls, Decomp.ren_ls]
          exact List.mem_map_of_mem hq'
        have hpv : (⟨p.1, ρ' p.1 p.2⟩ : Sigma α) ∈ (holeRen ρ' q'.1 q'.2).varFinset :=
          mem_varFinset_subst_ren ρ' hp
        exact ⟨hqfresh _ (List.mem_append_left _ (List.mem_append_left _ hmem)) _ hpv,
          hresΔ _ (hΔ _ hmem _ hpv)⟩
      -- the list `xs`, pulled back: the system's variables, untouched, and the `lᵢ`'s
      have hxs₀ : ∀ p ∈ xs.map (fun p : Sigma α => (⟨p.1, σ' p.1 p.2⟩ : Sigma α)),
          (p ∉ l₀.varFinset ∧ p ∈ xVars (Γ₁ ++ Γ₂) ∧ ρ' p.1 p.2 = p.2) ∨
            ∃ q' ∈ d₀.ls, p ∈ (q'.2).varFinset := by
        intro p hp
        obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.mp hp
        obtain ⟨q, hq, hq'⟩ := hxs p₁ hp₁
        rcases hq' with h | h
        · -- a variable of the system: a rule variable would be recorded, hence not reserved
          have hp₁Γ : p₁ ∈ xVars (Γ₁ ++ Γ₂) :=
            mem_xVars_of_mem_xValVars (Set.mem_biUnion (hrules q hq) h)
          have hnotl : p₁ ∉ l₀.varFinset := fun hc =>
            hres.rules _ hR₀ p₁ (Finset.mem_union_left _ hc) (hxsΔ p₁ hp₁)
          have hρ' : ρ' p₁.1 p₁.2 = p₁.2 := by
            refine hfix p₁ hnotl fun q₀ hq₀ y hy hc => hcopyΓ p₁ ?_ hp₁Γ
            rw [Term.varFinset_subst]
            refine Finset.mem_biUnion.mpr ⟨q₀, hq₀, ?_⟩
            rw [hy, Term.varFinset_var, Finset.mem_singleton]
            exact hc.symm
          have hσ' : σ' p₁.1 p₁.2 = p₁.2 := by
            have h := hinv.left p₁.1 p₁.2
            rwa [hρ'] at h
          have hp : (⟨p₁.1, σ' p₁.1 p₁.2⟩ : Sigma α) = p₁ := by rw [hσ']
          rw [hp]
          exact Or.inl ⟨hnotl, hp₁Γ, hρ'⟩
        · -- a variable of a copied `lᵢ`: the inverse takes it back to the rule's
          obtain ⟨q₀, hq₀, rfl⟩ : ∃ q₀ ∈ d₀.ls,
              (⟨q₀.1, holeRen ρ' q₀.1 q₀.2⟩ : Sigma (Hole S α)) = q := by
            rw [hls, Decomp.ren_ls] at hq
            exact List.mem_map.mp hq
          obtain ⟨w, hw, hpw⟩ := exists_of_mem_varFinset_subst_ren ρ' (t := q₀.2) h
          subst hpw
          refine Or.inr ⟨q₀, hq₀, ?_⟩
          change (⟨w.1, σ' w.1 (ρ' w.1 w.2)⟩ : Sigma α) ∈ (q₀.2).varFinset
          rw [hinv.left]
          exact hw
      -- the context pulled back is over the rule's own right-hand side
      have hctx'₀ : (ctx'.subst (holeRen σ').toSubst).subst (fun _ m => m) = r₀ := by
        rw [subst_holes_ren, hinst']
        rcases hsubt _ hR₀ with hsub | ⟨hg, -⟩
        · rw [Term.subst_subst]
          refine Term.subst_eq_self_of_eq_var fun p hp => ?_
          rw [← hagree p (varFinset_subset_of_isProperSubterm hsub hp), Ren.toSubst_apply,
            Term.subst_var, Ren.toSubst_apply, hinv.left]
        · rw [hg θ, hg σ'.toSubst]
      -- and its holes are the rule's decomposition's
      have hvars'₀ : ∀ q' : Sigma (Hole S α), HoleIn q' (ctx'.subst (holeRen σ').toSubst) →
          q' ∈ d₀.pars := by
        intro q' hq'
        obtain ⟨q₁, hq₁, rfl⟩ := (holeIn_subst_ren_iff (holeRen σ') ctx').mp hq'
        have h := hvars' q₁ hq₁
        rw [hpars, Decomp.ren_pars] at h
        obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp h
        have heq : (⟨q₀.1, holeRen σ' q₀.1 (holeRen ρ' q₀.1 q₀.2)⟩ : Sigma (Hole S α)) = q₀ :=
          congrArg (fun m : Hole S α q₀.1 => (⟨q₀.1, m⟩ : Sigma (Hole S α)))
            (Term.subst_ren_ren hinv.left q₀.2)
        change (⟨q₀.1, holeRen σ' q₀.1 (holeRen ρ' q₀.1 q₀.2)⟩ : Sigma (Hole S α)) ∈ d₀.pars
        rw [heq]
        exact hq₀
      -- the step's data, read at the rule's decomposition
      have hctx'eq : ctx' = (ctx'.subst (holeRen σ').toSubst).subst (holeRen ρ').toSubst :=
        (Term.subst_ren_ren (renInv_holeRen hinv).right ctx').symm
      have hblock : d.block₂ (ι := ι) Ys rcp ctx' = (d₀.ren hinv).block₂ Ys rcp
          ((ctx'.subst (holeRen σ').toSubst).subst (holeRen ρ').toSubst) :=
        Decomp.block₂_eq_of_agree d (d₀.ren hinv) hls hys (fun _ _ => rfl)
          (by
            change d.zs.map (fun q => (⟨q.1, Ys q⟩ : Sigma α))
              = (d₀.ren hinv).zs.map (fun q => (⟨q.1, Ys q⟩ : Sigma α))
            rw [hzs])
          (by rw [hctx]) (by rw [← hctx'eq])
      have hxs' : (xs.map fun p : Sigma α => (⟨p.1, σ' p.1 p.2⟩ : Sigma α)).map
          (fun p : Sigma α => (⟨p.1, ρ' p.1 p.2⟩ : Sigma α)) = xs := by
        rw [List.map_map]
        refine (List.map_congr_left fun p _ => ?_).trans (List.map_id _)
        change (⟨p.1, ρ' p.1 (σ' p.1 p.2)⟩ : Sigma α) = p
        rw [hinv.right]
      -- the items the step reuses at the holes are the system's own
      have hitemsΓ : ∀ it ∈ d.ls.map (fun q' => XItem.know (rcp q'.1 q'.2) (tv q'.1 q'.2)),
          it ∈ Γ₁ ++ Γ₂ := by
        intro it hit
        obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hit
        exact hrules q' hq'
      have hlen : (d.ls.map fun q' => XItem.know (rcp q'.1 q'.2) (tv q'.1 q'.2)).length
          ≤ d₀.ls.length := by
        rw [List.length_map, hls, Decomp.ren_ls, List.length_map]
      have hxs₀V : ∀ p ∈ xs.map (fun p : Sigma α => (⟨p.1, σ' p.1 p.2⟩ : Sigma α)),
          p ∈ xVars (Γ₁ ++ Γ₂) ∪ ⋃ rule ∈ R,
            (↑(Rule.lhs rule).varFinset ∪ ↑(Rule.rhs rule).varFinset : Set (Sigma α)) := by
        intro p hp
        rcases hxs₀ p hp with ⟨-, hpΓ, -⟩ | ⟨q', hq', hp'⟩
        · exact Or.inl hpΓ
        · exact Or.inr (Set.mem_biUnion hR₀ (Or.inl (d₀.varFinset_subset_of_mem_pars
            (List.mem_append_left _ (List.mem_append_left _ hq')) hp')))
      refine ⟨((Γ₁, Γ₂), ⟨τ₀, l₀, (d₀, ctx'.subst (holeRen σ').toSubst)⟩,
          d.ls.map (fun q' => XItem.know (rcp q'.1 q'.2) (tv q'.1 q'.2)),
          xs.map fun p : Sigma α => (⟨p.1, σ' p.1 p.2⟩ : Sigma α)),
        ⟨rfl, ⟨r₀, hR₀, hctx'₀⟩, ⟨hlen, hitemsΓ⟩,
          hxsnd.map (Ren.sigma_injective hinv.symm.injective), hxs₀V⟩,
        ρ', σ', hinv, Ys, rcp, tv, μ, rfl, hcopy, hxs₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hvars'₀,
        ?_, ?_, ?_, ?_⟩
      · rw [← hls]
        exact forall₂_map_self _ _
      · rw [← hls]
        exact hrules
      · rw [← hys, ← hzs]
        exact hfresh
      · rw [← hys, ← hzs]
        exact fun q' hq' hc => hYnew q' hq' (Or.inl (Or.inl hc))
      · rw [← hys, ← hzs]
        exact hYsΔ
      · rw [← hys, ← hzs, ← hpars]
        exact fun q' hq' q'' hq'' hc => hYnew q' hq' (Or.inr (Set.mem_biUnion hq'' hc))
      · rw [← hys, ← hzs]
        exact hYinj
      · rw [← hls]
        exact hmgu i₀
      · rw [hxs']
        exact hsupp
      · rw [hxs']
        exact fun p hp w hw => (hμimg p hp w hw).1
      · rw [hxs', hblock]
  · -- and two successors at the same datum are renamings of each other
    rintro Δ Δ' ⟨⟨Γ₁, Γ₂⟩, ⟨τ₀, l₀, d₀, ctx'₀⟩, items, xs₀⟩ - -
      ⟨ρ₁, σ₁, hinv₁, Ys₁, rcp₁, tv₁, μ₁, rfl, hcopy₁, hxs₀₁, hitems₁, hknow₁, hfresh₁, hYΓ₁,
        hYV₁, hYpars₁, hYinj₁, hvars'₀, hmgu₁, hsupp₁, hμimg₁, rfl⟩
      ⟨ρ₂, σ₂, hinv₂, Ys₂, rcp₂, tv₂, μ₂, -, hcopy₂, hxs₀₂, hitems₂, hknow₂, hfresh₂, hYΓ₂,
        hYV₂, hYpars₂, hYinj₂, -, hmgu₂, hsupp₂, hμimg₂, rfl⟩
    dsimp only
    -- the renamed holes, and where they live
    have hmemL : ∀ {ρ σ : Ren S α} (hinv : RenInv ρ σ), ∀ q₀ ∈ d₀.ls,
        (⟨q₀.1, holeRen ρ q₀.1 q₀.2⟩ : Sigma (Hole S α)) ∈ (d₀.ren hinv).ls := by
      intro ρ σ hinv q₀ hq₀
      rw [Decomp.ren_ls]
      exact List.mem_map_of_mem hq₀
    have hmemYZ : ∀ {ρ σ : Ren S α} (hinv : RenInv ρ σ), ∀ q₀ ∈ d₀.ys ++ d₀.zs,
        (⟨q₀.1, holeRen ρ q₀.1 q₀.2⟩ : Sigma (Hole S α)) ∈
          (d₀.ren hinv).ys ++ (d₀.ren hinv).zs := by
      intro ρ σ hinv q₀ hq₀
      rw [Decomp.ren_ys, Decomp.ren_zs, ← List.map_append]
      exact List.mem_map_of_mem hq₀
    have hmemP : ∀ {ρ σ : Ren S α} (hinv : RenInv ρ σ), ∀ q₀ ∈ d₀.pars,
        (⟨q₀.1, holeRen ρ q₀.1 q₀.2⟩ : Sigma (Hole S α)) ∈ (d₀.ren hinv).pars := by
      intro ρ σ hinv q₀ hq₀
      rw [Decomp.ren_pars]
      exact List.mem_map_of_mem hq₀
    have hcase : ∀ q₀ ∈ d₀.pars, q₀ ∈ d₀.ls ∨ q₀ ∈ d₀.ys ++ d₀.zs := by
      intro q₀ hq₀
      simp only [Decomp.pars, List.mem_append] at hq₀
      rcases hq₀ with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (List.mem_append_left _ h)
      · exact Or.inr (List.mem_append_right _ h)
    -- the items the two steps reuse pin their recipes and their values at the holes
    rw [Decomp.ren_ls, List.forall₂_map_left_iff] at hitems₁ hitems₂
    have hrcpls : ∀ q₀ ∈ d₀.ls,
        rcp₁ q₀.1 (holeRen ρ₁ q₀.1 q₀.2) = rcp₂ q₀.1 (holeRen ρ₂ q₀.1 q₀.2) ∧
          tv₁ q₀.1 (holeRen ρ₁ q₀.1 q₀.2) = tv₂ q₀.1 (holeRen ρ₂ q₀.1 q₀.2) := by
      intro q₀ hq₀
      have h := eq_of_forall₂_eq hitems₁ hitems₂ q₀ hq₀
      simp only [XItem.know.injEq, heq_eq_eq, true_and] at h
      exact h
    -- the variables of the copied `lᵢ`
    obtain ⟨Vls, hmemVls⟩ : ∃ V : Finset (Sigma α), ∀ w : Sigma α,
        w ∈ V ↔ ∃ q₀ ∈ d₀.ls, w ∈ (q₀.2).varFinset :=
      ⟨d₀.ls.toFinset.biUnion fun q₀ => (q₀.2).varFinset, fun w => by
        simp only [Finset.mem_biUnion, List.mem_toFinset]⟩
    have hVls_ls : ∀ q₀ ∈ d₀.ls, ∀ w ∈ (q₀.2).varFinset, w ∈ Vls :=
      fun q₀ hq₀ w hw => (hmemVls w).mpr ⟨q₀, hq₀, hw⟩
    have hVls_ys : ∀ q₀ ∈ d₀.ys, ∀ w ∈ (q₀.2).varFinset, w ∈ Vls := by
      intro q₀ hq₀ w hw
      obtain ⟨p, hp, y, hy, hyp⟩ := d₀.ysVar q₀ hq₀
      rw [hy, Term.varFinset_var, Finset.mem_singleton] at hw
      subst hw
      exact hVls_ls p hp _ hyp
    -- the renaming carrying the first step's fresh names onto the second's
    obtain ⟨W, hmemW⟩ : ∃ W : Finset (Sigma α), ∀ p : Sigma α, p ∈ W ↔
        (∃ w ∈ Vls, (⟨w.1, ρ₁ w.1 w.2⟩ : Sigma α) = p) ∨
          ∃ q₀ ∈ d₀.ys ++ d₀.zs,
            (⟨q₀.1, Ys₁ ⟨q₀.1, holeRen ρ₁ q₀.1 q₀.2⟩⟩ : Sigma α) = p :=
      ⟨Vls.image (fun w : Sigma α => (⟨w.1, ρ₁ w.1 w.2⟩ : Sigma α)) ∪
        ((d₀.ys ++ d₀.zs).map fun q₀ =>
          (⟨q₀.1, Ys₁ ⟨q₀.1, holeRen ρ₁ q₀.1 q₀.2⟩⟩ : Sigma α)).toFinset, fun p => by
        simp only [Finset.mem_union, Finset.mem_image, List.mem_toFinset, List.mem_map]⟩
    have hex : ∀ p : Sigma α, ∃ y : α p.1,
        (∀ w ∈ Vls, (⟨w.1, ρ₁ w.1 w.2⟩ : Sigma α) = p →
          (⟨p.1, y⟩ : Sigma α) = ⟨w.1, ρ₂ w.1 w.2⟩) ∧
        ∀ q₀ ∈ d₀.ys ++ d₀.zs, (⟨q₀.1, Ys₁ ⟨q₀.1, holeRen ρ₁ q₀.1 q₀.2⟩⟩ : Sigma α) = p →
          (⟨p.1, y⟩ : Sigma α) = ⟨q₀.1, Ys₂ ⟨q₀.1, holeRen ρ₂ q₀.1 q₀.2⟩⟩ := by
      intro p
      by_cases hA : ∃ w ∈ Vls, (⟨w.1, ρ₁ w.1 w.2⟩ : Sigma α) = p
      · obtain ⟨w, hw, rfl⟩ := hA
        refine ⟨ρ₂ w.1 w.2, fun w' hw' hw'e => ?_, fun q₀ hq₀ hq₀e => ?_⟩
        · obtain rfl := Ren.sigma_injective hinv₁.injective hw'e
          rfl
        · -- a fresh name of the block is not a variable of a copied `lᵢ`
          exfalso
          obtain ⟨q', hq', hwq'⟩ := (hmemVls w).mp hw
          have hmem := mem_varFinset_subst_ren ρ₁ hwq'
          rw [← hq₀e] at hmem
          exact hYpars₁ _ (hmemYZ hinv₁ q₀ hq₀) _
            (hmemP hinv₁ q' (List.mem_append_left _ (List.mem_append_left _ hq'))) hmem
      · by_cases hB : ∃ q₀ ∈ d₀.ys ++ d₀.zs,
            (⟨q₀.1, Ys₁ ⟨q₀.1, holeRen ρ₁ q₀.1 q₀.2⟩⟩ : Sigma α) = p
        · obtain ⟨q₀, hq₀, rfl⟩ := hB
          refine ⟨Ys₂ ⟨q₀.1, holeRen ρ₂ q₀.1 q₀.2⟩, fun w hw hwe => absurd ⟨w, hw, hwe⟩ hA,
            fun q₀' hq₀' hq₀'e => ?_⟩
          have h := hYinj₁ _ (hmemYZ hinv₁ q₀' hq₀') _ (hmemYZ hinv₁ q₀ hq₀) hq₀'e
          obtain rfl := Ren.sigma_injective (renInv_holeRen hinv₁).injective h
          rfl
        · exact ⟨p.2, fun w hw hwe => absurd ⟨w, hw, hwe⟩ hA,
            fun q₀ hq₀ hq₀e => absurd ⟨q₀, hq₀, hq₀e⟩ hB⟩
    choose g hg using hex
    have hinjW : ∀ p ∈ W, ∀ w ∈ W, p.1 = w.1 → (⟨p.1, g p⟩ : Sigma α) = ⟨w.1, g w⟩ → p = w := by
      intro p hp w hw _ hgw
      rcases (hmemW p).mp hp with ⟨u, hu, rfl⟩ | ⟨q₀, hq₀, rfl⟩ <;>
        rcases (hmemW w).mp hw with ⟨u', hu', rfl⟩ | ⟨q₀', hq₀', rfl⟩
      · rw [(hg _).1 u hu rfl, (hg _).1 u' hu' rfl] at hgw
        rw [Ren.sigma_injective hinv₂.injective hgw]
      · rw [(hg _).1 u hu rfl, (hg _).2 q₀' hq₀' rfl] at hgw
        exfalso
        obtain ⟨q', hq', huq'⟩ := (hmemVls u).mp hu
        have hmem := mem_varFinset_subst_ren ρ₂ huq'
        rw [hgw] at hmem
        exact hYpars₂ _ (hmemYZ hinv₂ q₀' hq₀') _
          (hmemP hinv₂ q' (List.mem_append_left _ (List.mem_append_left _ hq'))) hmem
      · rw [(hg _).2 q₀ hq₀ rfl, (hg _).1 u' hu' rfl] at hgw
        exfalso
        obtain ⟨q', hq', huq'⟩ := (hmemVls u').mp hu'
        have hmem := mem_varFinset_subst_ren ρ₂ huq'
        rw [← hgw] at hmem
        exact hYpars₂ _ (hmemYZ hinv₂ q₀ hq₀) _
          (hmemP hinv₂ q' (List.mem_append_left _ (List.mem_append_left _ hq'))) hmem
      · rw [(hg _).2 q₀ hq₀ rfl, (hg _).2 q₀' hq₀' rfl] at hgw
        have h := hYinj₂ _ (hmemYZ hinv₂ q₀ hq₀) _ (hmemYZ hinv₂ q₀' hq₀') hgw
        rw [Ren.sigma_injective (renInv_holeRen hinv₂).injective h]
    obtain ⟨ρ, σ, hinv, hagree, hfixρ⟩ := exists_renInv_of_injOn_fix _ g hinjW
    -- what it does: the two families, and nothing else
    have hρρ₁ : ∀ w ∈ Vls, ρ w.1 (ρ₁ w.1 w.2) = ρ₂ w.1 w.2 := by
      intro w hw
      have h := hagree _ ((hmemW _).mpr (Or.inl ⟨w, hw, rfl⟩))
      have h2 := (hg (⟨w.1, ρ₁ w.1 w.2⟩ : Sigma α)).1 w hw rfl
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h2
      rw [h, h2]
    have hρYs : ∀ q₀ ∈ d₀.ys ++ d₀.zs,
        ρ q₀.1 (Ys₁ ⟨q₀.1, holeRen ρ₁ q₀.1 q₀.2⟩) = Ys₂ ⟨q₀.1, holeRen ρ₂ q₀.1 q₀.2⟩ := by
      intro q₀ hq₀
      have h := hagree _ ((hmemW _).mpr (Or.inr ⟨q₀, hq₀, rfl⟩))
      have h2 := (hg (⟨q₀.1, Ys₁ ⟨q₀.1, holeRen ρ₁ q₀.1 q₀.2⟩⟩ : Sigma α)).2 q₀ hq₀ rfl
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h2
      rw [h, h2]
    have hfixΓ : ∀ p ∈ xVars (Γ₁ ++ Γ₂), ρ p.1 p.2 = p.2 := by
      intro p hp
      refine hfixρ p (fun hc => ?_) fun w hw hwe => ?_
      · rcases (hmemW p).mp hc with ⟨u, hu, rfl⟩ | ⟨q₀, hq₀, rfl⟩
        · obtain ⟨q', hq', hu'⟩ := (hmemVls u).mp hu
          exact (hcopy₁ q' hq' u hu').1 hp
        · exact hYΓ₁ _ (hmemYZ hinv₁ q₀ hq₀) hp
      · rcases (hmemW w).mp hw with ⟨u, hu, rfl⟩ | ⟨q₀, hq₀, rfl⟩
        · rw [(hg _).1 u hu rfl] at hwe
          obtain ⟨q', hq', hu'⟩ := (hmemVls u).mp hu
          exact (hcopy₂ q' hq' u hu').1 (hwe ▸ hp)
        · rw [(hg _).2 q₀ hq₀ rfl] at hwe
          exact hYΓ₂ _ (hmemYZ hinv₂ q₀ hq₀) (hwe ▸ hp)
    have hfixV : ∀ p ∈ xResvdSet R Z, ρ p.1 p.2 = p.2 := by
      intro p hp
      refine hfixρ p (fun hc => ?_) fun w hw hwe => ?_
      · rcases (hmemW p).mp hc with ⟨u, hu, rfl⟩ | ⟨q₀, hq₀, rfl⟩
        · obtain ⟨q', hq', hu'⟩ := (hmemVls u).mp hu
          exact (hcopy₁ q' hq' u hu').2 hp
        · exact hYV₁ _ (hmemYZ hinv₁ q₀ hq₀) hp
      · rcases (hmemW w).mp hw with ⟨u, hu, rfl⟩ | ⟨q₀, hq₀, rfl⟩
        · rw [(hg _).1 u hu rfl] at hwe
          obtain ⟨q', hq', hu'⟩ := (hmemVls u).mp hu
          exact (hcopy₂ q' hq' u hu').2 (hwe ▸ hp)
        · rw [(hg _).2 q₀ hq₀ rfl] at hwe
          exact hYV₂ _ (hmemYZ hinv₂ q₀ hq₀) (hwe ▸ hp)
    -- on the holes of the `lᵢ` and the `yᵢ`, the first copy renamed is the second
    have hholeT : ∀ q₀ : Sigma (Hole S α), (∀ w ∈ (q₀.2).varFinset, w ∈ Vls) →
        ((q₀.2).subst ρ₁.toSubst).subst ρ.toSubst = (q₀.2).subst ρ₂.toSubst := by
      intro q₀ hq₀
      rw [Term.subst_subst]
      refine Term.subst_congr fun w hw => ?_
      change (Term.var (ρ₁ w.1 w.2)).subst ρ.toSubst = Term.var (ρ₂ w.1 w.2)
      rw [Term.subst_var, Ren.toSubst_apply, hρρ₁ w (hq₀ w hw)]
    have hhole : ∀ q₀ : Sigma (Hole S α), (∀ w ∈ (q₀.2).varFinset, w ∈ Vls) →
        (⟨q₀.1, holeRen ρ q₀.1 (holeRen ρ₁ q₀.1 q₀.2)⟩ : Sigma (Hole S α))
          = ⟨q₀.1, holeRen ρ₂ q₀.1 q₀.2⟩ :=
      fun q₀ h => congrArg (fun m : Hole S α q₀.1 => (⟨q₀.1, m⟩ : Sigma (Hole S α))) (hholeT q₀ h)
    -- the recipes correspond at every hole
    have hrcpΓ₂ : ∀ q₀ ∈ d₀.ls, ∀ p ∈ (rcp₂ q₀.1 (holeRen ρ₂ q₀.1 q₀.2)).varFinset,
        p ∈ xVars (Γ₁ ++ Γ₂) := by
      intro q₀ hq₀ p hp
      refine Or.inl (Or.inr (Set.mem_biUnion (hknow₂ _ (hmemL hinv₂ q₀ hq₀)) ?_))
      change p ∈ (↑(rcp₂ q₀.1 (holeRen ρ₂ q₀.1 q₀.2)).varFinset : Set (Sigma α))
      exact Finset.mem_coe.mpr hp
    have hfresh₁' : ∀ q₀ ∈ d₀.ys ++ d₀.zs,
        rcp₁ q₀.1 (holeRen ρ₁ q₀.1 q₀.2) = Term.var (Ys₁ ⟨q₀.1, holeRen ρ₁ q₀.1 q₀.2⟩) :=
      fun q₀ hq₀ => hfresh₁ _ (hmemYZ hinv₁ q₀ hq₀)
    have hfresh₂' : ∀ q₀ ∈ d₀.ys ++ d₀.zs,
        rcp₂ q₀.1 (holeRen ρ₂ q₀.1 q₀.2) = Term.var (Ys₂ ⟨q₀.1, holeRen ρ₂ q₀.1 q₀.2⟩) :=
      fun q₀ hq₀ => hfresh₂ _ (hmemYZ hinv₂ q₀ hq₀)
    have hrcp : ∀ q₀ ∈ d₀.pars,
        (rcp₁ q₀.1 (holeRen ρ₁ q₀.1 q₀.2)).subst ρ.toSubst = rcp₂ q₀.1 (holeRen ρ₂ q₀.1 q₀.2) := by
      intro q₀ hq₀
      rcases hcase q₀ hq₀ with hq | hq
      · rw [(hrcpls q₀ hq).1]
        exact Term.subst_ren_eq_self fun p hp => hfixΓ p (hrcpΓ₂ q₀ hq p hp)
      · rw [hfresh₁' q₀ hq, hfresh₂' q₀ hq, Term.subst_var, Ren.toSubst_apply, hρYs q₀ hq]
    -- the two unifiers are conjugate: both solve the second step's problem
    have htvΓ₂ : ∀ q₀ ∈ d₀.ls, ∀ p ∈ (tv₂ q₀.1 (holeRen ρ₂ q₀.1 q₀.2) i₀).varFinset,
        p ∈ xVars (Γ₁ ++ Γ₂) :=
      fun q₀ hq₀ p hp => mem_xVars_of_mem_xValVars
        (Set.mem_biUnion (hknow₂ _ (hmemL hinv₂ q₀ hq₀)) (Set.mem_iUnion.mpr ⟨i₀, hp⟩))
    have heqs : ((d₀.ren hinv₁).ls.map fun q' =>
          (⟨q'.1, tv₁ q'.1 q'.2 i₀, q'.2⟩ : Rule S α)).map (substEqn ρ.toSubst)
        = (d₀.ren hinv₂).ls.map fun q' => (⟨q'.1, tv₂ q'.1 q'.2 i₀, q'.2⟩ : Rule S α) := by
      simp only [Decomp.ren_ls, List.map_map]
      refine List.map_congr_left fun q₀ hq₀ => ?_
      change (⟨q₀.1, (tv₁ q₀.1 (holeRen ρ₁ q₀.1 q₀.2) i₀).subst ρ.toSubst,
          ((q₀.2).subst ρ₁.toSubst).subst ρ.toSubst⟩ : Rule S α)
        = ⟨q₀.1, tv₂ q₀.1 (holeRen ρ₂ q₀.1 q₀.2) i₀, (q₀.2).subst ρ₂.toSubst⟩
      rw [(hrcpls q₀ hq₀).2, hholeT q₀ (hVls_ls q₀ hq₀),
        Term.subst_ren_eq_self fun p hp => hfixΓ p (htvΓ₂ q₀ hq₀ p hp)]
    have hμ₁ρ : Mgu (rcRen ρ σ μ₁)
        ((d₀.ren hinv₂).ls.map fun q' => (⟨q'.1, tv₂ q'.1 q'.2 i₀, q'.2⟩ : Rule S α)) := by
      have h := Mgu.ren hinv hmgu₁
      rwa [heqs] at h
    -- the first step's list `xs`, renamed, is the second's
    have hxsρ : ∀ w ∈ xs₀, ρ w.1 (ρ₁ w.1 w.2) = ρ₂ w.1 w.2 := by
      intro w hw
      rcases hxs₀₁ w hw with ⟨hwl, hwΓ, hw₁⟩ | ⟨q₀, hq₀, hwq⟩
      · rw [hw₁, hfixΓ w hwΓ]
        rcases hxs₀₂ w hw with ⟨-, -, hw₂⟩ | ⟨q₀, hq₀, hwq⟩
        · exact hw₂.symm
        · exact absurd (d₀.varFinset_subset_of_mem_pars
            (List.mem_append_left _ (List.mem_append_left _ hq₀)) hwq) hwl
      · exact hρρ₁ w ((hmemVls w).mpr ⟨q₀, hq₀, hwq⟩)
    have hxs₂ : (xs₀.map fun p : Sigma α => (⟨p.1, ρ₁ p.1 p.2⟩ : Sigma α)).map
          (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α))
        = xs₀.map fun p : Sigma α => (⟨p.1, ρ₂ p.1 p.2⟩ : Sigma α) := by
      rw [List.map_map]
      refine List.map_congr_left fun w hw => ?_
      change (⟨w.1, ρ w.1 (ρ₁ w.1 w.2)⟩ : Sigma α) = ⟨w.1, ρ₂ w.1 w.2⟩
      rw [hxsρ w hw]
    have hsuppρ : ∀ p : Sigma α,
        p ∉ xs₀.map (fun p : Sigma α => (⟨p.1, ρ₂ p.1 p.2⟩ : Sigma α)) →
          rcRen ρ σ μ₁ p.1 p.2 = Term.var p.2 := by
      intro p hp
      have hσ : (⟨p.1, σ p.1 p.2⟩ : Sigma α) ∉
          xs₀.map (fun p : Sigma α => (⟨p.1, ρ₁ p.1 p.2⟩ : Sigma α)) := by
        intro hc
        refine hp ?_
        rw [← hxs₂]
        refine List.mem_map.mpr ⟨⟨p.1, σ p.1 p.2⟩, hc, ?_⟩
        change (⟨p.1, ρ p.1 (σ p.1 p.2)⟩ : Sigma α) = p
        rw [hinv.right]
      change (μ₁ p.1 (σ p.1 p.2)).subst ρ.toSubst = Term.var p.2
      rw [show μ₁ p.1 (σ p.1 p.2) = Term.var (σ p.1 p.2) from hsupp₁ _ hσ, Term.subst_var,
        Ren.toSubst_apply, hinv.right]
    have hμeq : μ₂ = rcRen ρ σ μ₁ :=
      funext fun υ => funext fun x => hmgu₂.eq_of_suppIn hμ₁ρ hsupp₂ hsuppρ hμimg₂ ⟨υ, x⟩
    -- so the two targets correspond under it
    refine ⟨ρ, σ, hinv, hfixV, ?_⟩
    have h1 : xRen ρ Γ₁ = Γ₁ :=
      xRen_eq_self_of_fix fun p hp =>
        hfixΓ p (xVars_mono (fun it hit => List.mem_append_left _ hit) hp)
    have h2 : xRen ρ Γ₂ = Γ₂ :=
      xRen_eq_self_of_fix fun p hp =>
        hfixΓ p (xVars_mono (fun it hit => List.mem_append_right _ hit) hp)
    have hblock : xRen ρ ((d₀.ren hinv₁).block₂ (ι := ι) Ys₁ rcp₁
          (ctx'₀.subst (holeRen ρ₁).toSubst))
        = (d₀.ren hinv₂).block₂ Ys₂ rcp₂ (ctx'₀.subst (holeRen ρ₂).toSubst) := by
      rw [Decomp.block₂_ren hinv]
      refine Decomp.block₂_eq_of_agree _ _ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [Decomp.ren_ls, Decomp.ren_ls, Decomp.ren_ls, List.map_map]
        exact List.map_congr_left fun q₀ hq₀ => hhole q₀ (hVls_ls q₀ hq₀)
      · rw [Decomp.ren_ys, Decomp.ren_ys, Decomp.ren_ys, List.map_map]
        exact List.map_congr_left fun q₀ hq₀ => hhole q₀ (hVls_ys q₀ hq₀)
      · intro q hq
        rw [Decomp.ren_ys, Decomp.ren_ys, List.map_map] at hq
        obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
        refine (ysRen_ren hinv Ys₁ ⟨q₀.1, holeRen ρ₁ q₀.1 q₀.2⟩).trans ?_
        rw [hρYs q₀ (List.mem_append_left _ hq₀)]
        exact ys_congr (hholeT q₀ (hVls_ys q₀ hq₀)).symm
      · change ((d₀.ren hinv₁).ren hinv).zs.map _ = (d₀.ren hinv₂).zs.map _
        rw [Decomp.ren_zs, Decomp.ren_zs, Decomp.ren_zs, List.map_map, List.map_map, List.map_map]
        refine List.map_congr_left fun q₀ hq₀ => ?_
        exact congrArg (fun y : α q₀.1 => (⟨q₀.1, y⟩ : Sigma α))
          ((ysRen_ren hinv Ys₁ ⟨q₀.1, holeRen ρ₁ q₀.1 q₀.2⟩).trans
            (hρYs q₀ (List.mem_append_right _ hq₀)))
      · rw [Decomp.ren_ctx, Decomp.ren_ctx, Decomp.ren_ctx, Term.subst_subst, Term.subst_subst,
          Term.subst_subst]
        refine Term.subst_congr_holes (allHoles_iff.mpr fun q₀ hq₀ => ?_)
        change rcpRen ρ σ rcp₁ q₀.1 (holeRen ρ q₀.1 (holeRen ρ₁ q₀.1 q₀.2))
          = rcp₂ q₀.1 (holeRen ρ₂ q₀.1 q₀.2)
        exact (rcpRen_ren hinv rcp₁ _).trans (hrcp q₀ (d₀.mem_pars_of_holeIn hq₀))
      · rw [Term.subst_subst, Term.subst_subst, Term.subst_subst]
        refine Term.subst_congr_holes (allHoles_iff.mpr fun q₀ hq₀ => ?_)
        change rcpRen ρ σ rcp₁ q₀.1 (holeRen ρ q₀.1 (holeRen ρ₁ q₀.1 q₀.2))
          = rcp₂ q₀.1 (holeRen ρ₂ q₀.1 q₀.2)
        exact (rcpRen_ren hinv rcp₁ _).trans (hrcp q₀ (hvars'₀ q₀ hq₀))
    rw [xRen_append, ← xSubstFo_ren hinv.left, xRecordsFo_ren hinv, ← hμeq, xRen_append,
      xRen_append, h1, h2, hblock, hxs₂]

end Context₂

end Procedure
