import Procedure.Witness
import Procedure.SoUnif
import Procedure.Survive

/-!
# §4.4's `Discard`: the assignment rebuilt

`Discard` replaces an environment rule `M₀ ▷ t₀` by the equation `N ⋈ M₀` between its recipe and a
more general one that deduces the same value without it. The assignment cannot stay: a constraint's
recipe may have used the rule, and the rule is gone. The thesis rebuilds it with Lemma 4.18 — read
the constraints as a system of second-order equations `Xᵢ =? Cᵢ[M₁,…,M_m,M₀]`, where the `Cᵢ` are
the public contexts the derivations are, and replace `M₀` by `N` in the right-hand sides.

This file carries that out. `Procedure/Witness.lean` supplies the contexts, with the uses of the
discarded rule left open at a fresh variable `X₀`; this file builds the system, checks Lemma 4.18's
two hypotheses, and reads its conclusions back as `θ, λ' ⊨ Σ'`. On the way it collects the machinery
the *other* two rules that rebuild their assignment need as well — the binding discipline of a
well-formed system, and `exists_xSatBy_of_constraints`, which turns "every constraint's recipe
derives its value" into satisfaction of the whole system.

Everything here is the **strong** semantics (`weak = false`): §4.4 is written on `⊨`, and the
weak one — which allows a constraint to be met up to `=ᴱ` — would make the collapse of `▷_{Φλ,𝒞λ}`
into `▷_{Φλ}` an `=ᴱ`-approximation instead of an equality.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## What a constraint contributes -/

/-- The variables the constraints introduce, as a list. -/
def xDedList (Γ : XSystem S α ι) : List (Sigma α) := Γ.filterMap XItem.dedVar

theorem mem_xDedList {Γ : XSystem S α ι} {p : Sigma α} : p ∈ xDedList Γ ↔ p ∈ xDed Γ := by
  rw [xDedList, List.mem_filterMap]
  exact ⟨fun ⟨it, hit, hd⟩ => List.mem_map.mpr ⟨it, hit, hd⟩,
    fun h => by obtain ⟨it, hit, hd⟩ := List.mem_map.mp h; exact ⟨it, hit, hd⟩⟩

/-- **A sublist that misses one element of the big list is a sublist of what is left.** This is the
step the fourth part of the endgame's list equality turns on (finding 112): each pre-resolution rule
deletes one constraint, or replaces it by a block at its own position, so a list of constraints the
step does not touch stays a sublist of what the step leaves. -/
theorem sublist_of_append_cons_of_not_mem {γ : Type*} {K L₁ L₂ : List γ} {a : γ}
    (h : K.Sublist (L₁ ++ a :: L₂)) (ha : a ∉ K) : K.Sublist (L₁ ++ L₂) := by
  induction L₁ generalizing K with
  | nil =>
    rw [List.nil_append] at h ⊢
    rcases List.sublist_cons_iff.mp h with hsub | ⟨K', rfl, hsub⟩
    · exact hsub
    · exact absurd (List.mem_cons_self ..) ha
  | cons it rest ih =>
    rw [List.cons_append] at h
    rcases List.sublist_cons_iff.mp h with hsub | ⟨K', rfl, hsub⟩
    · exact (ih hsub ha).trans (List.sublist_cons_self _ _)
    · refine List.cons_sublist_cons.mpr (ih hsub ?_)
      exact fun hc => ha (List.mem_cons_of_mem _ hc)

/-- **And a block inserted where an element was keeps it a sublist too.** -/
theorem sublist_of_append_cons_of_not_mem' {γ : Type*} {K L₁ L₂ B : List γ} {a : γ}
    (h : K.Sublist (L₁ ++ a :: L₂)) (ha : a ∉ K) : K.Sublist (L₁ ++ B ++ L₂) := by
  refine (sublist_of_append_cons_of_not_mem h ha).trans ?_
  rw [List.append_assoc]
  exact (List.sublist_append_right B L₂).append_left L₁

/-- **A pair is a sublist exactly when the first stands before the second**, which is how the second
invariant of finding 112 is carried: `[p, q] <+ xDedList Γ`. These two are the surgery it needs. -/
theorem mem_of_pair_sublist_append_cons {γ : Type*} {L₁ L₂ : List γ} {p e : γ}
    (hnd : (L₁ ++ e :: L₂).Nodup) (h : [p, e].Sublist (L₁ ++ e :: L₂)) (hpe : p ≠ e) :
    p ∈ L₁ := by
  induction L₁ with
  | nil =>
    rw [List.nil_append] at h hnd
    rcases List.sublist_cons_iff.mp h with hsub | ⟨r, hr, hsub⟩
    · exact absurd (hsub.subset (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        (List.nodup_cons.mp hnd).1
    · exact absurd (List.cons.injEq .. ▸ hr).1 hpe
  | cons it rest ih =>
    rw [List.cons_append] at h hnd
    rcases List.sublist_cons_iff.mp h with hsub | ⟨r, hr, hsub⟩
    · exact List.mem_cons_of_mem _ (ih (List.nodup_cons.mp hnd).2 hsub)
    · rw [List.cons.injEq] at hr
      rw [← hr.1]
      exact List.mem_cons_self ..

/-- **Filtering a duplicate-free list by the members of a sublist gives that sublist back.** This
is where the endgame's two list equalities meet: the count that turns the run's sublist into an
equality reads `K` itself rather than a filter of it. -/
theorem filter_mem_eq_of_sublist {γ : Type*} [DecidableEq γ] {K L : List γ}
    (h : K.Sublist L) (hnd : L.Nodup) : L.filter (· ∈ K) = K := by
  have hself : K.filter (· ∈ K) = K :=
    List.filter_eq_self.mpr fun a ha => by simpa using ha
  have hsub : K.Sublist (L.filter (· ∈ K)) := by
    have := h.filter (· ∈ K)
    rwa [hself] at this
  have hsubset : L.filter (· ∈ K) ⊆ K := fun a ha => by
    simpa using (List.mem_filter.mp ha).2
  exact (hsub.eq_of_length (le_antisymm hsub.length_le
    ((hnd.filter _).length_le_of_subset hsubset))).symm

theorem pair_sublist_of_mem {γ : Type*} {L₁ L₂ B : List γ} {p b : γ}
    (hp : p ∈ L₁) (hb : b ∈ B) : [p, b].Sublist (L₁ ++ B ++ L₂) := by
  have h1 : [p].Sublist L₁ := List.singleton_sublist.mpr hp
  have h2 : [b].Sublist B := List.singleton_sublist.mpr hb
  exact (h1.append h2).trans (List.sublist_append_left _ _)

/-! The constraint variables **in order** — `xDedList` (`Procedure/Discard.lean`) read as the thing
the fourth part of the endgame's list equality is about (finding 112), where `xDed` as a set is not
enough. -/

@[simp] theorem xDedList_append (A B : XSystem S α ι) :
    xDedList (A ++ B) = xDedList A ++ xDedList B := List.filterMap_append ..

@[simp] theorem xDedList_cons_ded {τ : S.Srt} (X : α τ) (t : Val S α ι τ) (Γ : XSystem S α ι) :
    xDedList (XItem.ded X t :: Γ) = ⟨τ, X⟩ :: xDedList Γ := by
  rw [xDedList, List.filterMap_cons, xDedList]
  rfl

theorem xDedList_cons_of_none {it : XItem S α ι} (h : XItem.dedVar it = none)
    (Γ : XSystem S α ι) : xDedList (it :: Γ) = xDedList Γ := by
  rw [xDedList, List.filterMap_cons, h, xDedList]

@[simp] theorem xDedList_xSubstFo (μ : Subst S α α) (Γ : XSystem S α ι) :
    xDedList (xSubstFo μ Γ) = xDedList Γ := by
  rw [xDedList, xSubstFo, List.filterMap_map, xDedList]
  exact List.filterMap_congr fun it _ => by rw [Function.comp_apply, XItem.dedVar_substFo]

@[simp] theorem xDedList_xSubstSo (ρ : Subst S α α) (Γ : XSystem S α ι) :
    xDedList (xSubstSo ρ Γ) = xDedList Γ := by
  rw [xDedList, xSubstSo, List.filterMap_map, xDedList]
  exact List.filterMap_congr fun it _ => by rw [Function.comp_apply, XItem.dedVar_substSo]

@[simp] theorem xDedList_xRecordsFo (xs : List (Sigma α)) (μ : Subst S α α) :
    xDedList (xRecordsFo (ι := ι) xs μ) = [] := by
  rw [xDedList, List.filterMap_eq_nil_iff]
  intro it hit
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hit
  rfl

/-- **A constraint variable comes from a constraint**, the converse of `mem_xDed_of_mem`. -/
theorem exists_ded_of_mem_xDed {Γ : XSystem S α ι} {p : Sigma α} (hp : p ∈ xDed Γ) :
    ∃ t : Val S α ι p.1, XItem.ded p.2 t ∈ Γ := by
  obtain ⟨it, hit, hdv⟩ := List.mem_map.mp hp
  cases it with
  | ded X t =>
    obtain rfl : p = (⟨_, X⟩ : Sigma α) := by simpa [XItem.dedVar] using hdv.symm
    exact ⟨t, hit⟩
  | _ => exact absurd hdv (by simp [XItem.dedVar])

theorem xDedList_ofFn_ded {f : S.Op} {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)} :
    xDedList (List.ofFn fun i => XItem.ded (Xs i) (ts i))
      = List.ofFn fun i => (⟨S.argSort f i, Xs i⟩ : Sigma α) := by
  have hcomp : (XItem.dedVar ∘ fun i => XItem.ded (ι := ι) (Xs i) (ts i))
      = some ∘ fun i => (⟨S.argSort f i, Xs i⟩ : Sigma α) := rfl
  simp only [xDedList, List.ofFn_eq_map, List.filterMap_map, hcomp, List.filterMap_eq_map]


section Nodup

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **A well-formed system introduces each constraint variable once**, so its list of constraints
has no duplicate. -/
theorem nodup_xDedList {Γ : XSystem S α ι} (hwf : XSysWF Γ) : (xDedList Γ).Nodup := by
  induction hwf with
  | nil => exact List.nodup_nil
  | @snoc Δ it h hb hv hr ih =>
    rw [xDedList_append]
    refine List.Nodup.append ih ?_ fun p hp hq => ?_
    · cases it with
      | ded X t => exact List.nodup_singleton _
      | _ => exact List.nodup_nil
    cases it with
    | ded X t =>
      simp only [xDedList, List.filterMap_cons, List.filterMap_nil, XItem.dedVar,
        List.mem_singleton] at hq
      subst hq
      exact hb _ (XItem.mem_intro_of_bound (bound_of_dedVar rfl))
        (xBound_subset_xIntro _ (xDed_subset_xBound _ (mem_xDedList.mp hp)))
    | _ => exact absurd hq (by simp [xDedList, XItem.dedVar])

end Nodup

section Steps

variable [DecidableEq (Sigma α)]

/-- **The order of the constraints bounds their arities**: a constraint standing before another has
no greater arity, the arity being the number of parameters standing before it. This is the bridge
between the list order and the levels that finding 112's argument crosses — `Coalesce` keeps the
constraint that comes first *because* that one has the smaller arity. -/
theorem dedLevel?_le_of_pair_sublist : ∀ (Γ : XSystem S α ι), (xDedList Γ).Nodup →
    ∀ {p q : Sigma α}, [p, q].Sublist (xDedList Γ) →
      ∃ a b, dedLevel? Γ p = some a ∧ dedLevel? Γ q = some b ∧ a ≤ b := by
  intro Γ
  induction Γ with
  | nil => exact fun _ _ _ h => absurd h (by simp [xDedList])
  | cons it rest ih =>
    intro hnd p q h
    by_cases hd : ∃ r, XItem.dedVar it = some r
    · obtain ⟨r, hr⟩ := hd
      have hpar : XItem.par it = none := by cases it <;> simp_all [XItem.dedVar, XItem.par]
      have hlist : xDedList (it :: rest) = r :: xDedList rest := by
        rw [xDedList, List.filterMap_cons, hr, xDedList]
      rw [hlist] at hnd h
      have hrout : r ∉ xDedList rest := (List.nodup_cons.mp hnd).1
      have hndrest : (xDedList rest).Nodup := (List.nodup_cons.mp hnd).2
      rcases List.sublist_cons_iff.mp h with hsub | ⟨L, hL, hsub⟩
      · -- both stand after this constraint
        have hp : p ∈ xDedList rest := hsub.subset (List.mem_cons_self ..)
        have hq : q ∈ xDedList rest := hsub.subset (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        obtain ⟨a, b, ha, hb, hab⟩ := ih hndrest hsub
        refine ⟨a, b, ?_, ?_, hab⟩
        · refine (dedLevel?_cons_of_none ?_ hpar rest).trans ha
          rw [hr]
          intro hc
          obtain rfl : r = p := by simpa using hc
          exact hrout hp
        · refine (dedLevel?_cons_of_none ?_ hpar rest).trans hb
          rw [hr]
          intro hc
          obtain rfl : r = q := by simpa using hc
          exact hrout hq
      · -- `p` *is* this constraint, so its arity is the least there is
        rw [List.cons.injEq] at hL
        obtain ⟨rfl, hLq⟩ := hL
        have hq : q ∈ xDedList rest := by
          rw [← hLq] at hsub
          exact hsub.subset (List.mem_cons_self ..)
        obtain ⟨b, hb⟩ := dedLevel?_isSome_of_mem rest q (mem_xDedList.mp hq)
        refine ⟨0, b, dedLevel?_cons_of_dedVar hr rest, ?_, Nat.zero_le b⟩
        refine (dedLevel?_cons_of_none ?_ hpar rest).trans hb
        rw [hr]
        intro hc
        obtain rfl : p = q := by simpa using hc
        exact hrout hq
    · have hnone : XItem.dedVar it = none := by
        cases it <;> simp_all [XItem.dedVar]
      have hlist : xDedList (it :: rest) = xDedList rest := by
        rw [xDedList, List.filterMap_cons, hnone, xDedList]
      rw [hlist] at hnd h
      obtain ⟨a, b, ha, hb, hab⟩ := ih hnd h
      cases hp : XItem.par it with
      | none =>
        exact ⟨a, b, by rw [dedLevel?_cons_of_none (by rw [hnone]; simp) hp, ha],
          by rw [dedLevel?_cons_of_none (by rw [hnone]; simp) hp, hb], hab⟩
      | some w =>
        refine ⟨a + 1, b + 1, ?_, ?_, by omega⟩
        · cases it <;> simp_all [XItem.par, XItem.dedVar, dedLevel?_cons_pub]
        · cases it <;> simp_all [XItem.par, XItem.dedVar, dedLevel?_cons_pub]

/-- **The same, read on `ar` itself.** -/
theorem dedLevel_le_of_pair_sublist {Γ : XSystem S α ι} (hnd : (xDedList Γ).Nodup)
    {p q : Sigma α} (h : [p, q].Sublist (xDedList Γ)) : dedLevel Γ p ≤ dedLevel Γ q := by
  obtain ⟨a, b, ha, hb, hab⟩ := dedLevel?_le_of_pair_sublist Γ hnd h
  rw [dedLevel, dedLevel, ha, hb]
  exact hab

/-- **What `Coalesce` does to the list of constraints**: it deletes the later of the two, and its
record points that one at the earlier — which is the one case where a constraint's image sits
somewhere else in the list (finding 112). -/
theorem xDedList_coalesce {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ}
    {t : Val S α ι τ} :
    xDedList (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)))
      = xDedList Γ₁ ++ (⟨τ, X₁⟩ : Sigma α) :: (xDedList Γ₂ ++ xDedList Γ₃) := by
  rw [xDedList_xSubstSo]
  simp only [xDedList_append, xDedList_cons_ded,
    xDedList_cons_of_none (rfl : XItem.dedVar (XItem.solSo X₂ (Term.var X₁)) = none)]

/-- **What `Imitate` does**: it replaces one constraint by its block, **at that constraint's own
position**. -/
theorem xDedList_imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)} :
    xDedList (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂))
      = xDedList Γ₁ ++ (List.ofFn fun i => (⟨S.argSort f i, Xs i⟩ : Sigma α)) ++ xDedList Γ₂ := by
  rw [xDedList_xSubstSo]
  simp only [xDedList_append, xDedList_ofFn_ded,
    xDedList_cons_of_none
      (rfl : XItem.dedVar (XItem.solSo X (Term.app f hf fun i => Term.var (Xs i))) = none)]

/-- **And what `Project` does**: it deletes one, its record pointing it at a recipe rather than at
another constraint. -/
theorem xDedList_project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {M : Term S α τ}
    {xs : List (Sigma α)} :
    xDedList (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)
        ++ xRecordsFo (ι := ι) xs Term.idSubst)
      = xDedList Γ₁ ++ xDedList Γ₂ := by
  rw [xDedList_append, xDedList_xRecordsFo, List.append_nil, xDedList_xSubstSo]
  simp only [xDedList_append,
    xDedList_cons_of_none (rfl : XItem.dedVar (XItem.solSo X M) = none)]

/-- **The run's own constraints come last in their zone** — finding 112's second invariant. `K` is
the list of constraints being tracked; anything else of the same arity stands *after* them, which is
what keeps `Coalesce`, which prefers the constraint that comes first, from preferring one the run
created. -/
def XDedAfter (K : List (Sigma α)) (Γ : XSystem S α ι) : Prop :=
  ∀ p ∈ K, ∀ q ∈ xDedList Γ, q ∉ K → dedLevel Γ q = dedLevel Γ p →
    [p, q].Sublist (xDedList Γ)

/-! ### What a `Context` rule's block does to the list of constraints

The step that opens a phase inserts its block at the **end of an arity zone** (finding 111), and
that is what gives finding 112's second invariant at the step: the block's own constraints come last
among those of their arity, because the ones after the insertion point have a strictly greater one.
-/

/-- **The constraints a `Context-2` step leaves**: the old ones with the block's inserted at the
block's own place. -/
theorem xDedList_context₂ [Kinds S] {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {Γ₁ Γ₂ : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp : Subst S (Hole S α) α} {ctx' : Term S (Hole S α) τ₀} {μ : Subst S α α}
    {xs : List (Sigma α)} :
    xDedList (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ)
      = xDedList Γ₁ ++ xDedList (d.block₂ (ι := ι) Ys rcp ctx') ++ xDedList Γ₂ := by
  rw [xDedList_append, xDedList_xRecordsFo, List.append_nil, xDedList_xSubstFo,
    xDedList_append, xDedList_append]

/-- **The same for `Context-1`**, whose block holds one environment rule besides — no constraint,
so the list of constraints reads the same. -/
theorem xDedList_context₁ [Kinds S] {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l)
    {Γ₁ Γ₂ : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp rcp' : Subst S (Hole S α) α} {μ : Subst S α α} {xs : List (Sigma α)} :
    xDedList (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
      = xDedList Γ₁ ++ xDedList (d.block₁ (ι := ι) Ys rcp rcp' r) ++ xDedList Γ₂ := by
  rw [xDedList_append, xDedList_xRecordsFo, List.append_nil, xDedList_xSubstFo,
    xDedList_append, xDedList_append]

/-- **And the block's own constraints get the arity of the position it is inserted at.** -/
theorem dedLevel_context₂_fresh [Kinds S] {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {Γ₁ Γ₂ : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp : Subst S (Hole S α) α} {ctx' : Term S (Hole S α) τ₀} {μ : Subst S α α}
    {xs : List (Sigma α)}
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    {q₀ : Sigma (Hole S α)} (hq₀ : q₀ ∈ d.ys) :
    dedLevel (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ)
      (⟨q₀.1, Ys q₀⟩ : Sigma α) = nPars Γ₁ := by
  have hmem : (⟨q₀.1, Ys q₀⟩ : Sigma α) ∈ xDed (d.block₂ (ι := ι) Ys rcp ctx') := by
    refine mem_xDed_of_mem (t := fun _ => q₀.2) ?_
    rw [Decomp.block₂]
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨q₀, hq₀, rfl⟩))
  have hnot : (⟨q₀.1, Ys q₀⟩ : Sigma α) ∉ xDed Γ₁ := fun hc =>
    hYnew q₀ (List.mem_append_left _ hq₀) (mem_xVars_of_mem_xIntro
      (xBound_subset_xIntro _ (xDed_subset_xBound _ (by rw [xDed_append]; exact Or.inl hc))))
  rw [dedLevel_substFo_records]
  exact dedLevel_append_block (par_eq_none_of_mem_block₂ d) hnot hmem

/-- **And the same for `Context-1`'s block.** -/
theorem dedLevel_context₁_fresh [Kinds S] {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l)
    {Γ₁ Γ₂ : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp rcp' : Subst S (Hole S α) α} {μ : Subst S α α} {xs : List (Sigma α)}
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    {q₀ : Sigma (Hole S α)} (hq₀ : q₀ ∈ d.ys) :
    dedLevel (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
      (⟨q₀.1, Ys q₀⟩ : Sigma α) = nPars Γ₁ := by
  have hmem : (⟨q₀.1, Ys q₀⟩ : Sigma α) ∈ xDed (d.block₁ (ι := ι) Ys rcp rcp' r) := by
    refine mem_xDed_of_mem (t := fun _ => q₀.2) ?_
    rw [Decomp.block₁]
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨q₀, hq₀, rfl⟩))
  have hnot : (⟨q₀.1, Ys q₀⟩ : Sigma α) ∉ xDed Γ₁ := fun hc =>
    hYnew q₀ (List.mem_append_left _ hq₀) (mem_xVars_of_mem_xIntro
      (xBound_subset_xIntro _ (xDed_subset_xBound _ (by rw [xDed_append]; exact Or.inl hc))))
  rw [dedLevel_substFo_records]
  exact dedLevel_append_block (par_eq_none_of_mem_block₁ d) hnot hmem

/-- **So the block comes last in its arity zone** (finding 112's second invariant, at the step). The
constraints after the insertion point carry a strictly greater arity, which is what the position
buys (`exists_zone_end`), so an old constraint of the block's own arity stands before it. -/
theorem xDedAfter_context₂ [Kinds S] {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {Γ₁ Γ₂ : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp : Subst S (Hole S α) α} {ctx' : Term S (Hole S α) τ₀} {μ : Subst S α α}
    {xs : List (Sigma α)}
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p) :
    XDedAfter (xDedList (Γ₁ ++ Γ₂))
      (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) := by
  intro p hp q hq hqK hlev
  rw [xDedList_context₂] at hq ⊢
  -- `q` is one of the block's own constraints
  have hqb : q ∈ xDedList (d.block₂ (ι := ι) Ys rcp ctx') := by
    rcases List.mem_append.mp hq with hc | hc
    · rcases List.mem_append.mp hc with hd | hd
      · exact absurd (by rw [xDedList_append]; exact List.mem_append_left _ hd) hqK
      · exact hd
    · exact absurd (by rw [xDedList_append]; exact List.mem_append_right _ hc) hqK
  obtain ⟨q₀, hq₀, rfl⟩ : ∃ q₀ ∈ d.ys, q = (⟨q₀.1, Ys q₀⟩ : Sigma α) := by
    obtain ⟨jt, hjt, hdv⟩ := List.mem_filterMap.mp hqb
    obtain ⟨q₀, hq₀, rfl⟩ := dedVar_of_mem_block₂ d jt hjt q hdv
    exact ⟨q₀, hq₀, rfl⟩
  -- so `p` has the block's arity, and the constraints after the block have more
  rw [dedLevel_context₂_fresh d hYnew hq₀,
    dedLevel_context₂ d hYnew (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _
      (xDed_subset_xBound _ (mem_xDedList.mp hp))))] at hlev
  have hp₁ : p ∈ xDedList Γ₁ := by
    rw [xDedList_append] at hp
    rcases List.mem_append.mp hp with hc | hc
    · exact hc
    · have hgt := hzone p (mem_xDedList.mp hc)
      omega
  exact pair_sublist_of_mem hp₁ hqb

/-- **And `Context-1`'s block comes last in its zone too.** -/
theorem xDedAfter_context₁ [Kinds S] {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l)
    {Γ₁ Γ₂ : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp rcp' : Subst S (Hole S α) α} {μ : Subst S α α} {xs : List (Sigma α)}
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p) :
    XDedAfter (xDedList (Γ₁ ++ Γ₂))
      (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) := by
  intro p hp q hq hqK hlev
  rw [xDedList_context₁] at hq ⊢
  have hqb : q ∈ xDedList (d.block₁ (ι := ι) Ys rcp rcp' r) := by
    rcases List.mem_append.mp hq with hc | hc
    · rcases List.mem_append.mp hc with hd | hd
      · exact absurd (by rw [xDedList_append]; exact List.mem_append_left _ hd) hqK
      · exact hd
    · exact absurd (by rw [xDedList_append]; exact List.mem_append_right _ hc) hqK
  obtain ⟨q₀, hq₀, rfl⟩ : ∃ q₀ ∈ d.ys, q = (⟨q₀.1, Ys q₀⟩ : Sigma α) := by
    obtain ⟨jt, hjt, hdv⟩ := List.mem_filterMap.mp hqb
    obtain ⟨q₀, hq₀, rfl⟩ := dedVar_of_mem_block₁ d jt hjt q hdv
    exact ⟨q₀, hq₀, rfl⟩
  rw [dedLevel_context₁_fresh d hYnew hq₀,
    dedLevel_context₁ d hYnew (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _
      (xDed_subset_xBound _ (mem_xDedList.mp hp))))] at hlev
  have hp₁ : p ∈ xDedList Γ₁ := by
    rw [xDedList_append] at hp
    rcases List.mem_append.mp hp with hc | hc
    · exact hc
    · have hgt := hzone p (mem_xDedList.mp hc)
      omega
  exact pair_sublist_of_mem hp₁ hqb

end Steps

section Rule

variable [DecidableEq (Sigma α)] {Γ : XSystem S α ι}

/-- **A rule of `Φ^S` is a rule of the frame.** -/
theorem xRule_of_mem_xFactsStrat {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}
    (h : (⟨τ, M, t⟩ : XFact S α ι) ∈ xFactsStrat Γ) : XRule Γ M t := by
  obtain ⟨it, hit, -, hfact⟩ := h
  have hmem : (⟨τ, M, t⟩ : XFact S α ι) ∈ xFacts Term.idSubst (dsubstVars S α ι) Γ :=
    List.mem_map.mpr ⟨it, hit, hfact⟩
  obtain ⟨N, u, rfl, hu, hit'⟩ := mem_xFacts_iff.mp hmem
  rw [Val.isubst_dsubstVars] at hu
  subst hu
  rw [Term.subst_id]
  exact hit'

/-- **The variables the assignment is asked to keep clear of**: those the system does not mention,
and those its equations **bind**. -/
def XRcAway (Γ : XSystem S α ι) (p : Sigma α) : Prop :=
  p ∉ xVars Γ ∨ ∃ Zs ∈ xBinders Γ, p ∈ Zs

/-- **And the assignment keeps clear of them**: each is its own recipe, and no *other* variable's
recipe mentions it.

This is the encoding's reading of the thesis' convention that `dom(λ)` is the second-order
variables the system has *introduced*, and it is the one thing the equation a `Context` step
records needs of the pair that `RcOk` does not give — `RcOk` constrains the assignment at the
**parameters** only, while that equation is the first in the development to bind anything and its
binders are fresh (finding 80). It is carried as a side condition of `lem:comp_prio`'s `Context`
branch rather than as a ninth condition the whole pre-resolution layer would have to maintain. It
subsumes `XPhaseOkBut.avoids`, and an initial system satisfies it with the identity. -/
def XRcOff (Γ : XSystem S α ι) (rc : Subst S α α) : Prop :=
  ∀ p : Sigma α, XRcAway Γ p →
    rc p.1 p.2 = Term.var p.2 ∧ ∀ q : Sigma α, q ≠ p → p ∉ (rc q.1 q.2).varFinset

/-- **So the assignment avoids any list of variables it keeps clear of**, which is what an
equation's binders are — whether the system already had the equation or the step records it with
fresh ones. The reading is stated at a predicate so that it serves at both systems of a step. -/
theorem soAvoids_of_rcOff {rc : Subst S α α} {P : Sigma α → Prop}
    (hoff : ∀ p : Sigma α, P p → rc p.1 p.2 = Term.var p.2 ∧
      ∀ q : Sigma α, q ≠ p → p ∉ (rc q.1 q.2).varFinset)
    {Zs : List (Sigma α)} (hZs : ∀ p ∈ Zs, P p) : SoAvoids rc Zs :=
  ⟨fun p hp => (hoff p (hZs p hp)).1,
    fun υ y hy q hq hc =>
      (hoff q (hZs q hc)).2 ⟨υ, y⟩ (fun hceq => hy (by rw [hceq]; exact hc)) hq⟩

end Rule

section Shape

variable [Kinds S] [DecidableEq (Sigma α)] [Nonempty ι] [Subsingleton ι]

/-- **Why a system fails to be pre-resolved**, in the shape the rules read: either a constraint
asks for an application, or two constraints ask for the same variable. This is Lemma 4.8's hard
half (`xVarRhs_of_not_xStep`, `xDisj_of_not_xStep`) read forwards — there the conclusion was that
some rule applies, here it is the data the rule applies to, because the rule the *solution* dictates
is not the one the syntax offers. -/
theorem exists_dec_of_not_preResolved {Γ : XSystem S α ι} (hwf : XSysWF Γ)
    (hres : ¬ XPreResolved Γ) :
    (∃ (Γ₁ Γ₂ : XSystem S α ι) (τ : S.Srt) (X : α τ) (f : S.Op) (hf : S.resSort f = τ)
      (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)),
        Γ = Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) ∨
      ∃ (Γ₁ Γ₂ Γ₃ : XSystem S α ι) (τ : S.Srt) (X₁ X₂ : α τ) (t : Val S α ι τ),
        Γ = Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) ∧
          (⟨τ, X₁⟩ : Sigma α) ≠ ⟨τ, X₂⟩ := by
  classical
  by_cases hvar : ∀ it ∈ Γ, XItem.VarRhs it
  · -- every constraint asks for a variable, so it is the disjointness that fails
    refine Or.inr ?_
    obtain ⟨Γ₁, Γ₂, Γ₃, it, it', hdec, hdisj⟩ : ∃ (Γ₁ Γ₂ Γ₃ : XSystem S α ι) (it it' : XItem S α ι),
        Γ = Γ₁ ++ it :: (Γ₂ ++ it' :: Γ₃) ∧ ¬ Disjoint (XItem.covered it) (XItem.covered it') := by
      by_contra hc
      refine hres ⟨hvar, fun Γ₁ Γ₂ Γ₃ it it' hdec => ?_⟩
      by_contra hd
      exact hc ⟨Γ₁, Γ₂, Γ₃, it, it', hdec, hd⟩
    have hmem : it ∈ Γ := by
      rw [hdec]
      exact List.mem_append_right _ (List.mem_cons_self ..)
    have hmem' : it' ∈ Γ := by
      rw [hdec]
      exact List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..)))
    obtain ⟨p, hp, hp'⟩ := Set.not_disjoint_iff.mp hdisj
    -- a covered variable makes both items constraints, and on the same variable
    cases it with
    | ded X₁ t₁ =>
      cases it' with
      | ded X₂ t₂ =>
        obtain ⟨x₁, rfl⟩ := hvar _ hmem
        obtain ⟨x₂, rfl⟩ := hvar _ hmem'
        have hx₁ : p = (⟨_, x₁⟩ : Sigma α) := by
          simp only [XItem.covered, Val.vars, Set.mem_iUnion, Term.varFinset_var,
            Finset.coe_singleton, Set.mem_singleton_iff, exists_const] at hp
          exact hp
        have hx₂ : p = (⟨_, x₂⟩ : Sigma α) := by
          simp only [XItem.covered, Val.vars, Set.mem_iUnion, Term.varFinset_var,
            Finset.coe_singleton, Set.mem_singleton_iff, exists_const] at hp'
          exact hp'
        obtain ⟨rfl, hxv⟩ := Sigma.mk.injEq .. ▸ hx₁.symm.trans hx₂
        obtain rfl : x₁ = x₂ := by simpa using hxv
        exact ⟨Γ₁, Γ₂, Γ₃, _, X₁, X₂, _, hdec, fun hc =>
          hwf.bound_ne hdec (p := ⟨_, X₁⟩) rfl (by rw [XItem.bound, ← hc])⟩
      | _ => simp [XItem.covered] at hp'
    | _ => simp [XItem.covered] at hp
  · -- some constraint asks for an application
    refine Or.inl ?_
    obtain ⟨it, hit, hnv⟩ : ∃ it ∈ Γ, ¬ XItem.VarRhs it := by
      by_contra hc
      exact hvar fun it hit => not_not.mp fun hn => hc ⟨it, hit, hn⟩
    obtain ⟨Γ₁, Γ₂, rfl⟩ := List.append_of_mem hit
    cases it with
    | ded X t =>
      cases ht : t (Classical.arbitrary ι) with
      | var x =>
        exact absurd ⟨x, funext fun i => by
          rw [Subsingleton.elim i (Classical.arbitrary ι), ht]⟩ hnv
      | app f hf us =>
        refine ⟨Γ₁, Γ₂, _, X, f, hf, fun i _ => us i, ?_⟩
        have hshape : t = fun j => Term.app f hf fun i => (fun _ : ι => us i) j := by
          funext j
          rw [Subsingleton.elim j (Classical.arbitrary ι), ht]
        rw [hshape]
    | _ => exact absurd trivial hnv

/-- **And then it has a constraint on something it leaves unresolved.** This is what makes
Corollary 4.27's bound on the arities say anything: on a *pre-resolved* system `vnps` is empty and
the bound is vacuous, which is why the restricted frame's emptiness is asked only of a system a
pre-resolution rule can still fire on. -/
theorem xVnps_nonempty_of_not_preResolved {Γ : XSystem S α ι} (hwf : XSysWF Γ)
    (hres : ¬ XPreResolved Γ) : (xVnps Γ).Nonempty := by
  rcases exists_dec_of_not_preResolved hwf hres with
    ⟨Γ₁, Γ₂, τ, X, f, hf, ts, rfl⟩ | ⟨Γ₁, Γ₂, Γ₃, τ, X₁, X₂, t, rfl, hne⟩
  · have hit : XItem.ded X (fun j => Term.app f hf fun i => ts i j)
        ∈ Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂ :=
      List.mem_append_right _ (List.mem_cons_self ..)
    refine ⟨⟨τ, X⟩, mem_xVnps.mpr ⟨_, hit, Or.inl (Or.inl ⟨X, hit, fun x hc => ?_⟩)⟩⟩
    exact absurd (congrFun hc (Classical.arbitrary ι)) (by simp)
  · have hit₁ : XItem.ded X₁ t ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) :=
      List.mem_append_right _ (List.mem_cons_self ..)
    have hit₂ : XItem.ded X₂ t ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) :=
      List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_cons_self ..)))
    exact ⟨⟨τ, X₁⟩, mem_xVnps.mpr ⟨t, hit₁,
      Or.inl (Or.inr ⟨X₁, X₂, hit₁, hit₂, fun hc => hne (by rw [hc])⟩)⟩⟩

end Shape

section Utils

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {weak : Bool}
  {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **A well-formed system has one constraint per variable.** -/
theorem eq_of_ded_mem {Γ : XSystem S α ι} (hwf : XSysWF Γ) {τ : S.Srt} {x : α τ}
    {s₀ s₁ : Val S α ι τ} (h₀ : XItem.ded x s₀ ∈ Γ) (h₁ : XItem.ded x s₁ ∈ Γ) : s₀ = s₁ := by
  obtain ⟨Δ₁, Δ₂, rfl⟩ := List.append_of_mem h₀
  obtain ⟨hA, hB⟩ := not_mem_xDed_of_dedVar (it := XItem.ded x s₀) hwf rfl
  rcases List.mem_append.mp h₁ with hj | hj
  · have h2 : (⟨τ, x⟩ : Sigma α) ∈ xDed Δ₁ := List.mem_map.mpr ⟨_, hj, rfl⟩
    exact absurd h2 hA
  · rcases List.mem_cons.mp hj with heq | hj
    · exact (by simpa using heq : s₁ = s₀).symm
    · have h2 : (⟨τ, x⟩ : Sigma α) ∈ xDed Δ₂ := List.mem_map.mpr ⟨_, hj, rfl⟩
      exact absurd h2 hB

/-- **A well-formed system records each variable once.** -/
theorem eq_of_solSo_mem {Γ : XSystem S α ι} (hwf : XSysWF Γ) {τ : S.Srt} {x : α τ}
    {M₁ M₂ : Term S α τ} (h₁ : XItem.solSo x M₁ ∈ Γ) (h₂ : XItem.solSo x M₂ ∈ Γ) : M₁ = M₂ := by
  have heq := eq_of_bound_eq hwf h₁ h₂ (p := (⟨τ, x⟩ : Sigma α)) rfl rfl
  simpa using heq

/-- **And a variable it constrains is not one it has resolved.** -/
theorem not_solSo_of_ded_mem {Γ : XSystem S α ι} (hwf : XSysWF Γ) {τ : S.Srt} {x : α τ}
    {s : Val S α ι τ} {M : Term S α τ} (hd : XItem.ded x s ∈ Γ) : XItem.solSo x M ∉ Γ := by
  intro hc
  have heq := eq_of_bound_eq hwf hd hc (p := (⟨τ, x⟩ : Sigma α)) rfl rfl
  exact absurd heq (by simp)

/-- **Nor one it publishes.** -/
theorem not_solSo_of_pub_mem {Γ : XSystem S α ι} (hwf : XSysWF Γ) {τ : S.Srt} {w : α τ}
    {M : Term S α τ} (hp : (XItem.pub w : XItem S α ι) ∈ Γ) : XItem.solSo w M ∉ Γ := by
  intro hc
  have heq := eq_of_bound_eq hwf hp hc (p := (⟨τ, w⟩ : Sigma α)) rfl rfl
  exact absurd heq (by simp)

/-- **A well-formed system introduces each variable once**: two of its items that introduce the
same variable are the same item. This is the `intro` reading of `eq_of_bound_eq`, which the
equations need — they introduce the variables they bind without binding them. -/
theorem eq_of_intro_mem {Γ : XSystem S α ι} (hwf : XSysWF Γ) {it jt : XItem S α ι} {p : Sigma α}
    (hit : it ∈ Γ) (hjt : jt ∈ Γ) (hi : p ∈ XItem.intro it) (hj : p ∈ XItem.intro jt) :
    it = jt := by
  obtain ⟨Δ₁, Δ₂, hdec⟩ := List.append_of_mem hit
  obtain ⟨h1, h2⟩ := not_mem_xIntro_of_intro (hdec ▸ hwf) hi
  rcases List.mem_append.mp (hdec ▸ hjt) with hj' | hj'
  · exact absurd (mem_xIntro_of_mem hj' hj) h1
  · rcases List.mem_cons.mp hj' with heq | hj'
    · exact heq.symm
    · exact absurd (mem_xIntro_of_mem hj' hj) h2

/-- **A parameter is not a variable the system has resolved.** -/
theorem not_solSo_of_mem_xPars {Γ : XSystem S α ι} (hwf : XSysWF Γ) {τ : S.Srt} {x : α τ}
    (hq : (⟨τ, x⟩ : Sigma α) ∈ xPars Γ) {M : Term S α τ} : XItem.solSo x M ∉ Γ := by
  intro hM
  obtain ⟨it, hit, hpar⟩ := List.mem_map.mp hq
  have hb : XItem.bound it = some (⟨τ, x⟩ : Sigma α) := by
    cases it <;> simp_all [XItem.par, XItem.bound]
  have heq := eq_of_bound_eq hwf hit hM hb (p := (⟨τ, x⟩ : Sigma α)) rfl
  rw [heq] at hpar
  exact absurd hpar (by simp [XItem.par])

/-- **Nor is a variable it constrains.** -/
theorem not_solSo_of_mem_xDed {Γ : XSystem S α ι} (hwf : XSysWF Γ) {τ : S.Srt} {x : α τ}
    (hq : (⟨τ, x⟩ : Sigma α) ∈ xDed Γ) {M : Term S α τ} : XItem.solSo x M ∉ Γ := by
  obtain ⟨it, hit, hd⟩ := List.mem_map.mp hq
  obtain ⟨s, rfl⟩ := exists_val_of_dedVar hd
  exact not_solSo_of_ded_mem hwf hit

/-- **A record's recipe mentions only parameters and constraint variables.** -/
theorem varFinset_subset_of_solSo_mem {Γ : XSystem S α ι} (hwf : XSysWF Γ) {τ : S.Srt} {X : α τ}
    {M : Term S α τ} (hit : XItem.solSo X M ∈ Γ) : ↑M.varFinset ⊆ xPars Γ ∪ xDed Γ := by
  obtain ⟨A, B, hdec⟩ := List.append_of_mem hit
  obtain ⟨-, -, hr⟩ := hwf.at_pos hdec
  refine hr.2.trans fun q hq => ?_
  rcases hq with hq | hq
  · exact Or.inl (by rw [hdec, xPars_append]; exact Or.inl hq)
  · exact Or.inr (by rw [hdec, xDed_append]; exact Or.inl hq)

/-- **A variable an equation binds is none of the system's own**: not a parameter, not a
constraint's, and not one the system has resolved. -/
theorem not_mem_of_mem_binders {Γ : XSystem S α ι} (hwf : XSysWF Γ) {Zs : List (Sigma α)}
    {τ : S.Srt} {A B : Term S α τ} (hit : XItem.eqn Zs A B ∈ Γ) {q : Sigma α} (hq : q ∈ Zs) :
    q ∉ xPars Γ ∧ q ∉ xDed Γ ∧ ∀ M : Term S α q.1, XItem.solSo q.2 M ∉ Γ := by
  have hqi : q ∈ XItem.intro (XItem.eqn Zs A B : XItem S α ι) := hq
  refine ⟨fun hc => ?_, fun hc => ?_, fun M hc => ?_⟩
  · obtain ⟨jt, hjt, hpar⟩ := List.mem_map.mp hc
    have hb : XItem.bound jt = some q := by cases jt <;> simp_all [XItem.par, XItem.bound]
    have heq := eq_of_intro_mem hwf hjt hit (XItem.mem_intro_of_bound hb) hqi
    rw [heq] at hpar
    exact absurd hpar (by simp [XItem.par])
  · obtain ⟨jt, hjt, hd⟩ := List.mem_map.mp hc
    have heq := eq_of_intro_mem hwf hjt hit
      (XItem.mem_intro_of_bound (bound_of_dedVar hd)) hqi
    rw [heq] at hd
    exact absurd hd (by simp [XItem.dedVar])
  · exact absurd (eq_of_intro_mem hwf hc hit
      (XItem.mem_intro_of_bound (p := q) rfl) hqi) (by simp)

/-- **And no recipe of a well-formed system mentions a variable the system has resolved**: a
recipe reads the parameters and the constraints of its own prefix, and an equation's own binders. -/
theorem not_solSo_of_mem_recipeVars {Γ : XSystem S α ι} (hwf : XSysWF Γ) {it : XItem S α ι}
    (hit : it ∈ Γ) {τ : S.Srt} {x : α τ} (hx : (⟨τ, x⟩ : Sigma α) ∈ XItem.recipeVars it)
    {M : Term S α τ} : XItem.solSo x M ∉ Γ := by
  obtain ⟨A, B, hdec⟩ := List.append_of_mem hit
  obtain ⟨-, -, hr⟩ := hwf.at_pos hdec
  have hmonoP : xPars A ⊆ xPars Γ := by
    rw [hdec, xPars_append]
    exact Set.subset_union_left
  have hmonoD : xDed A ⊆ xDed Γ := by
    rw [hdec, xDed_append]
    exact Set.subset_union_left
  have hcase : ∀ q : Sigma α, q ∈ xPars A ∪ xDed A → ∀ P : Term S α q.1,
      XItem.solSo q.2 P ∉ Γ := by
    intro q hq P
    rcases hq with hq | hq
    · exact not_solSo_of_mem_xPars hwf (hmonoP hq)
    · exact not_solSo_of_mem_xDed hwf (hmonoD hq)
  cases it with
  | know M' t => exact hcase _ (hr.2 hx) M
  | solSo Y M' => exact hcase _ (hr.2 hx) M
  | eqn Zs M' N' =>
    rcases hx with hx | hx
    · rcases hr.1.2 hx with h | h
      · exact hcase _ h M
      · intro hM
        exact absurd (eq_of_intro_mem hwf hit hM h
          (XItem.mem_intro_of_bound (p := (⟨τ, x⟩ : Sigma α)) rfl)) (by simp)
    · rcases hr.2.2 hx with h | h
      · exact hcase _ h M
      · intro hM
        exact absurd (eq_of_intro_mem hwf hit hM h
          (XItem.mem_intro_of_bound (p := (⟨τ, x⟩ : Sigma α)) rfl)) (by simp)
  | _ => exact absurd hx (by simp [XItem.recipeVars])

/-- **An assignment that satisfies a system is legal at every constraint variable**: the thesis'
`maxpar(Xλ) ≤ ar(X)`, which is what says `λ` is well formed. -/
theorem maxpar_le_dedLevel_of_xSatBy {Γ : XSystem S α ι} (hwf : XSysWF Γ)
    (hsat : XSatBy E R weak rc lv Γ) {p : Sigma α} (hp : p ∈ xDed Γ) :
    maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p := by
  obtain ⟨τ, x⟩ := p
  obtain ⟨it, hit, hd⟩ := List.mem_map.mp hp
  obtain ⟨s, rfl⟩ := exists_val_of_dedVar hd
  obtain ⟨Δ₁, Δ₂, hdec⟩ := List.append_of_mem hit
  obtain ⟨hleg, -⟩ := hsat.ok_of_eq hdec
  have hXA : (⟨τ, x⟩ : Sigma α) ∉ xDed Δ₁ := (not_mem_xDed_of_dedVar (hdec ▸ hwf) rfl).1
  have hsub : ↑(rc τ x).varFinset ⊆ xPars Δ₁ := hleg.2
  rw [hdec, dedLevel_append_ded hXA]
  refine (subset_xPars_iff_maxpar_le (hsub.trans ?_)).mp hsub
  rw [xPars_append]
  exact Set.subset_union_left

/-- **A record's condition, read off satisfaction.** -/
theorem eq_subst_of_solSo_mem {Γ : XSystem S α ι} (hsat : XSatBy E R weak rc lv Γ) {τ : S.Srt}
    {X : α τ} {M : Term S α τ} (hit : XItem.solSo X M ∈ Γ) : rc τ X = M.subst rc := by
  obtain ⟨Δ₁, Δ₂, hdec⟩ := List.append_of_mem hit
  exact hsat.ok_of_eq hdec

/-- **And its recipes are legal**: public terms over the parameters. -/
theorem recipeIn_of_xSatBy {Γ : XSystem S α ι} (hsat : XSatBy E R weak rc lv Γ)
    {p : Sigma α} (hp : p ∈ xDed Γ) : RecipeIn (xPars Γ) (rc p.1 p.2) := by
  obtain ⟨τ, x⟩ := p
  obtain ⟨it, hit, hd⟩ := List.mem_map.mp hp
  obtain ⟨s, rfl⟩ := exists_val_of_dedVar hd
  obtain ⟨Δ₁, Δ₂, hdec⟩ := List.append_of_mem hit
  obtain ⟨hleg, -⟩ := hsat.ok_of_eq hdec
  refine ⟨hleg.1, hleg.2.trans ?_⟩
  rw [hdec, xPars_append]
  exact Set.subset_union_left

/-- **A variable the assignment keeps clear of is none of the three kinds the system introduces**:
not a parameter, not a constraint, and not one the records have resolved. For a variable the system
does not mention this is immediate; for an equation's binder it is §4.1's freshness convention,
read off well-formedness. -/
theorem not_mem_of_rcAway {Γ : XSystem S α ι} (hwf : XSysWF Γ) {p : Sigma α}
    (hp : XRcAway Γ p) : p ∉ xPars Γ ∧ p ∉ xDed Γ ∧ p ∉ xSolvedSo Γ := by
  rcases hp with hp | ⟨Zs, hZs, hpZ⟩
  · refine ⟨fun hc => hp (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _
      (xPars_subset_xBound _ hc))), fun hc => hp (mem_xVars_of_mem_xIntro
      (xBound_subset_xIntro _ (xDed_subset_xBound _ hc))), fun hc => hp ?_⟩
    obtain ⟨it, hit, hs⟩ := List.mem_map.mp hc
    exact mem_xVars_of_mem_xIntro (xBound_subset_xIntro _
      (List.mem_map.mpr ⟨it, hit, bound_of_solvedSo hs⟩))
  · exact ⟨not_mem_xPars_of_binder hwf hZs hpZ, not_mem_xDed_of_binder hwf hZs hpZ,
      not_mem_xSolvedSo_of_binder hwf hZs hpZ⟩

/-- **And so is what the records have fixed**: a record's own recipe is legal where it stands, so
what the assignment puts at a variable `σ` has resolved is closed over the parameters too. -/
theorem recipeIn_of_mem_xSolvedSo {Γ : XSystem S α ι} (hwf : XSysWF Γ)
    (hsat : XSatBy E R weak rc lv Γ) (hrc : RcOk rc Γ)
    {p : Sigma α} (hp : p ∈ xSolvedSo Γ) : RecipeIn (xPars Γ) (rc p.1 p.2) := by
  obtain ⟨τ, x⟩ := p
  obtain ⟨it, hit, hd⟩ := List.mem_map.mp hp
  obtain ⟨M, rfl⟩ : ∃ M : Term S α τ, it = XItem.solSo x M := by
    cases it with
    | solSo X M =>
      simp only [XItem.solvedSo, Option.some.injEq] at hd
      obtain ⟨rfl, hX⟩ := Sigma.mk.injEq .. ▸ hd
      obtain rfl : X = x := eq_of_heq hX
      exact ⟨M, rfl⟩
    | _ => exact absurd hd (by simp [XItem.solvedSo])
  obtain ⟨Δ₁, Δ₂, hdec⟩ := List.append_of_mem hit
  have hok : rc τ x = M.subst rc := hsat.ok_of_eq hdec
  obtain ⟨-, -, hleg⟩ := hwf.at_pos hdec
  have hmono : xPars Δ₁ ∪ xDed Δ₁ ⊆ xPars Γ ∪ xDed Γ := by
    rw [hdec]
    intro r hr
    rcases hr with hr | hr
    · exact Or.inl (by rw [xPars_append]; exact Or.inl hr)
    · exact Or.inr (by rw [xDed_append]; exact Or.inl hr)
  rw [hok]
  refine recipeIn_subst hleg.1 fun q hq => ?_
  rcases hmono (hleg.2 (Finset.mem_coe.mpr hq)) with hqp | hqd
  · rw [hrc q hqp]
    exact ⟨pubTerm_var _, fun r hr => by
      obtain rfl : r = q := by simpa using hr
      exact hqp⟩
  · exact recipeIn_of_xSatBy hsat hqd

/-! ### Trimming the assignment to where the system reads it

The thesis' `λ` is a substitution, so its domain is a *set*: the second-order variables the system
has introduced, and nothing else. Here `rc` is a total function, so that convention has to be
imposed — and `XRcOff` is what imposes it. The point of this section is that it costs nothing: an
assignment may always be trimmed to the identity away from the three places `XItemOk` reads it
(`XSatBy.congr_rc_of_dom`), and the trimmed one satisfies the convention. So `XRcOff` is not a
hypothesis the `Context` branch has to be given after all (finding 80). -/

/-- **The assignment may be taken to be the identity away from where the system reads it.** It is
read at a constraint's own variable, at a record's own variable and at the recipes the items carry,
and a well-formed system keeps all three inside its parameters, its constraints and the variables
its own equations bind (`XSysWF.recipeVars_subset`). Trimming it elsewhere leaves the solution, the
legality and the arity bound where they were — and the recipes of `Φ^S` with them, which is what
makes the measure the same — while the trimmed assignment satisfies `XRcOff`.

The two clauses hold for the two kinds of variable `XRcAway` names, and for different reasons. A
variable the system does not mention is outside the trimmed domain, so it is its own recipe; and a
recipe of the trimmed domain lives on the parameters (`recipeIn_of_xSatBy`,
`recipeIn_of_mem_xSolvedSo`) or is a variable's own, so it cannot name it. An equation's binder may
well be inside the domain — an equation is allowed to name its own binders — and there both clauses
are the avoidance the pair already satisfies. -/
theorem exists_rcOff_of_satBy {Γ : XSystem S α ι} (hwf : XSysWF Γ) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R weak rc lv Γ)
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → SoAvoids rc Zs) :
    ∃ rc' : Subst S α α, (∀ p ∈ XRcDom Γ, rc' p.1 p.2 = rc p.1 p.2) ∧
      RcOk rc' Γ ∧ XSatBy E R weak rc' lv Γ ∧ XRcOff Γ rc' := by
  classical
  refine ⟨fun υ y => if (⟨υ, y⟩ : Sigma α) ∈ XRcDom Γ then rc υ y else Term.var y,
    fun p hp => by simp only [hp, ite_true], fun p hp => ?_, ?_, ?_⟩
  · -- a parameter is its own recipe either way
    simp only [mem_xRcDom_of_mem_xPars hp, ite_true]
    exact hrc p hp
  · refine XSatBy.congr_rc_of_dom
      (fun p hp => by simp only [mem_xRcDom_of_mem_xDed hp, ite_true])
      (fun p hp => by simp only [mem_xRcDom_of_mem_xSolvedSo hp, ite_true])
      (fun jt hjt p hp => by simp only [mem_xRcDom_of_mem_recipeVars hjt hp, ite_true]) hsat
  -- a recipe the system reads lives on the parameters, or is the variable's own
  have hvars : ∀ q ∈ XRcDom Γ, ∀ p ∈ (rc q.1 q.2).varFinset, p ∈ xPars Γ ∨ p = q := by
    intro q hq p hp
    rcases hq with ((hq | hq) | hq) | ⟨jt, hjt, hq⟩
    · rw [hrc q hq, Term.varFinset_var, Finset.mem_singleton] at hp
      exact Or.inr (by rw [hp])
    · exact Or.inl ((recipeIn_of_xSatBy hsat hq).2 (Finset.mem_coe.mpr hp))
    · exact Or.inl ((recipeIn_of_mem_xSolvedSo hwf hsat hrc hq).2 (Finset.mem_coe.mpr hp))
    rcases hwf.recipeVars_subset hjt hq with hq' | ⟨Zs, ⟨υ, A, B, hZs⟩, hqZ⟩
    · rcases hq' with hq' | hq'
      · rw [hrc q hq', Term.varFinset_var, Finset.mem_singleton] at hp
        exact Or.inr (by rw [hp])
      · exact Or.inl ((recipeIn_of_xSatBy hsat hq').2 (Finset.mem_coe.mpr hp))
    · rw [(havoid Zs υ A B hZs).1 q hqZ, Term.varFinset_var, Finset.mem_singleton] at hp
      exact Or.inr (by rw [hp])
  intro p hpaway
  obtain ⟨hppar, -, -⟩ := not_mem_of_rcAway hwf hpaway
  refine ⟨?_, fun q hqne hq => ?_⟩
  · -- the variable's own recipe: outside the domain it is itself, and a binder is itself anyway
    by_cases hpD : p ∈ XRcDom Γ
    · simp only [hpD, ite_true]
      rcases hpaway with hp | ⟨Zs, ⟨υ, A, B, hZs⟩, hpZ⟩
      · exact absurd (mem_xVars_of_mem_xRcDom hpD) hp
      · exact (havoid Zs υ A B hZs).1 p hpZ
    · simp only [hpD, ite_false]
  · -- and no other recipe names it
    by_cases hqD : q ∈ XRcDom Γ
    · simp only [hqD, ite_true] at hq
      rcases hvars q hqD p hq with h | h
      · exact hppar h
      · exact hqne h.symm
    · simp only [hqD, ite_false, Term.varFinset_var, Finset.mem_singleton] at hq
      exact hqne (by rw [hq])

/-- **In particular they are closed**: every variable they mention is a parameter. -/
theorem varFinset_subset_xPars_of_xSatBy {Γ : XSystem S α ι} (hsat : XSatBy E R weak rc lv Γ)
    {p : Sigma α} (hp : p ∈ xDed Γ) : ↑(rc p.1 p.2).varFinset ⊆ xPars Γ :=
  (recipeIn_of_xSatBy hsat hp).2

/-- **So they ask for no constraint's arity**: the thesis' `maxar(Xλ) = 0`. -/
theorem maxar_eq_zero_of_xSatBy {Γ : XSystem S α ι} (hwf : XSysWF Γ)
    (hsat : XSatBy E R weak rc lv Γ) {p : Sigma α} (hp : p ∈ xDed Γ) :
    maxar Γ (rc p.1 p.2) = 0 := by
  refine Nat.le_zero.mp (Finset.sup_le fun q hq => ?_)
  exact le_of_eq (dedLevel_eq_zero_of_not_mem
    (hwf.not_mem_xDed (varFinset_subset_xPars_of_xSatBy hsat hp (Finset.mem_coe.mpr hq))))

end Utils

/-! ## The system of equations the constraints are -/

section SoSys

/-- A substitution instance is a variable only where the term already was one. -/
theorem eq_var_of_subst_eq_var {σ : Subst S α α} {τ : S.Srt} {M : Term S α τ} {y : α τ}
    (h : M.subst σ = Term.var y) : ∃ z : α τ, M = Term.var z ∧ σ τ z = Term.var y := by
  cases M with
  | var z => exact ⟨z, rfl, h⟩
  | app f hf ts =>
    rw [Term.subst_app] at h
    exact absurd h (by simp)

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α}
  {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The constraints of a system, read as a system of second-order equations**, with the uses of
one environment rule left open at a variable `X₀` fresh for the system. The assignment solves it;
no right-hand side is a variable the system constrains, because the rules' recipes are not
second-order variables (`XStrat`); each right-hand side is a public term over the parameters, the
constraint variables and the hole; and filling the hole with any recipe that deduces the rule's
value from the other rules gives each constraint's condition back, under whichever assignment
solves the system so filled. -/
theorem exists_soSys_discard {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {M₀ : Term S α τ₀}
    {t₀ : Val S α ι τ₀} {X₀ : α τ₀}
    (hwf : XSysWF (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂))
    (hstrat : XStrat (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂))
    (hrc : RcOk rc (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂))
    (hX₀ : (⟨τ₀, X₀⟩ : Sigma α) ∉ xVars (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂))
    (hsat : XSatBy E R false rc lv (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂)) :
    ∃ U₀ : SoSys S α, U₀.vars = xDedList (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) ∧
      (U₀.substRhs (oneSubst X₀ M₀)).Solves rc ∧
      (∀ p ∈ U₀.vars, ∀ y : α p.1,
        (U₀.substRhs (oneSubst X₀ M₀)).rhs p.1 p.2 = Term.var y →
          (⟨p.1, y⟩ : Sigma α) ∉ U₀.vars) ∧
      (∀ p ∈ U₀.vars, RecipeIn (xPars (Γ₁ ++ Γ₂) ∪ xDed (Γ₁ ++ Γ₂) ∪ {(⟨τ₀, X₀⟩ : Sigma α)})
        (U₀.rhs p.1 p.2)) ∧
      ∀ (τ : S.Srt) (x : α τ) (s : Val S α ι τ),
        XItem.ded x s ∈ (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) →
        ∀ (rc' : Subst S α α) (N : Term S α τ₀), RcOk rc' (Γ₁ ++ Γ₂) →
          ((⟨τ₀, X₀⟩ : Sigma α) ∈ (U₀.rhs τ x).varFinset →
            XDed (xFacts rc' lv (Γ₁ ++ Γ₂)) (N.subst rc') (Val.isubst lv t₀)) →
          XDed (xFacts rc' lv (Γ₁ ++ Γ₂))
            (((U₀.rhs τ x).subst (oneSubst X₀ N)).subst rc') (Val.isubst lv s) := by
  classical
  have hpars : xPars (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) = xPars (Γ₁ ++ Γ₂) :=
    xPars_eq_of_par_none rfl Γ₁ Γ₂
  have hparsub : ∀ q : Sigma α, q ∈ xPars (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) →
      q ∈ xVars (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) := fun q hq =>
    mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xPars_subset_xBound _ hq))
  -- one context per constraint variable, chosen from that constraint's derivation
  have key : ∀ (τ : S.Srt) (x : α τ), ∃ C : Term S α τ,
      (⟨τ, x⟩ : Sigma α) ∈ xDed (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) →
        (C.subst (oneSubst X₀ M₀)).subst rc = rc τ x ∧
        (∀ y : α τ, C = Term.var y →
          (⟨τ, y⟩ : Sigma α) = ⟨τ₀, X₀⟩ ∨ (⟨τ, y⟩ : Sigma α) ∈ xPars (Γ₁ ++ Γ₂)) ∧
        RecipeIn (xPars (Γ₁ ++ Γ₂) ∪ xDed (Γ₁ ++ Γ₂) ∪ {(⟨τ₀, X₀⟩ : Sigma α)}) C ∧
        ∀ s : Val S α ι τ, XItem.ded x s ∈ (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) →
          ∀ (rc' : Subst S α α) (N : Term S α τ₀), RcOk rc' (Γ₁ ++ Γ₂) →
            ((⟨τ₀, X₀⟩ : Sigma α) ∈ C.varFinset →
              XDed (xFacts rc' lv (Γ₁ ++ Γ₂)) (N.subst rc') (Val.isubst lv t₀)) →
            XDed (xFacts rc' lv (Γ₁ ++ Γ₂)) ((C.subst (oneSubst X₀ N)).subst rc')
              (Val.isubst lv s) := by
    intro τ x
    by_cases hx : (⟨τ, x⟩ : Sigma α) ∈ xDed (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂)
    · obtain ⟨it, hit, hd⟩ := List.mem_map.mp hx
      obtain ⟨s, rfl⟩ := exists_val_of_dedVar hd
      obtain ⟨C, hC1, hC2, hC3, hC4⟩ :=
        exists_ctx_of_xDed hwf hstrat hrc hX₀ (xDed_of_xSatBy hsat hit)
      refine ⟨C, fun _ => ⟨hC1, hC2, hC3, fun s' hs' rc' N hrc' hN => ?_⟩⟩
      obtain rfl : s' = s := eq_of_ded_mem hwf hs' hit
      exact hC4 rc' N hrc' hN
    · exact ⟨Term.var x, fun hc => absurd hc hx⟩
  choose Crhs hCrhs using key
  refine ⟨⟨xDedList (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂), Crhs⟩, rfl, fun p hp => ?_, ?_,
    fun p hp => (hCrhs p.1 p.2 (mem_xDedList.mp hp)).2.2.1, ?_⟩
  · exact (hCrhs p.1 p.2 (mem_xDedList.mp hp)).1.symm
  · -- no right-hand side is a variable the system constrains
    rintro ⟨τ, x⟩ hp y hrhs
    obtain ⟨h1, h2, -⟩ := hCrhs τ x (mem_xDedList.mp hp)
    obtain ⟨z, hz, hσ⟩ := eq_var_of_subst_eq_var hrhs
    have hnotded : ∀ q : Sigma α, q ∈ xPars (Γ₁ ++ Γ₂) → q ∉ xDedList
        (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) := fun q hq hc =>
      hwf.not_mem_xDed (hpars ▸ hq) (mem_xDedList.mp hc)
    rcases h2 z hz with heq | hzpar
    · -- the hole: the right-hand side is the discarded rule's recipe, a parameter if a variable
      obtain rfl : τ = τ₀ := congrArg Sigma.fst heq
      have hzX : z = X₀ := by simpa using heq
      rw [hzX, oneSubst_self] at hσ
      have hstrat₀ : XRuleOk (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) M₀ t₀ :=
        hstrat _ (List.mem_append_right _ (List.mem_cons_self ..))
      exact hnotded ⟨_, y⟩ (hpars ▸ hstrat₀.1 y hσ)
    · -- a parameter: it is not the fresh variable, so the right-hand side is that parameter
      have hne : (⟨τ, z⟩ : Sigma α) ≠ ⟨τ₀, X₀⟩ := fun hc => hX₀ (hc ▸ hparsub _ (hpars ▸ hzpar))
      rw [oneSubst_of_ne X₀ M₀ z hne] at hσ
      have hzy : z = y := by simpa using hσ
      exact hnotded ⟨τ, y⟩ (hzy ▸ hzpar)
  · intro τ x s hit rc' N hrc' hN
    exact (hCrhs τ x (List.mem_map.mpr ⟨_, hit, rfl⟩)).2.2.2 s hit rc' N hrc' hN

end SoSys

/-! ## Transferring satisfaction to the new system

The two systems a `Discard` step relates have the same items but for one, and that one publishes
nothing, so a run can be transferred item by item: what reads the assignment is the constraints —
whose conditions have to be given, the frame having lost a rule — and the records, which the new
assignment must read as equations too. Everything else reads only the values.
-/

section Transfer

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α}
  {rc rc' : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **A run transferred to another system under another assignment.** The items are the same, and
the prefixes publish the same parameters; what has to be given is the constraints' conditions —
theirs is the only one that reads the frame — and the records', the new assignment having to read
them as equations too. -/
theorem xRunsFrom_transfer {Γ Γ' : XSystem S α ι}
    (hded : ∀ (τ : S.Srt) (X : α τ) (s : Val S α ι τ) (pre tail : XSystem S α ι),
      Γ' = pre ++ XItem.ded X s :: tail →
      XDed (xFacts rc lv Γ) (rc τ X) (Val.isubst lv s) →
      ↑(rc τ X).varFinset ⊆ xPars pre → XItemOk E R false rc' lv Γ' pre (XItem.ded X s))
    (hsolSo : ∀ (τ : S.Srt) (X : α τ) (M : Term S α τ) (pre tail : XSystem S α ι),
      Γ' = pre ++ XItem.solSo X M :: tail → rc τ X = M.subst rc → rc' τ X = M.subst rc') :
    ∀ {Δ pre pre' tail : XSystem S α ι}, xPars pre = xPars pre' → Γ' = pre' ++ Δ ++ tail →
      XRunsFrom E R false rc lv Γ pre Δ → XRunsFrom E R false rc' lv Γ' pre' Δ := by
  intro Δ
  induction Δ with
  | nil => intro _ _ _ _ _ _; exact trivial
  | cons it rest ih =>
    intro pre pre' tail hpars hsplit h
    have hsplit' : Γ' = pre' ++ it :: (rest ++ tail) := by
      rw [hsplit]
      simp
    refine ⟨?_, ih (pre := pre ++ [it]) (pre' := pre' ++ [it]) (tail := tail)
      (by simp [hpars]) ?_ h.2⟩
    · cases it with
      | ded X s => exact hded _ X s pre' _ hsplit' h.1.2 (hpars ▸ h.1.1.2)
      | solSo X M => exact hsolSo _ X M pre' _ hsplit' h.1
      | pub w => exact trivial
      | know M t => exact trivial
      | eqn Zs M M' => exact trivial
      | eq u v => exact h.1
      | neq u v => exact h.1
      | norm t => exact h.1
      | solFo x t => exact h.1
    · rw [hsplit]
      simp

/-- **Satisfaction from the constraints alone.** An assignment that fixes the parameters, derives
every constraint's value from the frame, and asks for no more parameters than the old one satisfies
the whole system — once it is patched at the variables the system has *resolved*, which no other
item notices because no recipe of a well-formed system mentions one. This is what the three rules
that rebuild their assignment end with; the thesis' "les autres contraintes étant satisfaites par
construction" (finding 47). -/
theorem exists_xSatBy_of_constraints {Γ : XSystem S α ι} {rc rc₁ : Subst S α α} (hwf : XSysWF Γ)
    (hsat : XSatBy E R false rc lv Γ) (hrc₁ : RcOk rc₁ Γ)
    (hded : ∀ (τ : S.Srt) (X : α τ) (s : Val S α ι τ), XItem.ded X s ∈ Γ →
      XDed (xFacts rc₁ lv Γ) (rc₁ τ X) (Val.isubst lv s))
    (hleg₁ : ∀ p ∈ xDed Γ, RecipeIn (xPars Γ) (rc₁ p.1 p.2))
    (hmax : ∀ p ∈ xDed Γ, maxpar Γ (rc₁ p.1 p.2) ≤ maxpar Γ (rc p.1 p.2)) :
    ∃ rc₂ : Subst S α α,
      (∀ (τ : S.Srt) (x : α τ), (∀ M : Term S α τ, XItem.solSo x M ∉ Γ) → rc₂ τ x = rc₁ τ x) ∧
      (∀ (τ : S.Srt) (x : α τ) (M : Term S α τ), XItem.solSo x M ∈ Γ → rc₂ τ x = M.subst rc₁) ∧
      RcOk rc₂ Γ ∧ XSatBy E R false rc₂ lv Γ := by
  classical
  -- the assignment, patched at the variables the system has resolved
  have hpatch : ∀ (τ : S.Srt) (x : α τ), ∃ P : Term S α τ,
      (∀ M : Term S α τ, XItem.solSo x M ∈ Γ → P = M.subst rc₁) ∧
        ((∀ M : Term S α τ, XItem.solSo x M ∉ Γ) → P = rc₁ τ x) := by
    intro τ x
    by_cases hx : ∃ M : Term S α τ, XItem.solSo x M ∈ Γ
    · obtain ⟨M, hM⟩ := hx
      refine ⟨M.subst rc₁, fun M' hM' => ?_, fun hc => absurd hM (hc M)⟩
      rw [eq_of_solSo_mem hwf hM' hM]
    · exact ⟨rc₁ τ x, fun M hM => absurd ⟨M, hM⟩ hx, fun _ => rfl⟩
  choose rc₂ hrec hnorec using hpatch
  -- no recipe of the system notices the patch
  have hfacts₂ : xFacts rc₂ lv Γ = xFacts rc₁ lv Γ :=
    xFacts_congr_rc fun it hit q hq =>
      hnorec q.1 q.2 fun P hP' => not_solSo_of_mem_recipeVars hwf hit hq hP'
  have hrcok₂ : RcOk rc₂ Γ := by
    intro q hq
    rw [hnorec q.1 q.2 fun M hM => not_solSo_of_mem_xPars hwf hq hM]
    exact hrc₁ q hq
  refine ⟨rc₂, hnorec, hrec, hrcok₂, ?_⟩
  -- the constraints hold at their own positions, and the records by construction
  have hded₂ : ∀ (τ : S.Srt) (X : α τ) (s : Val S α ι τ) (pre tail : XSystem S α ι),
      Γ = pre ++ XItem.ded X s :: tail →
      XDed (xFacts rc lv Γ) (rc τ X) (Val.isubst lv s) →
      ↑(rc τ X).varFinset ⊆ xPars pre →
      XItemOk E R false rc₂ lv Γ pre (XItem.ded X s) := by
    intro τ X s pre tail hsplit _ hlegold
    have hit : XItem.ded X s ∈ Γ := by
      rw [hsplit]
      exact List.mem_append_right _ (List.mem_cons_self ..)
    have hXd : (⟨τ, X⟩ : Sigma α) ∈ xDed Γ := List.mem_map.mpr ⟨_, hit, rfl⟩
    have hrc₂X : rc₂ τ X = rc₁ τ X :=
      hnorec τ X fun M hM => not_solSo_of_ded_mem hwf hit hM
    have hbr := subset_xPars_iff_maxpar_le (Γ₁ := pre) (Γ₂ := XItem.ded X s :: tail)
      (M := rc τ X) (hlegold.trans (by rw [xPars_append]; exact Set.subset_union_left))
    have hmaxold : maxpar (pre ++ XItem.ded X s :: tail) (rc τ X) ≤ nPars pre := hbr.mp hlegold
    have hvarsX : ↑(rc₂ τ X).varFinset ⊆ xPars (pre ++ XItem.ded X s :: tail) := by
      rw [hrc₂X, ← hsplit]
      exact (hleg₁ _ hXd).2
    refine ⟨⟨by rw [hrc₂X]; exact (hleg₁ _ hXd).1,
      (subset_xPars_iff_maxpar_le hvarsX).mpr ?_⟩, ?_⟩
    · rw [← hsplit] at hmaxold ⊢
      rw [hrc₂X]
      exact le_trans (hmax _ hXd) hmaxold
    · rw [hrc₂X, hfacts₂]
      exact hded τ X s hit
  have hsolSo₂ : ∀ (τ : S.Srt) (X : α τ) (M : Term S α τ) (pre tail : XSystem S α ι),
      Γ = pre ++ XItem.solSo X M :: tail → rc τ X = M.subst rc → rc₂ τ X = M.subst rc₂ := by
    intro τ X M pre tail hsplit _
    have hit : XItem.solSo X M ∈ Γ := by
      rw [hsplit]
      exact List.mem_append_right _ (List.mem_cons_self ..)
    rw [hrec τ X M hit]
    refine (Term.subst_congr fun q hq => ?_).symm
    exact hnorec q.1 q.2 fun P hP' =>
      not_solSo_of_mem_recipeVars hwf hit (Finset.mem_coe.mpr hq) hP'
  have h := xRunsFrom_transfer hded₂ hsolSo₂ (Δ := Γ) (pre := []) (pre' := []) (tail := [])
    rfl (by simp) hsat
  exact h

end Transfer

/-! ## The assignment a `Discard` step leaves

Everything is in place. The constraints of the system are a system of second-order equations with
the discarded rule at a hole (`exists_soSys_discard`); Lemma 4.18 solves the system with the
replacing recipe at the hole instead, and its conclusions say the new assignment agrees with the old
away from the constraints, leaves the two recipes alone, asks for no more parameters and invents no
variable. What is left is to read that back as satisfaction: each constraint's recipe derives its
value, by induction on the rank of the dependency the lemma's acyclicity gives — the induction is
needed because the replacing recipe may itself be a constraint's, which is how the progression lemma
uses `Discard`; each record is re-established by fiat, which no other item notices because no recipe
of a well-formed system mentions a variable the system has resolved; and the new recipes are legal
where the old ones were by the `maxpar` conclusion, read through `subset_xPars_iff_maxpar_le`.

The one thing the statement carries that the thesis does not is the fresh variable `X₀`: the hole
needs a name, and this encoding has no supply of fresh variables of its own.
-/

section Main

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α}
  {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The assignment survives a `Discard` step.** -/
theorem exists_xSatBy_discard {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {M₀ N : Term S α τ₀}
    {t₀ : Val S α ι τ₀} {X₀ : α τ₀}
    (hwf : XSysWF (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂))
    (hstrat : XStrat (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂))
    (hrc : RcOk rc (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂))
    (hX₀ : (⟨τ₀, X₀⟩ : Sigma α) ∉ xVars (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂))
    (hN : XRecipeOpen Γ₁ N) (hprec : XPrec (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) N M₀)
    (hM₀ : ∀ y : α τ₀, M₀ = Term.var y → (⟨τ₀, y⟩ : Sigma α) ∉ N.varFinset)
    (hded : XDed (xFactsSyn (Γ₁ ++ Γ₂)) N t₀)
    (hsat : XSatBy E R false rc lv (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂)) :
    ∃ rc' : Subst S α α, RcOk rc' (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) ∧
      XSatBy E R false rc' lv (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) ∧
      (∀ p : Sigma α, XEqv (xSubstSo rc' ([XItem.eqn [] N M₀] : XSystem S α ι))
        (rc' p.1 p.2) (rc p.1 p.2)) ∧
      (∀ p : Sigma α, maxpar (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) (rc' p.1 p.2)
        ≤ maxpar (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) (rc p.1 p.2)) ∧
      (∀ p : Sigma α, rc' p.1 p.2 ≠ rc p.1 p.2 →
        (⟨τ₀, M₀.subst rc⟩ : (υ : S.Srt) × Term S α υ) ∈ (rc p.1 p.2).subterms) ∧
      (∀ p ∈ xDed (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂),
        ↑(rc' p.1 p.2).varFinset ⊆ xPars (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂)) ∧
      (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
        (XItem.eqn Zs A B : XItem S α ι) ∈ (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) →
        SoAvoids rc Zs → SoAvoids rc' Zs) := by
  classical
  -- what the three systems share
  have hpars : xPars (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) = xPars (Γ₁ ++ Γ₂) :=
    xPars_eq_of_par_none rfl Γ₁ Γ₂
  have hpars' : xPars (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) = xPars (Γ₁ ++ Γ₂) :=
    xPars_eq_of_par_none rfl Γ₁ Γ₂
  have hdedeq : xDed (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) = xDed (Γ₁ ++ Γ₂) :=
    xDed_eq_of_dedVar_none rfl Γ₁ Γ₂
  have hlev : XLevelsOk (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) :=
    xLevelsOk_discard
  -- the replacing recipe reads the parameters and the constraints
  have hdedN : ∀ p ∈ N.varFinset, p ∉ xPars (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) →
      p ∈ xDed (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) := by
    intro p hp hppar
    rcases hN.2 (Finset.mem_coe.mpr hp) with h | h
    · refine absurd ?_ hppar
      rw [hpars, xPars_append]
      exact Or.inl h
    · rw [hdedeq, xDed_append]
      exact Or.inl h
  -- so the assignment is legal at its variables, in both readings Lemma 4.17 asks for
  have hlevelN : ∀ p ∈ N.varFinset, p ∉ xPars (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) →
      maxpar (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) (rc p.1 p.2)
        ≤ dedLevel (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) p := fun p hp hppar =>
    maxpar_le_dedLevel_of_xSatBy hwf hsat (hdedN p hp hppar)
  have harityN : ∀ p ∈ N.varFinset, p ∉ xPars (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) →
      maxar (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) (rc p.1 p.2)
        ≤ dedLevel (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) p := by
    intro p hp hppar
    rw [maxar_eq_zero_of_xSatBy hwf hsat (hdedN p hp hppar)]
    exact Nat.zero_le _
  -- Lemma 4.17: the replacing recipe needs no more parameters, and the discarded one's value is
  -- outside the images of its variables
  have hprec' : XPrec (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) (N.subst rc) (M₀.subst rc) :=
    hprec.subst hrc hlevelN harityN
  have hMN : ∀ p ∈ N.varFinset,
      (⟨τ₀, M₀.subst rc⟩ : (υ : S.Srt) × Term S α υ) ∉ (rc p.1 p.2).subterms :=
    not_mem_subterms_subst_of_xPrec hprec hM₀
      (fun y hy => (hstrat _ (List.mem_append_right _ (List.mem_cons_self ..))).1 y hy)
      hrc hlevelN
  -- the system of equations, and the assignment Lemma 4.18 builds
  obtain ⟨U₀, hvars, hsol, hnv, hlegrhs, hreinst⟩ := exists_soSys_discard hwf hstrat hrc hX₀ hsat
  obtain ⟨rc₁, hsol₁, hoff, hM₀eq, hNeq, hchange, hEqv, hmaxle, -⟩ :=
    SoSys.exists_solves_substRhs (X₀ := (⟨τ₀, X₀⟩ : Sigma α)) hsol hnv hMN
  have hnotv : ∀ q : Sigma α, q ∈ xPars (Γ₁ ++ Γ₂) → q ∉ U₀.vars := by
    intro q hq hc
    refine hwf.not_mem_xDed ?_ (mem_xDedList.mp (hvars ▸ hc))
    rw [hpars]
    exact hq
  have hrcΔ : RcOk rc₁ (Γ₁ ++ Γ₂) := by
    intro q hq
    rw [hoff q (hnotv q hq)]
    exact hrc q (by rw [hpars]; exact hq)
  have hrank : (U₀.substRhs (oneSubst X₀ N)).RankOk (U₀.substRhs (oneSubst X₀ N)).rank :=
    SoSys.rankOk_of_acyclic
      (SoSys.acyclic_substRhs (X₀ := (⟨τ₀, X₀⟩ : Sigma α)) (N := N) hsol hnv hMN)
  -- the hole's variable is not one of the replacing recipe's
  have hN' : RecipeIn (xPars (Γ₁ ++ Γ₂) ∪ xDed (Γ₁ ++ Γ₂)) N := by
    refine RecipeIn.mono ?_ hN
    intro q hq
    rcases hq with hq | hq
    · exact Or.inl (by rw [xPars_append]; exact Or.inl hq)
    · exact Or.inr (by rw [xDed_append]; exact Or.inl hq)
  -- each constraint's recipe is a legal recipe and derives its value, by induction on the rank
  have main : ∀ p ∈ U₀.vars,
      (∀ q ∈ U₀.vars, (U₀.substRhs (oneSubst X₀ N)).rank q
            < (U₀.substRhs (oneSubst X₀ N)).rank p →
          RecipeIn (xPars (Γ₁ ++ Γ₂)) (rc₁ q.1 q.2) ∧
            ∀ s : Val S α ι q.1, XItem.ded q.2 s ∈ (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) →
              XDed (xFacts rc₁ lv (Γ₁ ++ Γ₂)) (rc₁ q.1 q.2) (Val.isubst lv s)) →
      RecipeIn (xPars (Γ₁ ++ Γ₂)) (rc₁ p.1 p.2) ∧
        ∀ s : Val S α ι p.1, XItem.ded p.2 s ∈ (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) →
          XDed (xFacts rc₁ lv (Γ₁ ++ Γ₂)) (rc₁ p.1 p.2) (Val.isubst lv s) := by
    intro p hp ih
    have hrhsleg : RecipeIn (xPars (Γ₁ ++ Γ₂) ∪ xDed (Γ₁ ++ Γ₂))
        ((U₀.substRhs (oneSubst X₀ N)).rhs p.1 p.2) := by
      rw [SoSys.rhs_substRhs]
      refine recipeIn_subst (hlegrhs p hp).1 fun r hr => ?_
      by_cases hrX : r = (⟨τ₀, X₀⟩ : Sigma α)
      · rw [hrX, oneSubst_self]
        exact hN'
      · rw [oneSubst_of_ne X₀ N r.2 hrX]
        refine ⟨pubTerm_var _, fun q hq => ?_⟩
        obtain rfl : q = r := by simpa using hq
        rcases (hlegrhs p hp).2 hr with h | h
        · exact h
        · exact absurd (by simpa using h) hrX
    have hleg₁ : RecipeIn (xPars (Γ₁ ++ Γ₂)) (rc₁ p.1 p.2) := by
      rw [hsol₁ p hp]
      refine recipeIn_subst hrhsleg.1 fun q hq => ?_
      by_cases hqv : q ∈ U₀.vars
      · exact (ih q hqv (hrank p hp q hq hqv)).1
      · rcases hrhsleg.2 hq with h | h
        · rw [hoff q hqv, hrc q (by rw [hpars]; exact h)]
          refine ⟨pubTerm_var _, fun r hr => ?_⟩
          obtain rfl : r = q := by simpa using hr
          exact h
        · refine absurd ?_ hqv
          rw [hvars]
          exact mem_xDedList.mpr (by rw [hdedeq]; exact h)
    refine ⟨hleg₁, fun s hit => ?_⟩
    rw [hsol₁ p hp]
    refine hreinst p.1 p.2 s hit rc₁ N hrcΔ fun hX₀in => ?_
    refine XDed.inst_of_syn_of_cons hrcΔ (fun τ x s' hxN hit' => ?_) hded subset_rfl
    have hitΓ : XItem.ded x s' ∈ (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) := by
      rcases List.mem_append.mp hit' with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    have hxv : (⟨τ, x⟩ : Sigma α) ∈ U₀.vars := by
      rw [hvars]
      exact mem_xDedList.mpr (List.mem_map.mpr ⟨_, hitΓ, rfl⟩)
    have hqin : (⟨τ, x⟩ : Sigma α) ∈ ((U₀.substRhs (oneSubst X₀ N)).rhs p.1 p.2).varFinset := by
      rw [SoSys.rhs_substRhs, Term.varFinset_subst, Finset.mem_biUnion]
      exact ⟨⟨τ₀, X₀⟩, hX₀in, by rw [oneSubst_self]; exact hxN⟩
    exact (ih _ hxv (hrank p hp _ hqin hxv)).2 s' hitΓ
  have hall : ∀ n : ℕ, ∀ p ∈ U₀.vars, (U₀.substRhs (oneSubst X₀ N)).rank p ≤ n →
      RecipeIn (xPars (Γ₁ ++ Γ₂)) (rc₁ p.1 p.2) ∧
        ∀ s : Val S α ι p.1, XItem.ded p.2 s ∈ (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) →
          XDed (xFacts rc₁ lv (Γ₁ ++ Γ₂)) (rc₁ p.1 p.2) (Val.isubst lv s) := by
    intro n
    induction n with
    | zero =>
      intro p hp hrk
      exact main p hp fun q hq hlt => absurd (lt_of_lt_of_le hlt hrk) (Nat.not_lt_zero _)
    | succ n ih =>
      intro p hp hrk
      exact main p hp fun q hq hlt => ih q hq (by omega)
  have hP : ∀ p ∈ U₀.vars,
      RecipeIn (xPars (Γ₁ ++ Γ₂)) (rc₁ p.1 p.2) ∧
        ∀ s : Val S α ι p.1, XItem.ded p.2 s ∈ (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) →
          XDed (xFacts rc₁ lv (Γ₁ ++ Γ₂)) (rc₁ p.1 p.2) (Val.isubst lv s) :=
    fun p hp => hall _ p hp le_rfl
  -- the records: the new assignment reads them as equations by construction
  have hpatch : ∀ (τ : S.Srt) (x : α τ), ∃ P : Term S α τ,
      (∀ M : Term S α τ, XItem.solSo x M ∈ (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) → P = M.subst rc₁) ∧
        ((∀ M : Term S α τ, XItem.solSo x M ∉ (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂)) → P = rc₁ τ x) := by
    intro τ x
    by_cases hx : ∃ M : Term S α τ, XItem.solSo x M ∈ (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂)
    · obtain ⟨M, hM⟩ := hx
      refine ⟨M.subst rc₁, fun M' hM' => ?_, fun hc => absurd hM (hc M)⟩
      rw [eq_of_solSo_mem hwf hM' hM]
    · exact ⟨rc₁ τ x, fun M hM => absurd ⟨M, hM⟩ hx, fun _ => rfl⟩
  choose rc₂ hrec hnorec using hpatch
  -- the facts do not notice the patch
  have hfacts₂ : xFacts rc₂ lv (Γ₁ ++ Γ₂) = xFacts rc₁ lv (Γ₁ ++ Γ₂) := by
    refine xFacts_congr_rc fun it hit q hq => ?_
    have hitΓ : it ∈ (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) := by
      rcases List.mem_append.mp hit with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    exact hnorec q.1 q.2 fun P hP' => not_solSo_of_mem_recipeVars hwf hitΓ hq hP'
  -- the new recipes are legal where the old ones were
  have hmaxinput : maxpar (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) (N.subst rc)
      ≤ maxpar (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) (M₀.subst rc) := by
    rw [maxpar_congr_levels hlev, maxpar_congr_levels hlev]
    exact hprec'.1
  have hded₂ : ∀ (τ : S.Srt) (X : α τ) (s : Val S α ι τ) (pre tail : XSystem S α ι),
      (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) = pre ++ XItem.ded X s :: tail →
      XDed (xFacts rc lv (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂)) (rc τ X) (Val.isubst lv s) →
      ↑(rc τ X).varFinset ⊆ xPars pre →
      XItemOk E R false rc₂ lv (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) pre (XItem.ded X s) := by
    intro τ X s pre tail hsplit _ hlegold
    have hitΓ' : XItem.ded X s ∈ (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) := by
      rw [hsplit]
      exact List.mem_append_right _ (List.mem_cons_self ..)
    have hitΓ : XItem.ded X s ∈ (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) := by
      rcases List.mem_append.mp hitΓ' with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _
          ((List.mem_cons.mp h).resolve_left (by simp)))
    have hXv : (⟨τ, X⟩ : Sigma α) ∈ U₀.vars := by
      rw [hvars]
      exact mem_xDedList.mpr (List.mem_map.mpr ⟨_, hitΓ, rfl⟩)
    obtain ⟨hleg₁, hder₁⟩ := hP _ hXv
    have hrc₂X : rc₂ τ X = rc₁ τ X :=
      hnorec τ X fun M hM => not_solSo_of_ded_mem hwf hitΓ hM
    have hvarsX : ↑(rc₂ τ X).varFinset ⊆ xPars (pre ++ XItem.ded X s :: tail) := by
      rw [hrc₂X, ← hsplit, hpars']
      exact hleg₁.2
    have hbr := subset_xPars_iff_maxpar_le (Γ₁ := pre) (Γ₂ := XItem.ded X s :: tail)
      (M := rc τ X) (hlegold.trans (by rw [xPars_append]; exact Set.subset_union_left))
    have hmaxold : maxpar (pre ++ XItem.ded X s :: tail) (rc τ X) ≤ nPars pre := hbr.mp hlegold
    have hmaxnew : maxpar (pre ++ XItem.ded X s :: tail) (rc₂ τ X) ≤ nPars pre := by
      rw [← hsplit] at hmaxold ⊢
      rw [hrc₂X]
      exact le_trans (hmaxle hmaxinput ⟨τ, X⟩) hmaxold
    refine ⟨⟨by rw [hrc₂X]; exact hleg₁.1,
      (subset_xPars_iff_maxpar_le hvarsX).mpr hmaxnew⟩, ?_⟩
    rw [hrc₂X, xFacts_cons_of_fact_none rfl Γ₁ Γ₂, hfacts₂]
    exact hder₁ s hitΓ
  have hsolSo₂ : ∀ (τ : S.Srt) (X : α τ) (M : Term S α τ) (pre tail : XSystem S α ι),
      (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) = pre ++ XItem.solSo X M :: tail →
      rc τ X = M.subst rc → rc₂ τ X = M.subst rc₂ := by
    intro τ X M pre tail hsplit _
    have hitΓ' : XItem.solSo X M ∈ (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) := by
      rw [hsplit]
      exact List.mem_append_right _ (List.mem_cons_self ..)
    have hitΓ : XItem.solSo X M ∈ (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) := by
      rcases List.mem_append.mp hitΓ' with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _
          ((List.mem_cons.mp h).resolve_left (by simp)))
    rw [hrec τ X M hitΓ]
    refine (Term.subst_congr fun q hq => ?_).symm
    exact hnorec q.1 q.2 fun P hP' =>
      not_solSo_of_mem_recipeVars hwf hitΓ (Finset.mem_coe.mpr hq) hP'
  -- the new assignment is related to the old one by the equation the step records
  have hM₀vars : ∀ q ∈ M₀.varFinset, rc₂ q.1 q.2 = rc₁ q.1 q.2 := fun q hq =>
    hnorec q.1 q.2 fun P hP' => not_solSo_of_mem_recipeVars hwf
      (List.mem_append_right _ (List.mem_cons_self ..)) (Finset.mem_coe.mpr hq) hP'
  have hNvars : ∀ q ∈ N.varFinset, rc₂ q.1 q.2 = rc₁ q.1 q.2 := by
    intro q hq
    refine hnorec q.1 q.2 fun P hP' => ?_
    rcases hN.2 (Finset.mem_coe.mpr hq) with h | h
    · exact not_solSo_of_mem_xPars hwf (by rw [hpars, xPars_append]; exact Or.inl h) hP'
    · exact not_solSo_of_mem_xDed hwf (by rw [hdedeq, xDed_append]; exact Or.inl h) hP'
  have hM₀eq₂ : M₀.subst rc₂ = M₀.subst rc := by rw [Term.subst_congr hM₀vars, hM₀eq]
  have hNeq₂ : N.subst rc₂ = N.subst rc := by rw [Term.subst_congr hNvars, hNeq]
  have hinput : XEqv (xSubstSo rc₂ ([XItem.eqn [] N M₀] : XSystem S α ι))
      (M₀.subst rc) (N.subst rc) := by
    have h := XEqv.step (Γ := xSubstSo rc₂ ([XItem.eqn [] N M₀] : XSystem S α ι)) (Zs := [])
      (M := N.subst rc₂) (N := M₀.subst rc₂)
      (List.mem_map.mpr ⟨XItem.eqn [] N M₀, List.mem_singleton_self _, rfl⟩) Term.idSubst
      fun υ y _ => rfl
    rw [Term.subst_id, Term.subst_id, hM₀eq₂, hNeq₂] at h
    exact h.symm
  have hEqv₂ : ∀ p : Sigma α, XEqv (xSubstSo rc₂ ([XItem.eqn [] N M₀] : XSystem S α ι))
      (rc₂ p.1 p.2) (rc p.1 p.2) := by
    intro p
    by_cases hres : ∃ M : Term S α p.1, XItem.solSo p.2 M ∈ (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂)
    · obtain ⟨M, hM⟩ := hres
      rw [hrec p.1 p.2 M hM, eq_subst_of_solSo_mem hsat hM]
      exact XEqv.subst_congr_of_vars fun q _ => hEqv hinput q
    · rw [hnorec p.1 p.2 fun M hM => hres ⟨M, hM⟩]
      exact hEqv hinput p
  have hmax₂ : ∀ p : Sigma α, maxpar (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) (rc₂ p.1 p.2)
      ≤ maxpar (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) (rc p.1 p.2) := by
    intro p
    by_cases hres : ∃ M : Term S α p.1, XItem.solSo p.2 M ∈ (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂)
    · obtain ⟨M, hM⟩ := hres
      rw [hrec p.1 p.2 M hM, eq_subst_of_solSo_mem hsat hM]
      exact maxpar_subst_le_subst fun q _ => hmaxle hmaxinput q
    · rw [hnorec p.1 p.2 fun M hM => hres ⟨M, hM⟩]
      exact hmaxle hmaxinput p
  have hchange₂ : ∀ p : Sigma α, rc₂ p.1 p.2 ≠ rc p.1 p.2 →
      (⟨τ₀, M₀.subst rc⟩ : (υ : S.Srt) × Term S α υ) ∈ (rc p.1 p.2).subterms := by
    intro p hne
    by_cases hres : ∃ M : Term S α p.1, XItem.solSo p.2 M ∈ (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂)
    · obtain ⟨M, hM⟩ := hres
      rw [hrec p.1 p.2 M hM, eq_subst_of_solSo_mem hsat hM] at hne
      rw [eq_subst_of_solSo_mem hsat hM]
      have hex : ∃ q ∈ M.varFinset, rc₁ q.1 q.2 ≠ rc q.1 q.2 := by
        by_contra hc
        push Not at hc
        exact hne (Term.subst_congr hc)
      obtain ⟨q, hq, hqne⟩ := hex
      exact Term.subterms_subset (mem_subterms_of_mem_varFinset (σ := rc) hq) (hchange q hqne)
    · rw [hnorec p.1 p.2 fun M hM => hres ⟨M, hM⟩] at hne
      exact hchange p hne
  -- the new recipes are closed, which is what says the new assignment is well formed
  have hclosed : ∀ p ∈ xDed (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂),
      ↑(rc₂ p.1 p.2).varFinset ⊆ xPars (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) := by
    intro p hp
    have hpv : p ∈ U₀.vars := by
      rw [hvars]
      exact mem_xDedList.mpr hp
    obtain ⟨it, hit, hd⟩ := List.mem_map.mp hp
    obtain ⟨s, rfl⟩ := exists_val_of_dedVar hd
    rw [hnorec p.1 p.2 fun M hM => not_solSo_of_ded_mem hwf hit hM, hpars]
    exact (hP p hpv).1.2
  -- and they avoid the variables the equations bind, as the old ones did
  have havoid₂ : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) →
      SoAvoids rc Zs → SoAvoids rc₂ Zs := by
    intro Zs υ A B hit hav
    -- a variable of `xPars Γ` is not one of the binders
    have hnotZ : ∀ q : Sigma α, q ∈ xPars (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) → q ∉ Zs := by
      intro q hq hc
      exact (not_mem_of_mem_binders hwf hit hc).1 hq
    refine ⟨fun q hq => ?_, fun υ' y hy r hr => ?_⟩
    · obtain ⟨hqp, hqd, hqs⟩ := not_mem_of_mem_binders hwf hit hq
      rw [hnorec q.1 q.2 fun M hM => hqs M hM,
        hoff q fun hc => hqd (mem_xDedList.mp (hvars ▸ hc))]
      exact hav.1 q hq
    · -- the image of a variable outside the binders mentions none of them
      by_cases hres : ∃ M : Term S α υ', XItem.solSo y M ∈ (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂)
      · obtain ⟨M, hM⟩ := hres
        rw [hrec υ' y M hM, Term.varFinset_subst, Finset.mem_biUnion] at hr
        obtain ⟨q, hqM, hr⟩ := hr
        rcases varFinset_subset_of_solSo_mem hwf hM (Finset.mem_coe.mpr hqM) with hq | hq
        · rw [hoff q fun hc => hwf.not_mem_xDed hq (mem_xDedList.mp (hvars ▸ hc)),
            hrc q hq, Term.varFinset_var, Finset.mem_singleton] at hr
          exact hnotZ r (hr ▸ hq)
        · refine hnotZ r ?_
          refine hclosed q hq ?_
          rw [hnorec q.1 q.2 fun P hP' => not_solSo_of_mem_xDed hwf hq hP']
          exact Finset.mem_coe.mpr hr
      · rw [hnorec υ' y fun M hM => hres ⟨M, hM⟩] at hr
        by_cases hyv : (⟨υ', y⟩ : Sigma α) ∈ U₀.vars
        · refine hnotZ r ?_
          refine hclosed ⟨υ', y⟩ (mem_xDedList.mp (hvars ▸ hyv)) ?_
          rw [hnorec υ' y fun M hM => hres ⟨M, hM⟩]
          exact Finset.mem_coe.mpr hr
        · rw [hoff ⟨υ', y⟩ hyv] at hr
          exact hav.2 υ' y hy r hr
  -- and so the new system is satisfied
  refine ⟨rc₂, fun q hq => ?_, ?_, hEqv₂, hmax₂, hchange₂, hclosed, havoid₂⟩
  · have hq' : q ∈ xPars (Γ₁ ++ Γ₂) := by rw [← hpars']; exact hq
    rw [hnorec q.1 q.2 fun M hM => not_solSo_of_mem_xPars hwf (by rw [hpars]; exact hq') hM]
    exact hrcΔ q hq'
  · have hp₁ : xPars ([XItem.know M₀ t₀] : XSystem S α ι) = ∅ :=
      xPars_eq_empty fun it hit => by rw [List.mem_singleton.mp hit]; rfl
    have hp₂ : xPars ([XItem.eqn [] N M₀] : XSystem S α ι) = ∅ :=
      xPars_eq_empty fun it hit => by rw [List.mem_singleton.mp hit]; rfl
    rw [XSatBy, XRunsFrom_append, XRunsFrom_cons] at hsat
    rw [XSatBy, XRunsFrom_append, XRunsFrom_cons]
    refine ⟨xRunsFrom_transfer hded₂ hsolSo₂ (pre := []) (pre' := [])
      (tail := XItem.eqn [] N M₀ :: Γ₂) rfl (by simp) hsat.1, trivial, ?_⟩
    refine xRunsFrom_transfer hded₂ hsolSo₂ (pre := [] ++ Γ₁ ++ [XItem.know M₀ t₀])
      (pre' := [] ++ Γ₁ ++ [XItem.eqn [] N M₀]) (tail := []) ?_ (by simp) hsat.2.2
    simp [xPars_append, hp₁, hp₂]

/-! ## The measure, read at the assignment the step leaves

`Procedure/Reduce.lean` compares the measure for an assignment that does not move, which is what the
other priority rules have. `Discard`'s does move, and the third component is the one that notices:
`lem:rfun` in its general form (`rFun_le_of_step'`) takes exactly the three conclusions Lemma 4.18
gives — the two assignments related by the recorded equation, the new one needing no more
parameters, and it having moved only where the equation reaches.
-/

/-- **A rule of `Φ^S` mentions only parameters and constraint variables.** -/
theorem varFinset_subset_of_mem_xFactsStrat {Γ : XSystem S α ι} (hwf : XSysWF Γ)
    {q : XFact S α ι} (hq : q ∈ xFactsStrat Γ) : ↑(q.2.1).varFinset ⊆ xPars Γ ∪ xDed Γ := by
  obtain ⟨it, hit, -, hfact⟩ := hq
  obtain ⟨A, B, hdec⟩ := List.append_of_mem hit
  obtain ⟨-, -, hr⟩ := hwf.at_pos hdec
  cases it with
  | @know τ' M u =>
    have hf : some (⟨τ', (M.subst Term.idSubst,
        Val.isubst (dsubstVars S α ι) u)⟩ : XFact S α ι) = some q := hfact
    simp only [Option.some.injEq] at hf
    subst hf
    rw [Term.subst_id]
    refine hr.2.trans fun r hr' => ?_
    rcases hr' with hr' | hr'
    · exact Or.inl (by rw [hdec, xPars_append]; exact Or.inl hr')
    · exact Or.inr (by rw [hdec, xDed_append]; exact Or.inl hr')
  | _ => exact absurd hfact (by simp [XItem.fact])

/-- **`Discard` does not raise the third component, read at the assignment it leaves.** This is
`lem:rfun` in its general form, and the progression lemma reads it off the step as well as the
measure. -/
theorem rFun_le_discard' {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {M₀ N : Term S α τ₀}
    {t₀ : Val S α ι τ₀} {rc' : Subst S α α}
    (hfin : RFinite (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) rc lv)
    (hfin' : RFinite (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) rc' lv)
    (hFvars : ∀ q ∈ xFactsStrat (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂), ↑(q.2.1).varFinset
      ⊆ xPars (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) ∪ xDed (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂))
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) →
      SoAvoids rc Zs ∧ SoAvoids rc' Zs)
    (hpars : RcOk rc (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂))
    (hpars' : RcOk rc' (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂))
    (hwf : ∀ p ∈ xDed (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂),
      maxpar (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) (rc p.1 p.2)
        ≤ dedLevel (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) p)
    (hwf' : ∀ p ∈ xDed (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂),
      maxpar (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) (rc' p.1 p.2)
        ≤ dedLevel (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) p)
    (hNM : maxpar (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) (N.subst rc)
      ≤ maxpar (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) (M₀.subst rc))
    (heqv : ∀ p : Sigma α, XEqv (xSubstSo rc' ([XItem.eqn [] N M₀] : XSystem S α ι))
      (rc' p.1 p.2) (rc p.1 p.2))
    (hmaxpar : ∀ p : Sigma α, maxpar (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) (rc' p.1 p.2)
      ≤ maxpar (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) (rc p.1 p.2))
    (hchange : ∀ p : Sigma α, rc' p.1 p.2 ≠ rc p.1 p.2 →
      (⟨τ₀, M₀.subst rc⟩ : (υ : S.Srt) × Term S α υ) ∈ (rc p.1 p.2).subterms) :
    (rFun (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) rc' lv ≤ rFun (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) rc lv) ∧
      ∀ (k : ℕ) (Ψ : XSystem S α ι),
        (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
          (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ →
          (XItem.eqn Zs A B : XItem S α ι) ∈ Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) →
        ∀ (υ : S.Srt) (u : Val S α ι υ),
          rStar (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) rc' lv
              (xFactsBelow (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) k)
              ((Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂).filter XItem.isEqn) u
            ⊆ quadSubst Term.idSubst Term.idSubst ''
                rStar (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) rc lv
                  (xFactsBelow (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) k) Ψ u := by
  classical
  have hf := forall₂_replace (Γ₁ := Γ₁) (Γ₂ := Γ₂) (it := XItem.know M₀ t₀)
    (it' := (XItem.eqn [] N M₀ : XItem S α ι)) rfl rfl
  have hpar : ∀ q : Sigma α, parLevel (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) q
      = parLevel (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) q :=
    fun q => parLevel_forall₂ (List.Forall₂.imp (fun _ _ h => h.1) hf) q
  have hdedlev : ∀ q : Sigma α, dedLevel (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) q
      = dedLevel (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) q := fun q => dedLevel_forall₂ hf q
  -- the assignment has moved only where the recorded equation reaches
  have hmove : ∀ p : Sigma α, rc' p.1 p.2 ≠ rc p.1 p.2 →
      maxparEqns (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) (xSubstSo rc ([XItem.eqn [] N M₀] : XSystem S α ι))
        ≤ maxpar (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) (rc p.1 p.2) := by
    intro p hne
    have h2 : maxpar (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) (M₀.subst rc)
        ≤ maxpar (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) (rc p.1 p.2) :=
      maxpar_le_of_mem_subterms (hchange p hne)
    rw [xSubstSo, List.map_cons, List.map_nil, maxparEqns_cons, maxparEqns_nil, XItem.substSo,
      XItem.maxparEqn]
    omega
  -- the rules of the new system are the rules of the old one
  have hfacts : xFactsStrat (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂)
      ⊆ xFactsSubst₂ Term.idSubst Term.idSubst (xFactsStrat (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂)) := by
    rw [xFactsSubst₂_id]
    rintro q ⟨it, hit, hstrat, hfact⟩
    refine ⟨it, ?_, (xItem_totStratOk_congr hpar hdedlev it).mp hstrat, hfact⟩
    rcases List.mem_append.mp hit with hj | hj
    · exact List.mem_append_left _ hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact absurd hfact (by simp [XItem.fact])
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hj)
  -- and the equations of the new system are the old ones and the one the step records
  have hnew : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ₁ ++ XItem.know M₀ t₀ :: Γ₂ ∨
        (XItem.eqn Zs A B : XItem S α ι) = XItem.eqn [] N M₀ →
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂ := by
    rintro Zs υ A B (hk | heq)
    · rcases List.mem_append.mp hk with hk | hk
      · exact List.mem_append_left _ hk
      rcases List.mem_cons.mp hk with heq' | hk
      · exact absurd heq' (by simp)
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hk)
    · rw [heq]
      exact List.mem_append_right _ (List.mem_cons_self ..)
  refine ⟨rFun_le_of_step' (ρ := Term.idSubst) (μ := Term.idSubst)
    (Ψ₀ := ([XItem.eqn [] N M₀] : XSystem S α ι)) xLevelsOk_discard hfin hfin' rfl
    (compFo_id lv) (fun _ _ _ _ => rfl) heqv hmaxpar hmove havoid hFvars hpars hwf hpars' hwf'
    hfacts ?_, fun k Ψ hΨ υ u => ?_⟩
  · intro Zs υ A B hmem
    rw [xSubstSo_id] at hmem
    rcases List.mem_append.mp hmem with hj | hj
    · exact hnew Zs υ A B (Or.inr (List.mem_singleton.mp hj))
    · exact hnew Zs υ A B (Or.inl hj)
  -- the same inclusion, at the restricted frame and the equations the phase carries
  · refine rStar_le_of_step (ρ := Term.idSubst) (μ := Term.idSubst)
      (Ψ₀ := ([XItem.eqn [] N M₀] : XSystem S α ι)) xLevelsOk_discard rfl
      (compFo_id lv) (fun _ _ _ _ => rfl) heqv hmaxpar hmove
      (fun Zs υ A B hit => havoid Zs υ A B (hΨ Zs υ A B hit))
      (fun q hq => xTotStrat_of_mem_xFactsStrat hq.1) (fun q hq => hFvars q hq.1) hpars hwf
      hpars' hwf' (xFactsBelow_subset_substs xLevelsOk_discard (fun p _ => rfl) hfacts) ?_
    intro Zs υ A B hmem
    rw [xSubstSo_id] at hmem
    refine List.mem_filter.mpr ⟨?_, rfl⟩
    rcases List.mem_append.mp hmem with hj | hj
    · exact hnew Zs υ A B (Or.inr (List.mem_singleton.mp hj))
    · exact hnew Zs υ A B (Or.inl (hΨ Zs υ A B hj))

section Meas

variable [Fintype ι]

/-- **And so it does not raise the measure**: the first component loses the discarded rule's value,
the second and fourth are read on the same items, and the third is the comparison above. -/
theorem measLe_discard' {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {M₀ N : Term S α τ₀}
    {t₀ : Val S α ι τ₀} {rc' : Subst S α α}
    (hfin : RFinite (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) rc lv)
    (hfin' : RFinite (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) rc' lv)
    (hFvars : ∀ q ∈ xFactsStrat (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂), ↑(q.2.1).varFinset
      ⊆ xPars (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) ∪ xDed (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂))
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) →
      SoAvoids rc Zs ∧ SoAvoids rc' Zs)
    (hpars : RcOk rc (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂))
    (hpars' : RcOk rc' (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂))
    (hwf : ∀ p ∈ xDed (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂),
      maxpar (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) (rc p.1 p.2)
        ≤ dedLevel (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) p)
    (hwf' : ∀ p ∈ xDed (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂),
      maxpar (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) (rc' p.1 p.2)
        ≤ dedLevel (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) p)
    (hNM : maxpar (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) (N.subst rc)
      ≤ maxpar (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) (M₀.subst rc))
    (heqv : ∀ p : Sigma α, XEqv (xSubstSo rc' ([XItem.eqn [] N M₀] : XSystem S α ι))
      (rc' p.1 p.2) (rc p.1 p.2))
    (hmaxpar : ∀ p : Sigma α, maxpar (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) (rc' p.1 p.2)
      ≤ maxpar (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) (rc p.1 p.2))
    (hchange : ∀ p : Sigma α, rc' p.1 p.2 ≠ rc p.1 p.2 →
      (⟨τ₀, M₀.subst rc⟩ : (υ : S.Srt) × Term S α υ) ∈ (rc p.1 p.2).subterms) :
    MeasLe R (measOf R rc' lv (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂))
      (measOf R rc lv (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂)) := by
  classical
  have hf := forall₂_replace (Γ₁ := Γ₁) (Γ₂ := Γ₂) (it := XItem.know M₀ t₀)
    (it' := (XItem.eqn [] N M₀ : XItem S α ι)) rfl rfl
  have hpar : ∀ q : Sigma α, parLevel (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) q
      = parLevel (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) q :=
    fun q => parLevel_forall₂ (List.Forall₂.imp (fun _ _ h => h.1) hf) q
  have hdedlev : ∀ q : Sigma α, dedLevel (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) q
      = dedLevel (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) q := fun q => dedLevel_forall₂ hf q
  exact measLe_of_components (MultiLe.of_le tMulti_le_discard)
    (sCount_replace_le hpar hdedlev trivial)
    (rFun_le_discard' hfin hfin' hFvars havoid hpars hpars' hwf hwf' hNM heqv hmaxpar
      hchange).1
    (le_of_eq (cCount_replace rfl))

/-- **The thesis' `Discard` lemma**, in the three conclusions this development has: the step
applies, the assignment survives it, and the measure does not rise. The two side conditions of the
rule are the thesis' — a recipe `N` that deduces the discarded rule's value from the others, and
`N ⪯ M₀` — and what the lemma asks beyond them is the invariants a reachable system has: it is well
formed and stratified, the assignment is legal and avoids the equations' binders, and the third
component is finite (finding 45). -/
theorem comp_discard {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {M₀ N : Term S α τ₀}
    {t₀ : Val S α ι τ₀} {X₀ : α τ₀}
    (hwf : XSysWF (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂))
    (hstrat : XStrat (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂))
    (hrc : RcOk rc (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂))
    (hX₀ : (⟨τ₀, X₀⟩ : Sigma α) ∉ xVars (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂))
    (hN : XRecipeOpen Γ₁ N) (hprec : XPrec (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) N M₀)
    (hM₀ : ∀ y : α τ₀, M₀ = Term.var y → (⟨τ₀, y⟩ : Sigma α) ∉ N.varFinset)
    (hded : XDed (xFactsSyn (Γ₁ ++ Γ₂)) N t₀)
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) → SoAvoids rc Zs)
    (hfin : RFinite (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) rc lv)
    (hfin' : ∀ rc' : Subst S α α, RFinite (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) rc' lv)
    (hsat : XSatBy E R false rc lv (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂)) :
    XMainStep R (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) ∧
      ∃ rc' : Subst S α α, RcOk rc' (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) ∧
        XSatBy E R false rc' lv (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) ∧
        MeasLe R (measOf R rc' lv (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂))
          (measOf R rc lv (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂)) ∧
        rFun (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) rc' lv
          ≤ rFun (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) rc lv ∧
        (∀ p : Sigma α, maxpar (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) (rc' p.1 p.2)
          ≤ maxpar (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) (rc p.1 p.2)) ∧
        (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
          (XItem.eqn Zs A B : XItem S α ι) ∈ (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) → SoAvoids rc' Zs) ∧
        ∀ (k : ℕ) (Ψ : XSystem S α ι),
          (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
            (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ →
            (XItem.eqn Zs A B : XItem S α ι) ∈ Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) →
          ∀ (υ : S.Srt) (u : Val S α ι υ),
            rStar (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) rc' lv
                (xFactsBelow (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) k)
                ((Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂).filter XItem.isEqn) u
              ⊆ quadSubst Term.idSubst Term.idSubst ''
                  rStar (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) rc lv
                    (xFactsBelow (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) k) Ψ u := by
  refine ⟨.discard hded hN hprec, ?_⟩
  obtain ⟨rc', hrcok', hsat', hEqv, hmax, hchange, hclosed, havoid'⟩ :=
    exists_xSatBy_discard hwf hstrat hrc hX₀ hN hprec hM₀ hded hsat
  refine ⟨rc', hrcok', hsat', ?_⟩
  have hpars : xPars (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) = xPars (Γ₁ ++ Γ₂) :=
    xPars_eq_of_par_none rfl Γ₁ Γ₂
  have hpars' : xPars (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) = xPars (Γ₁ ++ Γ₂) :=
    xPars_eq_of_par_none rfl Γ₁ Γ₂
  have hdedeq : xDed (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) = xDed (Γ₁ ++ Γ₂) :=
    xDed_eq_of_dedVar_none rfl Γ₁ Γ₂
  have hlev : XLevelsOk (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) :=
    xLevelsOk_discard
  -- the assignment is legal at the constraint variables, and so is the one the step leaves
  have hwfrc : ∀ p ∈ xDed (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂),
      maxpar (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) (rc p.1 p.2)
        ≤ dedLevel (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) p :=
    fun p hp => maxpar_le_dedLevel_of_xSatBy hwf hsat hp
  have hmaxΓ : ∀ p : Sigma α, maxpar (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) (rc' p.1 p.2)
      ≤ maxpar (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) (rc p.1 p.2) := by
    intro p
    rw [← maxpar_congr_levels hlev, ← maxpar_congr_levels hlev]
    exact hmax p
  have hwfrc' : ∀ p ∈ xDed (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂),
      maxpar (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) (rc' p.1 p.2)
        ≤ dedLevel (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) p :=
    fun p hp => le_trans (hmaxΓ p) (hwfrc p hp)
  have hparsrc' : RcOk rc' (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) := by
    intro q hq
    exact hrcok' q (by rw [hpars']; rw [hpars] at hq; exact hq)
  -- the replacing recipe needs no more parameters than the one it replaces
  have hdedN : ∀ p ∈ N.varFinset, p ∉ xPars (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) →
      p ∈ xDed (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) := by
    intro p hp hppar
    rcases hN.2 (Finset.mem_coe.mpr hp) with h | h
    · refine absurd ?_ hppar
      rw [hpars, xPars_append]
      exact Or.inl h
    · rw [hdedeq, xDed_append]
      exact Or.inl h
  have hNM : maxpar (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) (N.subst rc)
      ≤ maxpar (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) (M₀.subst rc) :=
    (hprec.subst hrc (fun p hp hppar => hwfrc p (hdedN p hp hppar))
      (fun p hp hppar => by
        rw [maxar_eq_zero_of_xSatBy hwf hsat (hdedN p hp hppar)]
        exact Nat.zero_le _)).1
  exact ⟨measLe_discard' hfin (hfin' rc')
      (fun q hq => varFinset_subset_of_mem_xFactsStrat hwf hq)
      (fun Zs υ A B hit => ⟨havoid Zs υ A B hit, havoid' Zs υ A B hit (havoid Zs υ A B hit)⟩)
      hrc hparsrc' hwfrc hwfrc' hNM hEqv hmaxΓ hchange,
    (rFun_le_discard' hfin (hfin' rc')
      (fun q hq => varFinset_subset_of_mem_xFactsStrat hwf hq)
      (fun Zs υ A B hit => ⟨havoid Zs υ A B hit, havoid' Zs υ A B hit (havoid Zs υ A B hit)⟩)
      hrc hparsrc' hwfrc hwfrc' hNM hEqv hmaxΓ hchange).1,
    hmax, fun Zs υ A B hit => havoid' Zs υ A B hit (havoid Zs υ A B hit),
    (rFun_le_discard' hfin (hfin' rc')
      (fun q hq => varFinset_subset_of_mem_xFactsStrat hwf hq)
      (fun Zs υ A B hit => ⟨havoid Zs υ A B hit, havoid' Zs υ A B hit (havoid Zs υ A B hit)⟩)
      hrc hparsrc' hwfrc hwfrc' hNM hEqv hmaxΓ hchange).2⟩

end Meas

end Main

end Procedure
