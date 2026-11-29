import Compute.Assoc
import Compute.Finsets
import Compute.Lists
import Preliminaires.RuleRenaming

/-!
# A deterministic supply of fresh variables

The rules invent variables — `Imitate`'s `Xs`, `Relate`'s, the renamed rule `Narrowing` matches —
and §4.1 asks them to avoid `var(Σ)`. The development proves such variables *exist*
(`exists_fresh_family`, by `Infinite (α τ)` and classical choice); a tool has to **produce** them,
and this is the interface it produces them through.

The point is not only engineering. One of the four conditions `exists_finite_cover_stdStar` assumes
of a derivation is §4.1's reservation — that the variables a rule invents avoid a set fixed in
advance — and an enumerator that mints them from a supply *discharges* that condition instead of
assuming it, because the supply is a function of the system (`PLAN-TOOL.md`, layer 3).

At the tool's variables, `α τ = ℕ`, the supply is "one above the largest so far", which is the
instance below.
-/

namespace Compute

open Preliminaires Specification Procedure

/-- **A deterministic supply of fresh variables**: one of each sort, outside any finite set. -/
class Fresh (S : Signature) (α : S.Srt → Type) where
  /-- A variable of the given sort, outside the given finite set. -/
  fresh : Finset (Sigma α) → ∀ τ : S.Srt, α τ
  /-- And it really is outside it. -/
  fresh_notMem : ∀ (V : Finset (Sigma α)) (τ : S.Srt), (⟨τ, fresh V τ⟩ : Sigma α) ∉ V

variable {S : Signature} {α : S.Srt → Type}

/-! ## What the supply can produce

§4.1's reservations are about names a derivation must *never* use: the witnesses `Z` a `Context`
block's offered recipe is counted at and the variables of the rewrite rules (`XResvd`). A tool
cannot test a name against a convention stated at every system of a semantic run; what it can do is
mint every new name from the supply and prove that the supply avoids the reserved ones. So two
predicates: a name is **minted** when it is the supply's fresh variable at some finite set, and a
supply **avoids** a set when none of its fresh variables is in it. Every enumerator's target then
mentions only names of its source and minted ones (`Compute/Names.lean`), and a reserved set the
supply avoids stays clear along every run the search enumerates. -/

section Minted

variable [Fresh S α]

/-- **A name the supply mints**: the fresh variable of some finite set, at the name's own sort. -/
def Minted (p : Sigma α) : Prop := ∃ V : Finset (Sigma α), Fresh.fresh V p.1 = p.2

theorem minted_fresh (V : Finset (Sigma α)) (τ : S.Srt) :
    Minted (⟨τ, Fresh.fresh V τ⟩ : Sigma α) := ⟨V, rfl⟩

/-- **A supply that avoids a set**: no name it mints is in the set. -/
def FreshAvoids (F : Set (Sigma α)) : Prop :=
  ∀ (V : Finset (Sigma α)) (τ : S.Srt), (⟨τ, Fresh.fresh V τ⟩ : Sigma α) ∉ F

/-- **So a minted name is outside the set the supply avoids.** -/
theorem Minted.not_mem {F : Set (Sigma α)} (hF : FreshAvoids F) {p : Sigma α} (hp : Minted p) :
    p ∉ F := by
  obtain ⟨τ, x⟩ := p
  obtain ⟨V, hV⟩ := hp
  change Fresh.fresh V τ = x at hV
  subst hV
  exact hF V τ

end Minted

/-- **A family of fresh variables of given sorts**, pairwise distinct: the computable twin of
`exists_fresh_family`. Each is minted against the set grown by the ones before it, which is what
makes them distinct. -/
def freshFam [DecidableEq (Sigma α)] [Fresh S α] (V : Finset (Sigma α)) :
    ∀ {n : Nat} (ss : Fin n → S.Srt), (i : Fin n) → α (ss i)
  | 0, _ => fun i => i.elim0
  | _ + 1, ss =>
    Fin.cases (Fresh.fresh V (ss 0))
      (freshFam (insert (⟨ss 0, Fresh.fresh V (ss 0)⟩ : Sigma α) V) fun i => ss i.succ)

section Family

variable [DecidableEq (Sigma α)] [Fresh S α]

@[simp] theorem freshFam_zero (V : Finset (Sigma α)) (ss : Fin 0 → S.Srt) (i : Fin 0) :
    freshFam V ss i = i.elim0 := rfl

theorem freshFam_succ_zero {n : Nat} (V : Finset (Sigma α)) (ss : Fin (n + 1) → S.Srt) :
    freshFam V ss 0 = Fresh.fresh V (ss 0) := rfl

theorem freshFam_succ_succ {n : Nat} (V : Finset (Sigma α)) (ss : Fin (n + 1) → S.Srt)
    (i : Fin n) :
    freshFam V ss i.succ =
      freshFam (insert (⟨ss 0, Fresh.fresh V (ss 0)⟩ : Sigma α) V) (fun j => ss j.succ) i := rfl

/-- **They are fresh.** -/
theorem freshFam_notMem : ∀ {n : Nat} (ss : Fin n → S.Srt) (V : Finset (Sigma α)) (i : Fin n),
    (⟨ss i, freshFam V ss i⟩ : Sigma α) ∉ V
  | 0, _, _, i => i.elim0
  | n + 1, ss, V, i => by
    induction i using Fin.cases with
    | zero => rw [freshFam_succ_zero]; exact Fresh.fresh_notMem V (ss 0)
    | succ i =>
      rw [freshFam_succ_succ]
      exact fun hc => freshFam_notMem (fun j => ss j.succ) _ i (Finset.mem_insert_of_mem hc)

/-- **And pairwise distinct.** -/
theorem freshFam_inj : ∀ {n : Nat} (ss : Fin n → S.Srt) (V : Finset (Sigma α)) (i j : Fin n),
    (⟨ss i, freshFam V ss i⟩ : Sigma α) = ⟨ss j, freshFam V ss j⟩ → i = j
  | 0, _, _, i, _, _ => i.elim0
  | n + 1, ss, V, i, j, h => by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j =>
        rw [freshFam_succ_zero, freshFam_succ_succ] at h
        refine absurd ?_ (freshFam_notMem (fun k => ss k.succ)
          (insert (⟨ss 0, Fresh.fresh V (ss 0)⟩ : Sigma α) V) j)
        rw [← h]
        exact Finset.mem_insert_self _ _
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        rw [freshFam_succ_zero, freshFam_succ_succ] at h
        refine absurd ?_ (freshFam_notMem (fun k => ss k.succ)
          (insert (⟨ss 0, Fresh.fresh V (ss 0)⟩ : Sigma α) V) i)
        rw [h]
        exact Finset.mem_insert_self _ _
      | succ j =>
        rw [freshFam_succ_succ, freshFam_succ_succ] at h
        exact congrArg Fin.succ (freshFam_inj (fun k => ss k.succ) _ i j h)

/-- **And every one of them is minted.** -/
theorem freshFam_minted : ∀ {n : Nat} (ss : Fin n → S.Srt) (V : Finset (Sigma α)) (i : Fin n),
    Minted (⟨ss i, freshFam V ss i⟩ : Sigma α)
  | 0, _, _, i => i.elim0
  | n + 1, ss, V, i => by
    induction i using Fin.cases with
    | zero => rw [freshFam_succ_zero]; exact minted_fresh V (ss 0)
    | succ i => rw [freshFam_succ_succ]; exact freshFam_minted (fun j => ss j.succ) _ i

end Family


/-! ## A family indexed by the keys it is asked for

`Imitate` invents one variable per argument of a public symbol, which is a `Fin n` of sorts and so
`freshFam`'s shape. The two `Context` rules invent one per **hole** of a decomposition, and ask for
them as a total function `(q : Sigma (Hole S α)) → α q.1` of which only the holes' values matter.
So the family here is indexed by a *list of keys* and defined everywhere, each key's variable minted
against the set grown by the keys before it — the same construction as `freshFam`, read along a list
rather than along `Fin n`, and with the key's own sort supplying the sort.
-/

section Keyed

variable {β : S.Srt → Type} [DecidableEq (Sigma α)] [DecidableEq (Sigma β)] [Fresh S α]

/-- **One fresh variable per key**, and a fresh one for every other key too. -/
def freshKeyList (V : Finset (Sigma α)) : List (Sigma β) → (q : Sigma β) → α q.1
  | [] => fun q => Fresh.fresh V q.1
  | p :: ps => fun q =>
    if h : q = p then cast (congrArg (fun r : Sigma β => α r.1) h.symm) (Fresh.fresh V p.1)
    else freshKeyList (insert (⟨p.1, Fresh.fresh V p.1⟩ : Sigma α) V) ps q

@[simp] theorem freshKeyList_nil (V : Finset (Sigma α)) (q : Sigma β) :
    freshKeyList V ([] : List (Sigma β)) q = Fresh.fresh V q.1 := rfl

theorem freshKeyList_cons_self (V : Finset (Sigma α)) (p : Sigma β) (ps : List (Sigma β)) :
    (⟨p.1, freshKeyList V (p :: ps) p⟩ : Sigma α) = ⟨p.1, Fresh.fresh V p.1⟩ := by
  rw [freshKeyList]
  simp

theorem freshKeyList_cons_of_ne {V : Finset (Sigma α)} {p q : Sigma β} (ps : List (Sigma β))
    (h : q ≠ p) :
    freshKeyList V (p :: ps) q =
      freshKeyList (insert (⟨p.1, Fresh.fresh V p.1⟩ : Sigma α) V) ps q := by
  simp [freshKeyList, h]

/-- **Every key's variable is outside the set** — the keys of the list and the others alike. -/
theorem freshKeyList_notMem : ∀ (V : Finset (Sigma α)) (ps : List (Sigma β)) (q : Sigma β),
    (⟨q.1, freshKeyList V ps q⟩ : Sigma α) ∉ V
  | V, [], q => by rw [freshKeyList_nil]; exact Fresh.fresh_notMem V q.1
  | V, p :: ps, q => by
    by_cases h : q = p
    · subst h
      rw [freshKeyList_cons_self]
      exact Fresh.fresh_notMem V q.1
    · rw [freshKeyList_cons_of_ne ps h]
      exact fun hc => freshKeyList_notMem _ ps q (Finset.mem_insert_of_mem hc)

/-- **And the keys of the list get pairwise distinct ones.** -/
theorem freshKeyList_inj : ∀ (V : Finset (Sigma α)) (ps : List (Sigma β)) (q : Sigma β),
    q ∈ ps → ∀ q' ∈ ps,
      (⟨q.1, freshKeyList V ps q⟩ : Sigma α) = ⟨q'.1, freshKeyList V ps q'⟩ → q = q'
  | _, [], _, hq, _, _, _ => by simp at hq
  | V, p :: ps, q, hq, q', hq', h => by
    by_cases hqp : q = p
    · by_cases hq'p : q' = p
      · rw [hqp, hq'p]
      · subst hqp
        rw [freshKeyList_cons_self, freshKeyList_cons_of_ne ps hq'p] at h
        refine absurd ?_ (freshKeyList_notMem
          (insert (⟨q.1, Fresh.fresh V q.1⟩ : Sigma α) V) ps q')
        rw [← h]
        exact Finset.mem_insert_self _ _
    · by_cases hq'p : q' = p
      · subst hq'p
        rw [freshKeyList_cons_self, freshKeyList_cons_of_ne ps hqp] at h
        refine absurd ?_ (freshKeyList_notMem
          (insert (⟨q'.1, Fresh.fresh V q'.1⟩ : Sigma α) V) ps q)
        rw [h]
        exact Finset.mem_insert_self _ _
      · rw [freshKeyList_cons_of_ne ps hqp, freshKeyList_cons_of_ne ps hq'p] at h
        exact freshKeyList_inj _ ps q ((List.mem_cons.mp hq).resolve_left hqp) q'
          ((List.mem_cons.mp hq').resolve_left hq'p) h

/-- **And every key's variable is minted** — the keys of the list and the others alike. -/
theorem freshKeyList_minted : ∀ (V : Finset (Sigma α)) (ps : List (Sigma β)) (q : Sigma β),
    Minted (⟨q.1, freshKeyList V ps q⟩ : Sigma α)
  | V, [], q => by rw [freshKeyList_nil]; exact minted_fresh V q.1
  | V, p :: ps, q => by
    by_cases h : q = p
    · subst h
      rw [freshKeyList_cons_self]
      exact minted_fresh V q.1
    · rw [freshKeyList_cons_of_ne ps h]
      exact freshKeyList_minted _ ps q

/-- Materialized key table so Lean cannot eta-expand `freshKeyList` into each key lookup. -/
def freshKeyTable (V : Finset (Sigma α)) :
    List (Sigma β) → List ((q : Sigma β) × α q.1) × Finset (Sigma α)
  | [] => ([], V)
  | p :: ps =>
    let y := Fresh.fresh V p.1
    let rest := freshKeyTable (insert (⟨p.1, y⟩ : Sigma α) V) ps
    (⟨p, y⟩ :: rest.1, rest.2)

/-- Look up a key in a materialized key table, minting from the residual set if absent. -/
def lookupKeyAux (V' : Finset (Sigma α)) :
    List ((q : Sigma β) × α q.1) → (q : Sigma β) → α q.1
  | [], q => Fresh.fresh V' q.1
  | ⟨p, y⟩ :: rest, q =>
    if h : q = p then cast (congrArg (fun r : Sigma β => α r.1) h.symm) y
    else lookupKeyAux V' rest q

theorem lookupKeyAux_freshKeyTable : ∀ (V : Finset (Sigma α)) (ps : List (Sigma β)),
    lookupKeyAux (freshKeyTable V ps).2 (freshKeyTable V ps).1 = freshKeyList V ps
  | _, [] => rfl
  | V, p :: ps => by
    funext q
    simp only [freshKeyTable, lookupKeyAux, freshKeyList]
    split
    · rfl
    · exact congrFun
        (lookupKeyAux_freshKeyTable (insert (⟨p.1, Fresh.fresh V p.1⟩ : Sigma α) V) ps) q

end Keyed

/-! ## A fresh renaming

`Narrowing` and the two `Context` rules read a **fresh rule issued from `R`**: a renaming of a rule
of `R` whose variables avoid `var(Σ)`. The set they read is therefore `renClosure R`, over which
§4.1's convention is a theorem rather than a hypothesis (`xRulesFresh_renClosure`) — and what an
enumerator needs is the renaming itself, as data.

It is an `Assoc` whose images are variables, built by minting one against the set grown by the ones
before it, exactly as `freshFam` does. Injectivity is not asked for: `IsRen` only says the images
are variables, and that is all `mem_renClosure_subst` needs.
-/

section Renaming

variable [DecidableEq (Sigma α)] [Fresh S α]

/-- **A renaming of the variables in a list, fresh for `V`.** -/
def freshRenList (V : Finset (Sigma α)) : List (Sigma α) → Assoc S α
  | [] => []
  | p :: ps =>
    ⟨p.1, p.2, Term.var (Fresh.fresh V p.1)⟩ ::
      freshRenList (insert (⟨p.1, Fresh.fresh V p.1⟩ : Sigma α) V) ps

@[simp] theorem freshRenList_nil (V : Finset (Sigma α)) :
    freshRenList V ([] : List (Sigma α)) = [] := rfl

theorem freshRenList_cons (V : Finset (Sigma α)) (p : Sigma α) (ps : List (Sigma α)) :
    freshRenList V (p :: ps) =
      (⟨p.1, p.2, Term.var (Fresh.fresh V p.1)⟩ : (τ : S.Srt) × α τ × Term S α τ) ::
        freshRenList (insert (⟨p.1, Fresh.fresh V p.1⟩ : Sigma α) V) ps := rfl

/-- **Its entries are variables, and fresh ones.** -/
theorem freshRenList_img : ∀ (V : Finset (Sigma α)) (ps : List (Sigma α))
    (e : (τ : S.Srt) × α τ × Term S α τ), e ∈ freshRenList V ps →
      ∃ y : α e.1, e.2.2 = Term.var y ∧ (⟨e.1, y⟩ : Sigma α) ∉ V
  | _, [], _, he => by simp at he
  | V, p :: ps, e, he => by
    rw [freshRenList_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨Fresh.fresh V p.1, rfl, Fresh.fresh_notMem V p.1⟩
    · obtain ⟨y, hy, hny⟩ := freshRenList_img _ ps e he
      exact ⟨y, hy, fun hc => hny (Finset.mem_insert_of_mem hc)⟩

/-- **And minted ones.** -/
theorem freshRenList_minted : ∀ (V : Finset (Sigma α)) (ps : List (Sigma α))
    (e : (τ : S.Srt) × α τ × Term S α τ), e ∈ freshRenList V ps →
      ∃ y : α e.1, e.2.2 = Term.var y ∧ Minted (⟨e.1, y⟩ : Sigma α)
  | _, [], _, he => by simp at he
  | V, p :: ps, e, he => by
    rw [freshRenList_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨Fresh.fresh V p.1, rfl, minted_fresh V p.1⟩
    · exact freshRenList_minted _ ps e he

/-- **Its domain is the list it was given.** -/
theorem dom_freshRenList : ∀ (V : Finset (Sigma α)) (ps : List (Sigma α)),
    Assoc.dom (freshRenList V ps) = ps
  | _, [] => rfl
  | V, p :: ps => by
    rw [freshRenList_cons, Assoc.dom_cons, dom_freshRenList _ ps]

/-- **So it is a renaming.** -/
theorem isRen_freshRenList (V : Finset (Sigma α)) (ps : List (Sigma α)) :
    IsRen (Assoc.toSubst (freshRenList V ps)) := by
  intro τ x
  cases hf : Assoc.find? (freshRenList V ps) τ x with
  | none => exact ⟨x, Assoc.toSubst_eq_var_of_not_mem_dom (Assoc.not_mem_dom_of_find?_eq_none hf)⟩
  | some u =>
    obtain ⟨y, hy, -⟩ := freshRenList_img V ps _ (Assoc.mem_of_find?_eq_some hf)
    have hy' : u = Term.var y := hy
    exact ⟨y, by rw [Assoc.toSubst_of_find?_eq_some hf, hy']⟩

/-- **And it sends the list's variables outside `V`.** -/
theorem freshRenList_fresh (V : Finset (Sigma α)) (ps : List (Sigma α)) {p : Sigma α}
    (hp : p ∈ ps) {q : Sigma α}
    (hq : q ∈ (Assoc.toSubst (freshRenList V ps) p.1 p.2).varFinset) : q ∉ V := by
  cases hf : Assoc.find? (freshRenList V ps) p.1 p.2 with
  | none =>
    exact absurd ((dom_freshRenList V ps) ▸ Assoc.not_mem_dom_of_find?_eq_none hf) (by
      simpa using hp)
  | some u =>
    obtain ⟨y, hy, hny⟩ := freshRenList_img V ps _ (Assoc.mem_of_find?_eq_some hf)
    have hy' : u = Term.var y := hy
    rw [Assoc.toSubst_of_find?_eq_some hf, hy', Term.varFinset_var,
      Finset.mem_singleton] at hq
    exact hq ▸ hny


/-- **What it puts at a variable of the list**: a variable, and one outside the set. -/
theorem freshRenList_var (V : Finset (Sigma α)) (ps : List (Sigma α)) {p : Sigma α}
    (hp : p ∈ ps) : ∃ y : α p.1, Assoc.toSubst (freshRenList V ps) p.1 p.2 = Term.var y ∧
      (⟨p.1, y⟩ : Sigma α) ∉ V := by
  obtain ⟨y, hy⟩ := isRen_freshRenList V ps p.1 p.2
  exact ⟨y, hy, freshRenList_fresh V ps hp (by rw [hy]; simp)⟩

/-- **And it is injective on the list**: each image is minted against the ones before it, so two of
the list's variables cannot share one. This is what makes the copy a rule gets a *renaming* of it in
the thesis' sense (`InjOnVars`) and not merely a variable-to-variable image. -/
theorem freshRenList_injOn : ∀ (V : Finset (Sigma α)) (ps : List (Sigma α)) {υ : S.Srt}
    {x y : α υ}, (⟨υ, x⟩ : Sigma α) ∈ ps → (⟨υ, y⟩ : Sigma α) ∈ ps →
    Assoc.toSubst (freshRenList V ps) υ x = Assoc.toSubst (freshRenList V ps) υ y → x = y
  | _, [], _, _, _, hx, _, _ => by simp at hx
  | V, q :: ps, υ, x, y, hx, hy, h => by
    obtain ⟨υq, xq⟩ := q
    rw [freshRenList_cons] at h
    by_cases hxq : (⟨υ, x⟩ : Sigma α) = ⟨υq, xq⟩
    · obtain rfl : υ = υq := congrArg Sigma.fst hxq
      obtain rfl : x = xq := by simpa using hxq
      by_cases hyq : (⟨υ, y⟩ : Sigma α) = ⟨υ, x⟩
      · have hyx : y = x := by simpa using hyq
        exact hyx.symm
      · exfalso
        have hy' : (⟨υ, y⟩ : Sigma α) ∈ ps := (List.mem_cons.mp hy).resolve_left hyq
        obtain ⟨z, hz, hznot⟩ :=
          freshRenList_var (insert (⟨υ, Fresh.fresh V υ⟩ : Sigma α) V) ps hy'
        rw [Assoc.toSubst_cons_self, Assoc.toSubst_cons_of_ne (by simpa using Ne.symm hyq),
          hz] at h
        obtain rfl : Fresh.fresh V υ = z := by simpa using h
        exact hznot (Finset.mem_insert_self _ _)
    · by_cases hyq : (⟨υ, y⟩ : Sigma α) = ⟨υq, xq⟩
      · exfalso
        obtain rfl : υ = υq := congrArg Sigma.fst hyq
        obtain rfl : y = xq := by simpa using hyq
        have hx' : (⟨υ, x⟩ : Sigma α) ∈ ps := (List.mem_cons.mp hx).resolve_left hxq
        obtain ⟨z, hz, hznot⟩ :=
          freshRenList_var (insert (⟨υ, Fresh.fresh V υ⟩ : Sigma α) V) ps hx'
        rw [Assoc.toSubst_cons_self, Assoc.toSubst_cons_of_ne (by simpa using Ne.symm hxq),
          hz] at h
        obtain rfl : z = Fresh.fresh V υ := by simpa using h
        exact hznot (Finset.mem_insert_self _ _)
      · rw [Assoc.toSubst_cons_of_ne (by simpa using Ne.symm hxq),
          Assoc.toSubst_cons_of_ne (by simpa using Ne.symm hyq)] at h
        exact freshRenList_injOn _ ps ((List.mem_cons.mp hx).resolve_left hxq)
          ((List.mem_cons.mp hy).resolve_left hyq) h

/-- **The renaming a rule gets at a system**: one fresh variable per variable of its left side.
`Narrowing` and the two `Context` rules read a copy of a rule of `R` renamed this way, which is what
makes the set they read `renClosure R`. -/
def ruleRen {ι : Type} [Fintype ι] (Γ : XSystem S α ι) {τ : S.Srt} (l : Term S α τ) :
    Subst S α α :=
  Assoc.toSubst (freshRenList (xVarsFinset Γ) (Term.varList l))

theorem isRen_ruleRen {ι : Type} [Fintype ι] (Γ : XSystem S α ι) {τ : S.Srt} (l : Term S α τ) :
    IsRen (ruleRen Γ l) := by
  rw [ruleRen]
  exact isRen_freshRenList _ _

/-- **So the copy a rule gets is a renaming of it**, in the sense the thesis' "règle fraîche"
means. -/
theorem injOnVars_ruleRen {ι : Type} [Fintype ι] (Γ : XSystem S α ι) {τ : S.Srt}
    (l : Term S α τ) : InjOnVars (ruleRen Γ l) l := by
  intro υ x y hx hy h
  exact freshRenList_injOn _ _ (Term.mem_varList.mpr hx) (Term.mem_varList.mpr hy) h


theorem ruleRen_fresh {ι : Type} [Fintype ι] (Γ : XSystem S α ι) {τ : S.Srt} (l : Term S α τ)
    {p : Sigma α} (hp : p ∈ (l.subst (ruleRen Γ l)).varFinset) : p ∉ xVars Γ := by
  rw [ruleRen, Term.varFinset_subst, Finset.mem_biUnion] at hp
  obtain ⟨z, hz, hpz⟩ := hp
  exact fun hc => freshRenList_fresh (xVarsFinset Γ) (Term.varList l)
    (Term.mem_varList.mpr hz) hpz (mem_xVarsFinset.mpr hc)

/-- **A variable of the list is sent to a minted name.** -/
theorem freshRenList_minted_of_mem (V : Finset (Sigma α)) (ps : List (Sigma α)) {p : Sigma α}
    (hp : p ∈ ps) {q : Sigma α}
    (hq : q ∈ (Assoc.toSubst (freshRenList V ps) p.1 p.2).varFinset) : Minted q := by
  cases hf : Assoc.find? (freshRenList V ps) p.1 p.2 with
  | none =>
    exact absurd ((dom_freshRenList V ps) ▸ Assoc.not_mem_dom_of_find?_eq_none hf) (by
      simpa using hp)
  | some u =>
    obtain ⟨y, hy, hmy⟩ := freshRenList_minted V ps _ (Assoc.mem_of_find?_eq_some hf)
    have hy' : u = Term.var y := hy
    rw [Assoc.toSubst_of_find?_eq_some hf, hy', Term.varFinset_var,
      Finset.mem_singleton] at hq
    exact hq ▸ hmy

/-- **So every variable of the copy a rule gets is minted**, which is the half of §4.1's
reservation the copies are responsible for: they can meet neither a witness nor a variable of
the rules themselves once the supply avoids those. -/
theorem ruleRen_minted {ι : Type} [Fintype ι] (Γ : XSystem S α ι) {τ : S.Srt} (l : Term S α τ)
    {p : Sigma α} (hp : p ∈ (l.subst (ruleRen Γ l)).varFinset) : Minted p := by
  rw [ruleRen, Term.varFinset_subst, Finset.mem_biUnion] at hp
  obtain ⟨z, hz, hpz⟩ := hp
  exact freshRenList_minted_of_mem (xVarsFinset Γ) (Term.varList l) (Term.mem_varList.mpr hz) hpz

end Renaming

/-! ## The instance at the tool's variables

With `α τ = ℕ` the supply is one above the largest number in the set. Nothing of the sort structure
is used, so the same instance serves every signature.
-/

instance freshNat : Fresh S (fun _ => ℕ) where
  fresh V _ := (V.image fun p => p.2).sup id + 1
  fresh_notMem V _ := by
    intro hc
    have h : (V.image fun p => p.2).sup id + 1 ∈ V.image fun p => p.2 :=
      Finset.mem_image_of_mem (fun p => p.2) hc
    have hle : (V.image fun p => p.2).sup id + 1 ≤ (V.image fun p => p.2).sup id :=
      Finset.le_sup (f := id) h
    omega

/-- **The supply above a finite set of numbers**: one above the largest, the set's own numbers
counted in. This is the supply the decision runs with, `B` holding the reserved names — the
witnesses' and the renamed rules' — so that the supply avoids them (`freshNatAbove_avoids`). -/
@[instance_reducible] def freshNatAbove (B : Finset ℕ) : Fresh S (fun _ => ℕ) where
  fresh V _ := (B ∪ V.image fun p => p.2).sup id + 1
  fresh_notMem V _ := by
    intro hc
    have h : (B ∪ V.image fun p => p.2).sup id + 1 ∈ B ∪ V.image fun p => p.2 :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem (fun p => p.2) hc)
    have hle : (B ∪ V.image fun p => p.2).sup id + 1 ≤ (B ∪ V.image fun p => p.2).sup id :=
      Finset.le_sup (f := id) h
    omega

/-- **And it avoids the set's numbers, at every sort.** -/
theorem freshNatAbove_avoids (B : Finset ℕ) :
    @FreshAvoids S (fun _ => ℕ) (freshNatAbove B) {p | p.2 ∈ B} := by
  intro V τ hc
  have h : (B ∪ V.image fun p => p.2).sup id + 1 ∈ B ∪ V.image fun p => p.2 :=
    Finset.mem_union_left _ hc
  have hle : (B ∪ V.image fun p => p.2).sup id + 1 ≤ (B ∪ V.image fun p => p.2).sup id :=
    Finset.le_sup (f := id) h
  omega

end Compute
