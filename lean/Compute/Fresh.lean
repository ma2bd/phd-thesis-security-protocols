import Compute.Finsets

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

end Family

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

end Compute
