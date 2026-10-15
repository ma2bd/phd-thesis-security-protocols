import Tool.Sig
import Procedure.Pending

/-!
# α-variants, computed

The verdict reads the leaf's equations — its own and the pending ones — with their binders renamed
to names fresh for everything in play (`Compute/Leaf.lean`, `Compute/Strip.lean`). The development
proves such variants exist (`exists_alpha_list`); the tool has to **compute** them, and at its
signature a variable is a number, so a renaming is a function on `ℕ`.

The renaming of one equation is an **involution**: it swaps the equation's binders, listed without
repetition, with a block of consecutive numbers starting at a base above everything (`swapBlock`).
Being its own inverse makes it a `RenInv` pair with itself, which is what `AlphaEqn` asks; fixing
every number below the base that is not a binder is what makes it fix the equation's free
variables; and sending the binders into the block is their freshness. A list of equations is renamed
with the base moved past each block in turn (`alphaListFrom`), so distinct equations get disjoint
blocks — the pairwise condition `xSysWF_append_eqns` asks of the appended equations.
-/

namespace Tool

open Preliminaires Specification Procedure

/-! ## The involution -/

/-- **The swap of a list with a block**: a member of `L` goes to the block `[base, base + |L|)` at
its index, a number of the block goes back to the member at that index, everything else stays. -/
def swapBlock (L : List ℕ) (base : ℕ) (x : ℕ) : ℕ :=
  if x ∈ L then base + L.idxOf x
  else if h : base ≤ x ∧ x - base < L.length then L[x - base]'h.2 else x

theorem swapBlock_of_mem {L : List ℕ} {base x : ℕ} (hx : x ∈ L) :
    swapBlock L base x = base + L.idxOf x := by
  simp [swapBlock, hx]

theorem swapBlock_of_block {L : List ℕ} {base x : ℕ} (hx : x ∉ L)
    (hb : base ≤ x ∧ x - base < L.length) : swapBlock L base x = L[x - base]'hb.2 := by
  simp [swapBlock, hx, hb]

theorem swapBlock_of_out {L : List ℕ} {base x : ℕ} (hx : x ∉ L)
    (hb : ¬ (base ≤ x ∧ x - base < L.length)) : swapBlock L base x = x := by
  simp [swapBlock, hx, hb]

/-- **A number below the base that is not in the list is fixed.** -/
theorem swapBlock_of_lt {L : List ℕ} {base x : ℕ} (hx : x ∉ L) (hlt : x < base) :
    swapBlock L base x = x :=
  swapBlock_of_out hx fun h => absurd h.1 (by omega)

/-- **A member of the list lands in the block.** -/
theorem swapBlock_mem_block {L : List ℕ} {base x : ℕ} (hx : x ∈ L) :
    base ≤ swapBlock L base x ∧ swapBlock L base x < base + L.length := by
  rw [swapBlock_of_mem hx]
  have := List.idxOf_lt_length_iff.mpr hx
  omega

/-- **The swap is an involution** when the list has no repetition and lies below the base. -/
theorem swapBlock_swapBlock {L : List ℕ} {base : ℕ} (hL : ∀ y ∈ L, y < base) (hnd : L.Nodup)
    (x : ℕ) : swapBlock L base (swapBlock L base x) = x := by
  by_cases hx : x ∈ L
  · rw [swapBlock_of_mem hx]
    have hlt : L.idxOf x < L.length := List.idxOf_lt_length_iff.mpr hx
    have hnot : base + L.idxOf x ∉ L := fun hc => absurd (hL _ hc) (by omega)
    have hb : base ≤ base + L.idxOf x ∧ base + L.idxOf x - base < L.length :=
      ⟨by omega, by rw [Nat.add_sub_cancel_left]; exact hlt⟩
    rw [swapBlock_of_block hnot hb]
    have h2 : L[base + L.idxOf x - base]'hb.2 = L[L.idxOf x]'hlt := by
      congr 1
      exact Nat.add_sub_cancel_left ..
    rw [h2]
    exact List.getElem_idxOf hlt
  · by_cases hb : base ≤ x ∧ x - base < L.length
    · rw [swapBlock_of_block hx hb]
      have hmem : L[x - base]'hb.2 ∈ L := List.getElem_mem _
      rw [swapBlock_of_mem hmem]
      have hlt : L.idxOf (L[x - base]'hb.2) < L.length := List.idxOf_lt_length_iff.mpr hmem
      have hidx : L.idxOf (L[x - base]'hb.2) = x - base :=
        hnd.getElem_inj_iff.mp (List.getElem_idxOf hlt)
      omega
    · rw [swapBlock_of_out hx hb, swapBlock_of_out hx hb]

/-! ## One equation -/

/-- The binders of an equation as numbers, without repetition. -/
def binderNums (Zs : List (Sigma var)) : List ℕ := (Zs.map Sigma.snd).dedup

/-- A variable is among a list of variables exactly when its number is, every variable being of the
one sort. -/
theorem mem_iff_snd_mem (Zs : List (Sigma var)) (p : Sigma var) :
    p ∈ Zs ↔ p.2 ∈ Zs.map Sigma.snd := by
  constructor
  · intro h
    exact List.mem_map.mpr ⟨p, h, rfl⟩
  · intro h
    obtain ⟨q, hq, hpq⟩ := List.mem_map.mp h
    have hqp : q = p := Sigma.ext (Subsingleton.elim _ _) (heq_of_eq hpq)
    rw [← hqp]
    exact hq

theorem mem_binderNums_iff {Zs : List (Sigma var)} {p : Sigma var} :
    p.2 ∈ binderNums Zs ↔ p ∈ Zs := by
  rw [binderNums, List.mem_dedup, mem_iff_snd_mem]

/-- **The renaming of one equation's binders into the block at `base`.** -/
def binderRen (Zs : List (Sigma var)) (base : ℕ) : Ren sig var :=
  fun _ x => swapBlock (binderNums Zs) base x

theorem binderRen_inv {Zs : List (Sigma var)} {base : ℕ} (hZ : ∀ z ∈ Zs, z.2 < base) :
    RenInv (binderRen Zs base) (binderRen Zs base) := by
  have hL : ∀ y ∈ binderNums Zs, y < base := fun y hy => by
    have := mem_binderNums_iff (p := ⟨(), y⟩).mp hy
    exact hZ _ this
  exact ⟨fun _ x => swapBlock_swapBlock hL (List.nodup_dedup _) x,
    fun _ x => swapBlock_swapBlock hL (List.nodup_dedup _) x⟩

/-- **The α-variant of an item**: an equation's binders renamed into the block, any other item left
alone. -/
def alphaEqnAt (base : ℕ) : XItem sig var Unit → XItem sig var Unit
  | .eqn Zs M N => XItem.ren (binderRen Zs base) (.eqn Zs M N)
  | it => it

/-- The width of the block an item takes: the number of distinct binders of an equation. -/
def alphaWidth : XItem sig var Unit → ℕ
  | .eqn Zs _ _ => (binderNums Zs).length
  | _ => 0

/-- **The variant is an α-variant**, the renaming fixing the equation's free variables: they are not
binders, and they lie below the base. -/
theorem alphaEqn_alphaEqnAt {Zs : List (Sigma var)} {M N : Term sig var ()} {base : ℕ}
    (hZ : ∀ z ∈ Zs, z.2 < base) (hM : ∀ p ∈ M.varFinset, p.2 < base)
    (hN : ∀ p ∈ N.varFinset, p.2 < base) :
    AlphaEqn (XItem.eqn Zs M N : XItem sig var Unit) (alphaEqnAt base (XItem.eqn Zs M N)) := by
  refine ⟨Zs, (), M, N, binderRen Zs base, binderRen Zs base, rfl, binderRen_inv hZ,
    fun p hp => ?_, rfl⟩
  obtain ⟨hfree, hnot⟩ := hp
  have hnum : p.2 ∉ binderNums Zs := fun hc => hnot (mem_binderNums_iff.mp hc)
  have hlt : p.2 < base := by
    rcases hfree with h | h
    · exact hM p (Finset.mem_coe.mp h)
    · exact hN p (Finset.mem_coe.mp h)
  exact swapBlock_of_lt hnum hlt

/-- **The variant's binders fill the block.** -/
theorem alphaEqnAt_binders {Zs : List (Sigma var)} {M N : Term sig var ()} {base : ℕ}
    {Zs' : List (Sigma var)}
    (h : (alphaEqnAt base (XItem.eqn Zs M N : XItem sig var Unit)).binderList = some Zs') :
    ∀ z ∈ Zs', base ≤ z.2 ∧ z.2 < base + (binderNums Zs).length := by
  simp only [alphaEqnAt, XItem.ren, XItem.binderList, Option.some.injEq] at h
  subst h
  intro z hz
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
  exact swapBlock_mem_block (mem_binderNums_iff.mpr hq)

theorem isEqn_alphaEqnAt {e : XItem sig var Unit} (h : XItem.IsEqn e) (base : ℕ) :
    XItem.IsEqn (alphaEqnAt base e) := by
  obtain ⟨Zs, _, M, N, rfl⟩ := h.exists
  trivial

/-! ## A list of equations -/

/-- **The variants of a list of equations**, each in its own block, the blocks consecutive. -/
def alphaListFrom (base : ℕ) : XSystem sig var Unit → XSystem sig var Unit
  | [] => []
  | e :: P => alphaEqnAt base e :: alphaListFrom (base + alphaWidth e) P

/-- What the renaming asks of a list of equations: every variable of every equation below the
base. -/
def BelowBase (base : ℕ) (P : XSystem sig var Unit) : Prop :=
  ∀ e ∈ P, ∀ (Zs : List (Sigma var)) (M N : Term sig var ()), e = XItem.eqn Zs M N →
    (∀ z ∈ Zs, z.2 < base) ∧ (∀ p ∈ M.varFinset, p.2 < base) ∧ ∀ p ∈ N.varFinset, p.2 < base

theorem BelowBase.mono {base base' : ℕ} (h : base ≤ base') {P : XSystem sig var Unit}
    (hP : BelowBase base P) : BelowBase base' P := fun e he Zs M N heq =>
  ⟨fun z hz => lt_of_lt_of_le ((hP e he Zs M N heq).1 z hz) h,
    fun p hp => lt_of_lt_of_le ((hP e he Zs M N heq).2.1 p hp) h,
    fun p hp => lt_of_lt_of_le ((hP e he Zs M N heq).2.2 p hp) h⟩

theorem BelowBase.tail {base : ℕ} {e : XItem sig var Unit} {P : XSystem sig var Unit}
    (h : BelowBase base (e :: P)) : BelowBase base P :=
  fun e' he' => h e' (List.mem_cons_of_mem _ he')

/-- **The variants are α-variants of the equations, one by one.** -/
theorem forall₂_alphaListFrom : ∀ (P : XSystem sig var Unit), (∀ e ∈ P, XItem.IsEqn e) →
    ∀ {base : ℕ}, BelowBase base P → List.Forall₂ AlphaEqn P (alphaListFrom base P)
  | [], _, _, _ => .nil
  | e :: P, hP, base, hb => by
    obtain ⟨Zs, _, M, N, rfl⟩ := (hP e (List.mem_cons_self ..)).exists
    obtain ⟨hZ, hM, hN⟩ := hb _ (List.mem_cons_self ..) Zs M N rfl
    exact .cons (alphaEqn_alphaEqnAt hZ hM hN)
      (forall₂_alphaListFrom P (fun e' he' => hP e' (List.mem_cons_of_mem _ he'))
        (hb.tail.mono (Nat.le_add_right _ _)))

/-- **Every binder of the variants is at or above the base.** -/
theorem alphaListFrom_binders_ge : ∀ (P : XSystem sig var Unit) {base : ℕ},
    (∀ e ∈ P, XItem.IsEqn e) → ∀ e' ∈ alphaListFrom base P, ∀ Zs' : List (Sigma var),
      e'.binderList = some Zs' → ∀ z ∈ Zs', base ≤ z.2
  | [], _, _, _, h, _, _, _, _ => absurd h List.not_mem_nil
  | e :: P, base, hP, e', he', Zs', hZs', z, hz => by
    rcases List.mem_cons.mp he' with rfl | he'
    · obtain ⟨Zs, _, M, N, rfl⟩ := (hP e (List.mem_cons_self ..)).exists
      exact (alphaEqnAt_binders hZs' z hz).1
    · exact le_trans (Nat.le_add_right _ _)
        (alphaListFrom_binders_ge P (fun e'' he'' => hP e'' (List.mem_cons_of_mem _ he''))
          e' he' Zs' hZs' z hz)

/-- **The variants are equations.** -/
theorem isEqn_of_mem_alphaListFrom : ∀ (P : XSystem sig var Unit) {base : ℕ},
    (∀ e ∈ P, XItem.IsEqn e) → ∀ e' ∈ alphaListFrom base P, XItem.IsEqn e'
  | [], _, _, _, h => absurd h List.not_mem_nil
  | e :: P, base, hP, e', he' => by
    rcases List.mem_cons.mp he' with rfl | he'
    · exact isEqn_alphaEqnAt (hP e (List.mem_cons_self ..)) base
    · exact isEqn_of_mem_alphaListFrom P (fun e'' he'' => hP e'' (List.mem_cons_of_mem _ he''))
        e' he'

/-- The width of the blocks a list of equations takes. -/
def widthSum (P : XSystem sig var Unit) : ℕ := (P.map alphaWidth).sum

@[simp] theorem widthSum_nil : widthSum [] = 0 := rfl

@[simp] theorem widthSum_cons (e : XItem sig var Unit) (P : XSystem sig var Unit) :
    widthSum (e :: P) = alphaWidth e + widthSum P := by
  rw [widthSum, List.map_cons, List.sum_cons]
  rfl

/-- **Every binder of the variants is below the base moved past all the blocks.** -/
theorem alphaListFrom_binders_lt : ∀ (P : XSystem sig var Unit) {base : ℕ},
    (∀ e ∈ P, XItem.IsEqn e) → ∀ e' ∈ alphaListFrom base P, ∀ Zs' : List (Sigma var),
      e'.binderList = some Zs' → ∀ z ∈ Zs', z.2 < base + widthSum P
  | [], _, _, _, h, _, _, _, _ => absurd h List.not_mem_nil
  | e :: P, base, hP, e', he', Zs', hZs', z, hz => by
    rw [widthSum_cons]
    rcases List.mem_cons.mp he' with rfl | he'
    · obtain ⟨Zs, _, M, N, rfl⟩ := (hP e (List.mem_cons_self ..)).exists
      have h1 := (alphaEqnAt_binders hZs' z hz).2
      change z.2 < base + ((binderNums Zs).length + widthSum P)
      exact Nat.lt_of_lt_of_le h1 (Nat.add_le_add_left (Nat.le_add_right _ _) _)
    · have h := alphaListFrom_binders_lt P (fun e'' he'' => hP e'' (List.mem_cons_of_mem _ he''))
        e' he' Zs' hZs' z hz
      rwa [Nat.add_assoc] at h

/-- **Distinct variants have disjoint binders**, their blocks being consecutive. -/
theorem alphaListFrom_pairwise : ∀ (P : XSystem sig var Unit) {base : ℕ},
    (∀ e ∈ P, XItem.IsEqn e) →
    (alphaListFrom base P).Pairwise (fun e e' => ∀ Zs Zs' : List (Sigma var),
      e.binderList = some Zs → e'.binderList = some Zs' → ∀ z ∈ Zs', z ∉ Zs)
  | [], _, _ => .nil
  | e :: P, base, hP => by
    refine List.Pairwise.cons (fun e' he' Zs Zs' hZs hZs' z hz hzZs => ?_)
      (alphaListFrom_pairwise P (fun e'' he'' => hP e'' (List.mem_cons_of_mem _ he'')))
    obtain ⟨Zs₀, _, M, N, rfl⟩ := (hP e (List.mem_cons_self ..)).exists
    have h1 := (alphaEqnAt_binders hZs z hzZs).2
    have h2 : base + (binderNums Zs₀).length ≤ z.2 :=
      alphaListFrom_binders_ge P (fun e'' he'' => hP e'' (List.mem_cons_of_mem _ he''))
        e' he' Zs' hZs' z hz
    exact absurd h2 (Nat.not_le.mpr h1)

end Tool
