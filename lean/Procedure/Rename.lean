import Mathlib.SetTheory.Cardinal.Arithmetic
import Preliminaires.RuleRenaming
import Procedure.Arity
import Procedure.DecompFinite
import Procedure.Subsume
import Procedure.Resolved
import Procedure.Strat

/-!
# Renaming a whole system

§4.1.3's subsumption order is defined modulo a renaming: `Σ ≥ Σ'` when some substitution `ρ`, whose
restriction to `var*(Σ)` is "un renommage bien formé inversible", carries `Φ, Ψ, 𝒞, σ` onto `Φ', Ψ',
𝒞', σ'` and `𝒩` into `𝒩'` (procedure.tex:1652–1660). It is used in exactly two places — as the
stopping condition `lem:comp_std` delivers, and as the hypothesis `lem:term_princ` contradicts — and
both need the renaming to act on a *whole system*, binders included.

The development has never needed that. Every substitution it applies to a system so far substitutes
*into* it — `xSubstFo` at the values, `xSubstSo` at the recipes — and leaves the binders alone,
because that is what a rule of the procedure does. A renaming is the other thing: it moves the
binders too, and nothing about the system changes except the names.

So this file gives the action. A renaming is a sort-preserving map on **variables**
(`Ren`), not a substitution: the thesis writes `ρ` as a substitution and then asks it to be a
renaming, but `pub w` holds a variable and not a term, so the action is only definable at the
sharper type. `Ren.toSubst` is the substitution it is, for the places that read recipes and values.

**A note on the one clause the thesis leaves implicit.** "Bien formé" means arity-preserving — the
alternative branch in the one place a subsumption is built reads "il existe `Y ∈ var*(Σ)` tel que
`ar(Yρ) < ar(Y)`" (procedure.tex:7040–7043). The thesis can leave this to the word "bien formé"
because `ar` is data it carries beside the system: a second-order variable comes with its arity, and
a renaming respecting the structure respects it. Here `ar` is a **reading of the list** — `parLevel`
counts `pub` items and `dedLevel` counts those before a constraint — so the clause has to be stated,
and it is stated as the levels agreeing across the renaming. That is not a choice between readings
of `≥`, though it can look like one: it is the thesis' "renommage bien formé" written out at an
encoding where arity is positional.

What this file proves is that the levels *do* agree as soon as the renaming is injective on the
parameters and the constraint variables — so the clause is not an extra assumption on `ρ` but a
consequence of invertibility, which is what the thesis' phrase bundles.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## The action -/

section Act

/-- **A renaming**: a sort-preserving map on variables. The thesis' `ρ`, at the type its action on
a system needs — a `pub` item holds a variable, not a term. -/
abbrev Ren (S : Signature) (α : S.Srt → Type) : Type := ∀ τ : S.Srt, α τ → α τ

/-- The substitution a renaming is, for the recipes and values. -/
def Ren.toSubst (ρ : Ren S α) : Subst S α α := fun τ x => Term.var (ρ τ x)

/-- **A renaming applied to an item**, binders included — which is what separates this from
`XItem.substFo` and `XItem.substSo`, the two actions the rules of the procedure use. -/
def XItem.ren (ρ : Ren S α) : XItem S α ι → XItem S α ι
  | .pub (τ := τ) w => .pub (ρ τ w)
  | .ded (τ := τ) X t => .ded (ρ τ X) (Val.isubst (diag ρ.toSubst) t)
  | .know M t => .know (M.subst ρ.toSubst) (Val.isubst (diag ρ.toSubst) t)
  | .eq u v => .eq (Val.isubst (diag ρ.toSubst) u) (Val.isubst (diag ρ.toSubst) v)
  | .neq u v => .neq (Val.isubst (diag ρ.toSubst) u) (Val.isubst (diag ρ.toSubst) v)
  | .norm t => .norm (Val.isubst (diag ρ.toSubst) t)
  | .eqn Zs M N =>
      .eqn (Zs.map fun p => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) (M.subst ρ.toSubst) (N.subst ρ.toSubst)
  | .solFo (τ := τ) x t => .solFo (ρ τ x) (Val.isubst (diag ρ.toSubst) t)
  | .solSo (τ := τ) X M => .solSo (ρ τ X) (M.subst ρ.toSubst)

/-- **And to a system**, item by item: the order is untouched, which is what makes every positional
reading survive. -/
def xRen (ρ : Ren S α) (Γ : XSystem S α ι) : XSystem S α ι := Γ.map (XItem.ren ρ)

@[simp] theorem xRen_nil (ρ : Ren S α) : xRen ρ ([] : XSystem S α ι) = [] := rfl

@[simp] theorem xRen_cons (ρ : Ren S α) (it : XItem S α ι) (Γ : XSystem S α ι) :
    xRen ρ (it :: Γ) = XItem.ren ρ it :: xRen ρ Γ := rfl

@[simp] theorem xRen_append (ρ : Ren S α) (Γ Δ : XSystem S α ι) :
    xRen ρ (Γ ++ Δ) = xRen ρ Γ ++ xRen ρ Δ := List.map_append ..

@[simp] theorem length_xRen (ρ : Ren S α) (Γ : XSystem S α ι) :
    (xRen ρ Γ).length = Γ.length := List.length_map ..

theorem mem_xRen_of_mem {ρ : Ren S α} {it : XItem S α ι} {Γ : XSystem S α ι} (h : it ∈ Γ) :
    XItem.ren ρ it ∈ xRen ρ Γ := List.mem_map_of_mem h

@[simp] theorem Ren.toSubst_apply (ρ : Ren S α) (τ : S.Srt) (x : α τ) :
    ρ.toSubst τ x = Term.var (ρ τ x) := rfl

/-- The identity renaming is the identity substitution. -/
@[simp] theorem Ren.toSubst_id :
    (Ren.toSubst (fun _ x => x) : Subst S α α) = Term.idSubst := rfl

/-- A value is unchanged by the identity renaming. -/
theorem Val.isubst_renId {τ : S.Srt} (t : Val S α ι τ) :
    Val.isubst (diag (Term.idSubst : Subst S α α)) t = t := by
  funext i
  rw [Val.isubst]
  exact Term.subst_id _

/-- **And so is an item**, and a system. -/
@[simp] theorem XItem.ren_id (it : XItem S α ι) :
    XItem.ren (fun _ x => x) it = it := by
  cases it <;> simp [XItem.ren, List.map_id'']

@[simp] theorem xRen_id (Γ : XSystem S α ι) : xRen (fun _ x => x) Γ = Γ := by
  rw [xRen, List.map_id'' XItem.ren_id]

/-- **Renamings compose**, at a term and at a value. -/
@[simp] theorem Ren.toSubst_comp (ρ ρ' : Ren S α) :
    (ρ.toSubst.comp ρ'.toSubst : Subst S α α)
      = (Ren.toSubst fun τ x => ρ' τ (ρ τ x)) := rfl

theorem Term.subst_ren_comp (ρ ρ' : Ren S α) {τ : S.Srt} (t : Term S α τ) :
    (t.subst ρ.toSubst).subst ρ'.toSubst
      = t.subst (Ren.toSubst fun ν x => ρ' ν (ρ ν x)) := by
  rw [← Term.subst_comp, Ren.toSubst_comp]

theorem Val.isubst_ren_comp (ρ ρ' : Ren S α) {τ : S.Srt} (t : Val S α ι τ) :
    Val.isubst (diag ρ'.toSubst) (Val.isubst (diag ρ.toSubst) t)
      = Val.isubst (diag (Ren.toSubst fun ν x => ρ' ν (ρ ν x))) t := by
  funext i
  exact Term.subst_ren_comp ρ ρ' (t i)

/-- **And so do renamings of an item and of a system**, which is what makes being a renaming of one
another an *equivalence* and not merely a relation. -/
theorem XItem.ren_comp (ρ ρ' : Ren S α) (it : XItem S α ι) :
    XItem.ren ρ' (XItem.ren ρ it) = XItem.ren (fun τ x => ρ' τ (ρ τ x)) it := by
  cases it <;>
    simp [XItem.ren, Term.subst_ren_comp, Val.isubst_ren_comp, List.map_map, Function.comp_def]

theorem xRen_comp (ρ ρ' : Ren S α) (Γ : XSystem S α ι) :
    xRen ρ' (xRen ρ Γ) = xRen (fun τ x => ρ' τ (ρ τ x)) Γ := by
  rw [xRen, xRen, xRen, List.map_map]
  exact List.map_congr_left fun it _ => XItem.ren_comp ρ ρ' it

/-- **An injective renaming.** What the positional readings need, in a form an induction can
carry. -/
def Ren.Injective (ρ : Ren S α) : Prop := ∀ (τ : S.Srt) (x y : α τ), ρ τ x = ρ τ y → x = y

/-- **An invertible renaming**, the thesis' "renommage inversible": one with a two-sided inverse.
On an infinite supply of variables an injection need not be one, but the thesis asks invertibility
only on `var*(Σ)` — a finite set — and an injection on a finite set extends to a bijection, so
asking it of the whole map loses nothing. That last step is `exists_renInv_of_injOn` below, so the
remark is a theorem and not a reading. -/
structure RenInv (ρ σ : Ren S α) : Prop where
  left : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x
  right : ∀ (τ : S.Srt) (x : α τ), ρ τ (σ τ x) = x

/-- **An injective renaming of a finite set of variables extends to an invertible one.** This is
the remark the header makes, as a theorem: the thesis asks `ρ|var*(Σ)` to be an invertible
well-formed renaming and `XSubsumes` asks for a globally invertible `Ren`, and on an infinite supply
of variables the two are the same thing — an injection on a finite set extends to a bijection, the
complement of a finite set in an infinite type having the cardinality of the type. -/
theorem exists_renInv_of_injOn [∀ τ : S.Srt, Infinite (α τ)] (V : Finset (Sigma α))
    (f : (p : Sigma α) → α p.1)
    (hinj : ∀ p ∈ V, ∀ q ∈ V, p.1 = q.1 →
      (⟨p.1, f p⟩ : Sigma α) = ⟨q.1, f q⟩ → p = q) :
    ∃ ρ σ : Ren S α, RenInv ρ σ ∧ ∀ p ∈ V, ρ p.1 p.2 = f p := by
  classical
  have key : ∀ τ : S.Srt, ∃ g : α τ ≃ α τ,
      ∀ x : α τ, (⟨τ, x⟩ : Sigma α) ∈ V → g x = f ⟨τ, x⟩ := by
    intro τ
    set W : Set (α τ) := {x : α τ | (⟨τ, x⟩ : Sigma α) ∈ V} with hW
    have hWfin : W.Finite := by
      refine Set.Finite.preimage (fun x _ y _ hxy => ?_) V.finite_toSet
      simpa using hxy
    have hf' : ∀ y : α τ, ∃ z : α τ, z = f (⟨τ, y⟩ : Sigma α) := fun y => ⟨_, rfl⟩
    choose f' hf'eq using hf'
    have hembinj : Function.Injective (fun x : W => f' x.1) := by
      intro x y hxy
      have hx : (⟨τ, x.1⟩ : Sigma α) ∈ V := x.2
      have hy : (⟨τ, y.1⟩ : Sigma α) ∈ V := y.2
      have hxy' : (⟨τ, f (⟨τ, x.1⟩ : Sigma α)⟩ : Sigma α)
          = ⟨τ, f (⟨τ, y.1⟩ : Sigma α)⟩ := by
        rw [← hf'eq x.1, ← hf'eq y.1]
        exact congrArg (fun z : α τ => (⟨τ, z⟩ : Sigma α)) hxy
      have hpq := hinj _ hx _ hy rfl hxy'
      exact Subtype.ext (by simpa using hpq)
    have hlt : Cardinal.mk W < Cardinal.mk (α τ) :=
      lt_of_lt_of_le (Set.Finite.lt_aleph0 hWfin) (Cardinal.aleph0_le_mk (α τ))
    obtain ⟨g, hg⟩ := Cardinal.extend_function_of_lt ⟨_, hembinj⟩ hlt ⟨Equiv.refl _⟩
    refine ⟨g, fun x hx => ?_⟩
    have hgx := hg ⟨x, hx⟩
    simp only [Function.Embedding.coeFn_mk] at hgx
    rw [hgx, hf'eq x]
  choose g hg using key
  refine ⟨fun τ x => g τ x, fun τ x => (g τ).symm x,
    ⟨fun τ x => (g τ).symm_apply_apply x, fun τ x => (g τ).apply_symm_apply x⟩, ?_⟩
  intro p hp
  exact hg p.1 p.2 hp

/-- **An injection on a finite set extends to a permutation that moves nothing else**: the finite
set and its image are finite and of the same size, so the complement of the set inside their union
matches the complement of the image, and any bijection between those two closes the permutation
off; everything outside the union is left alone. -/
theorem exists_perm_extend {β : Type} {A : Set β} (hA : A.Finite) (f : β → β)
    (hinj : ∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y) :
    ∃ g : β ≃ β, (∀ x ∈ A, g x = f x) ∧ ∀ x ∉ A, x ∉ f '' A → g x = x := by
  classical
  have hmemA : ∀ x, x ∈ hA.toFinset ↔ x ∈ A := fun x => Set.Finite.mem_toFinset hA
  set A' : Finset β := hA.toFinset with hA'def
  set B' : Finset β := A'.image f with hB'def
  have hmemB : ∀ x, x ∈ B' ↔ x ∈ f '' A := by
    intro x
    rw [hB'def, Finset.mem_image]
    exact ⟨fun ⟨y, hy, hyx⟩ => ⟨y, (hmemA y).mp hy, hyx⟩,
      fun ⟨y, hy, hyx⟩ => ⟨y, (hmemA y).mpr hy, hyx⟩⟩
  set S' : Finset β := A' ∪ B' with hS'def
  have hcard : A'.card = B'.card :=
    (Finset.card_image_of_injOn fun x hx y hy hxy =>
      hinj x ((hmemA x).mp hx) y ((hmemA y).mp hy) hxy).symm
  have hsd : (S' \ A').card = (S' \ B').card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_union_left : A' ⊆ S'),
      Finset.card_sdiff_of_subset (Finset.subset_union_right : B' ⊆ S'), hcard]
  have e : ↥(S' \ A') ≃ ↥(S' \ B') := Fintype.equivOfCardEq (by simpa using hsd)
  set h : β → β := fun x => if hx : x ∈ A' then f x
    else if hx' : x ∈ S' \ A' then (e ⟨x, hx'⟩ : β) else x with hdef
  have hval1 : ∀ x ∈ A', h x = f x := by
    intro x hx
    simp only [hdef, hx, dite_true]
  have hval2 : ∀ (x : β) (hx' : x ∈ S' \ A'), h x = (e ⟨x, hx'⟩ : β) := by
    intro x hx'
    have hx : x ∉ A' := (Finset.mem_sdiff.mp hx').2
    simp only [hdef, hx, dite_false, hx', dite_true]
  have hval3 : ∀ x ∉ S', h x = x := by
    intro x hx
    have h1 : x ∉ A' := fun hc => hx (Finset.mem_union_left _ hc)
    have h2 : x ∉ S' \ A' := fun hc => hx (Finset.mem_sdiff.mp hc).1
    simp only [hdef, h1, dite_false, h2, dite_false]
  -- the three regions go to three disjoint regions, which is injectivity and surjectivity both
  have hmapB : ∀ x : β, x ∈ A' ↔ h x ∈ B' := by
    intro x
    refine ⟨fun hx => by rw [hval1 x hx, hB'def]; exact Finset.mem_image_of_mem f hx, ?_⟩
    intro hx
    by_contra hc
    by_cases hxS : x ∈ S'
    · have hx' : x ∈ S' \ A' := Finset.mem_sdiff.mpr ⟨hxS, hc⟩
      rw [hval2 x hx'] at hx
      exact (Finset.mem_sdiff.mp (e ⟨x, hx'⟩).2).2 hx
    · rw [hval3 x hxS] at hx
      exact hxS (Finset.mem_union_right _ hx)
  have hmapS : ∀ x : β, x ∈ S' ↔ h x ∈ S' := by
    intro x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · by_cases hc : x ∈ A'
      · exact Finset.mem_union_right _ ((hmapB x).mp hc)
      · have hx' : x ∈ S' \ A' := Finset.mem_sdiff.mpr ⟨hx, hc⟩
        rw [hval2 x hx']
        exact (Finset.mem_sdiff.mp (e ⟨x, hx'⟩).2).1
    · by_contra hc
      rw [hval3 x hc] at hx
      exact hc hx
  have hinjh : Function.Injective h := by
    intro x y hxy
    by_cases hx : x ∈ A'
    · have hy : y ∈ A' := (hmapB y).mpr (by rw [← hxy]; exact (hmapB x).mp hx)
      refine hinj x ((hmemA x).mp hx) y ((hmemA y).mp hy) ?_
      rw [← hval1 x hx, ← hval1 y hy, hxy]
    · have hy : y ∉ A' := fun hc =>
        hx ((hmapB x).mpr (by rw [hxy]; exact (hmapB y).mp hc))
      by_cases hxS : x ∈ S'
      · have hyS : y ∈ S' := (hmapS y).mpr (by rw [← hxy]; exact (hmapS x).mp hxS)
        have hx' : x ∈ S' \ A' := Finset.mem_sdiff.mpr ⟨hxS, hx⟩
        have hy' : y ∈ S' \ A' := Finset.mem_sdiff.mpr ⟨hyS, hy⟩
        have h1 : (e ⟨x, hx'⟩ : β) = (e ⟨y, hy'⟩ : β) := by
          rw [← hval2 x hx', ← hval2 y hy', hxy]
        exact congrArg Subtype.val (e.injective (Subtype.ext h1))
      · have hyS : y ∉ S' := fun hc =>
          hxS ((hmapS x).mpr (by rw [hxy]; exact (hmapS y).mp hc))
        rw [← hval3 x hxS, ← hval3 y hyS, hxy]
  have hsurj : Function.Surjective h := by
    intro y
    by_cases hy : y ∈ B'
    · rw [hB'def, Finset.mem_image] at hy
      obtain ⟨x, hx, hxy⟩ := hy
      exact ⟨x, by rw [hval1 x hx, hxy]⟩
    · by_cases hyS : y ∈ S'
      · have hy' : y ∈ S' \ B' := Finset.mem_sdiff.mpr ⟨hyS, hy⟩
        obtain ⟨⟨x, hx⟩, hxe⟩ := e.surjective ⟨y, hy'⟩
        exact ⟨x, by rw [hval2 x hx, congrArg Subtype.val hxe]⟩
      · exact ⟨y, hval3 y hyS⟩
  refine ⟨Equiv.ofBijective h ⟨hinjh, hsurj⟩, fun x hx => hval1 x ((hmemA x).mpr hx),
    fun x hx hx' => hval3 x fun hc => ?_⟩
  rcases Finset.mem_union.mp hc with hc' | hc'
  · exact hx ((hmemA x).mp hc')
  · exact hx' ((hmemB x).mp hc')

/-- **And so an injective renaming of a finite set of variables extends to an invertible one that is
the identity off that set and its image** — which `exists_renInv_of_injOn` does not give: that one
goes through `Cardinal.extend_function_of_lt`, which says nothing about the rest of the supply. The
difference is what the two reservations need: they are conditions on the renaming *outside*
`var*(Σ)`, so they can only be discharged from freshness if the renaming is known to fix everything
there. Note that this version needs no infinite supply of variables: the extension is a permutation
of a finite set, not a choice of fresh names. -/
theorem exists_renInv_of_injOn_fix (V : Finset (Sigma α))
    (f : (p : Sigma α) → α p.1)
    (hinj : ∀ p ∈ V, ∀ q ∈ V, p.1 = q.1 →
      (⟨p.1, f p⟩ : Sigma α) = ⟨q.1, f q⟩ → p = q) :
    ∃ ρ σ : Ren S α, RenInv ρ σ ∧ (∀ p ∈ V, ρ p.1 p.2 = f p) ∧
      ∀ p : Sigma α, p ∉ V → (∀ q ∈ V, (⟨q.1, f q⟩ : Sigma α) ≠ p) → ρ p.1 p.2 = p.2 := by
  classical
  have key : ∀ τ : S.Srt, ∃ g : α τ ≃ α τ,
      (∀ x : α τ, (⟨τ, x⟩ : Sigma α) ∈ V → g x = f ⟨τ, x⟩) ∧
      ∀ x : α τ, (⟨τ, x⟩ : Sigma α) ∉ V →
        (∀ q ∈ V, (⟨q.1, f q⟩ : Sigma α) ≠ ⟨τ, x⟩) → g x = x := by
    intro τ
    have hWfin : {x : α τ | (⟨τ, x⟩ : Sigma α) ∈ V}.Finite := by
      refine Set.Finite.preimage (fun x _ y _ hxy => ?_) V.finite_toSet
      simpa using hxy
    have hinj' : ∀ x ∈ {x : α τ | (⟨τ, x⟩ : Sigma α) ∈ V},
        ∀ y ∈ {x : α τ | (⟨τ, x⟩ : Sigma α) ∈ V},
        f (⟨τ, x⟩ : Sigma α) = f (⟨τ, y⟩ : Sigma α) → x = y := by
      intro x hx y hy hxy
      simpa using hinj ⟨τ, x⟩ hx ⟨τ, y⟩ hy rfl (by rw [hxy])
    obtain ⟨g, hg1, hg2⟩ := exists_perm_extend hWfin (fun x => f (⟨τ, x⟩ : Sigma α)) hinj'
    refine ⟨g, hg1, fun x hx hx' => hg2 x hx ?_⟩
    rintro ⟨y, hy, hyx⟩
    refine hx' ⟨τ, y⟩ hy ?_
    dsimp only at hyx ⊢
    rw [hyx]
  choose g hg1 hg2 using key
  exact ⟨fun τ x => g τ x, fun τ x => (g τ).symm x,
    ⟨fun τ x => (g τ).symm_apply_apply x, fun τ x => (g τ).apply_symm_apply x⟩,
    fun p hp => hg1 p.1 p.2 hp, fun p hp hp' => hg2 p.1 p.2 hp hp'⟩

theorem RenInv.injective {ρ σ : Ren S α} (h : RenInv ρ σ) : Ren.Injective ρ :=
  fun τ x y hc => by rw [← h.left τ x, hc, h.left]

theorem RenInv.symm {ρ σ : Ren S α} (h : RenInv ρ σ) : RenInv σ ρ := ⟨h.right, h.left⟩

/-- **A renaming injective on a term's variables agrees there with an invertible one**, which is
the identity away from those variables and their images. This is the thesis' "renommage" read as a
bijection: a `renClosureInj` copy is only injective on the rule's variables, and the covers at the
closure want the copy as the image of the rule under an invertible renaming. -/
theorem exists_renInv_of_isRen_injOnVars [DecidableEq (Sigma α)] {θ : Subst S α α}
    (hθ : IsRen θ) {τ₀ : S.Srt} {l : Term S α τ₀} (hinj : InjOnVars θ l) :
    ∃ ρ' σ' : Ren S α, RenInv ρ' σ' ∧ (∀ p ∈ l.varFinset, ρ'.toSubst p.1 p.2 = θ p.1 p.2) ∧
      ∀ p : Sigma α, p ∉ l.varFinset →
        (∀ q ∈ l.varFinset, ∀ y : α q.1, θ q.1 q.2 = Term.var y → (⟨q.1, y⟩ : Sigma α) ≠ p) →
        ρ' p.1 p.2 = p.2 := by
  classical
  -- the renaming as a map on variables, and its invertible extension
  let f : (p : Sigma α) → α p.1 := fun p => (hθ p.1 p.2).choose
  have hf : ∀ p : Sigma α, θ p.1 p.2 = Term.var (f p) := fun p => (hθ p.1 p.2).choose_spec
  have hinj' : ∀ p ∈ l.varFinset, ∀ q ∈ l.varFinset, p.1 = q.1 →
      (⟨p.1, f p⟩ : Sigma α) = ⟨q.1, f q⟩ → p = q := by
    rintro ⟨τ, x⟩ hp ⟨τ', y⟩ hq hτ hfeq
    cases hτ
    have hxy : θ τ x = θ τ y := by
      rw [hf ⟨τ, x⟩, hf ⟨τ, y⟩]
      exact congrArg Term.var (eq_of_heq (Sigma.mk.injEq .. ▸ hfeq).2)
    cases hinj τ x y hp hq hxy
    rfl
  obtain ⟨ρ', σ', hinv, hagree, hfix⟩ := exists_renInv_of_injOn_fix l.varFinset f hinj'
  refine ⟨ρ', σ', hinv, fun p hp => ?_, fun p hp hθ' => hfix p hp fun q hq => hθ' q hq (f q) (hf q)⟩
  rw [Ren.toSubst_apply, hagree p hp, hf p]

/-- **Undoing a renaming on a term.** -/
theorem Term.subst_ren_ren {ρ σ : Ren S α} (h : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x)
    {τ : S.Srt} (t : Term S α τ) : (t.subst ρ.toSubst).subst σ.toSubst = t := by
  rw [Term.subst_subst]
  have hid : (fun (υ : S.Srt) (x : α υ) => Term.subst σ.toSubst (ρ.toSubst υ x))
      = (Term.idSubst : Subst S α α) := by
    funext υ x
    change Term.subst σ.toSubst (Term.var (ρ υ x)) = Term.var x
    rw [Term.subst_var, Ren.toSubst_apply, h]
  rw [hid, Term.subst_id]

/-- **So a renaming is injective on terms.** -/
theorem Term.subst_ren_injective {ρ σ : Ren S α}
    (h : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x) {τ : S.Srt} {a b : Term S α τ}
    (hab : a.subst ρ.toSubst = b.subst ρ.toSubst) : a = b := by
  rw [← Term.subst_ren_ren h a, hab, Term.subst_ren_ren h b]

/-- A renaming is one of §4.1's renamings of a rewrite rule. -/
theorem Ren.isRen_toSubst (ρ : Ren S α) : IsRen ρ.toSubst := fun τ x => ⟨ρ τ x, rfl⟩

/-- **A substitution does not turn a non-variable into a variable** — which is what `Narrowing`'s
premise on the rule's left-hand side needs of the renaming. -/
theorem Term.subst_ne_var_of_ne_var {β : S.Srt → Type} {θ : Subst S α β} {τ : S.Srt}
    {t : Term S α τ} (h : ∀ y : α τ, t ≠ Term.var y) (y : β τ) : t.subst θ ≠ Term.var y := by
  cases t with
  | var x => exact absurd rfl (h x)
  | app f hf ts => rw [Term.subst_app]; exact fun hc => absurd hc (by simp)

/-- **And on a value.** -/
theorem Val.isubst_ren_ren {ρ σ : Ren S α}
    (h : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x) {τ : S.Srt} (t : Val S α ι τ) :
    Val.isubst (diag σ.toSubst) (Val.isubst (diag ρ.toSubst) t) = t := by
  funext i
  rw [Val.isubst, Val.isubst]
  exact Term.subst_ren_ren h (t i)

/-- **So a renaming undone is the identity**, item by item. -/
theorem XItem.ren_ren {ρ σ : Ren S α} (h : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x)
    (it : XItem S α ι) : XItem.ren σ (XItem.ren ρ it) = it := by
  cases it <;>
    simp [XItem.ren, h, Term.subst_ren_ren h, Val.isubst_ren_ren h, List.map_map,
      Function.comp_def, List.map_id'']

/-- **And so is a renamed system undone.** -/
theorem xRen_xRen {ρ σ : Ren S α} (h : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x)
    (Γ : XSystem S α ι) : xRen σ (xRen ρ Γ) = Γ := by
  rw [xRen, xRen, List.map_map]
  exact List.map_id'' (fun it => XItem.ren_ren h it) Γ

/-- **An environment rule stays one**, which is the premise `Project` and `Discard` read. -/
theorem xRule_ren (ρ : Ren S α) {Γ : XSystem S α ι} {τ : S.Srt} {M : Term S α τ}
    {t : Val S α ι τ} (h : XRule Γ M t) :
    XRule (xRen ρ Γ) (M.subst ρ.toSubst) (Val.isubst (diag ρ.toSubst) t) :=
  mem_xRen_of_mem h

/-- A renamed value whose components are an application distributes over the arguments. -/
theorem isubst_diag_app (θ : Subst S α α) {τ : S.Srt} (f : S.Op) (hf : S.resSort f = τ)
    (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)) :
    Val.isubst (diag θ) (fun j => Term.app f hf fun i => ts i j)
      = fun j => Term.app f hf fun i => Val.isubst (diag θ) (ts i) j := by
  funext j
  rw [Val.isubst, Term.subst_app]
  rfl

/-- **A renamed system built by mapping a list**, which is how both `Context` rules build the
block they insert. -/
theorem xRen_map {β : Type} (ρ : Ren S α) (f : β → XItem S α ι) (bs : List β) :
    xRen ρ (bs.map f) = bs.map fun b => XItem.ren ρ (f b) := List.map_map ..

@[simp] theorem xRen_ofFn {n : ℕ} (ρ : Ren S α) (g : Fin n → XItem S α ι) :
    xRen ρ (List.ofFn g) = List.ofFn fun i => XItem.ren ρ (g i) := List.map_ofFn ..

end Act

/-! ## The positional readings survive -/

section Levels

/-- **A renaming carries a parameter to a parameter**, and nothing else to one. -/
@[simp] theorem XItem.par_ren (ρ : Ren S α) (it : XItem S α ι) :
    XItem.par (XItem.ren ρ it) = (XItem.par it).map fun p => (⟨p.1, ρ p.1 p.2⟩ : Sigma α) := by
  cases it <;> rfl

/-- **And a constraint's variable to a constraint's variable.** -/
@[simp] theorem XItem.dedVar_ren (ρ : Ren S α) (it : XItem S α ι) :
    XItem.dedVar (XItem.ren ρ it)
      = (XItem.dedVar it).map fun p => (⟨p.1, ρ p.1 p.2⟩ : Sigma α) := by
  cases it <;> rfl

/-- **So the number of parameters is unchanged**: `k₀` is the same on both sides of a renaming. -/
@[simp] theorem nPars_xRen (ρ : Ren S α) (Γ : XSystem S α ι) : nPars (xRen ρ Γ) = nPars Γ := by
  induction Γ with
  | nil => rfl
  | cons it rest ih =>
    rw [nPars, nPars] at ih
    rw [xRen_cons, nPars, nPars, List.filter_cons, List.filter_cons, XItem.par_ren,
      Option.isSome_map]
    by_cases h : (XItem.par it).isSome = true
    · simp [h, ih]
    · simp [h, ih]

theorem Ren.sigma_ne {ρ : Ren S α} (hρ : ρ.Injective) :
    ∀ {p q : Sigma α}, p ≠ q → (⟨p.1, ρ p.1 p.2⟩ : Sigma α) ≠ ⟨q.1, ρ q.1 q.2⟩ := by
  rintro ⟨τ, x⟩ ⟨υ, y⟩ h hc
  simp only [Sigma.mk.injEq] at hc
  obtain ⟨rfl, hxy⟩ := hc
  exact h (by rw [hρ _ _ _ (eq_of_heq hxy)])

theorem Ren.sigma_injective {ρ : Ren S α} (hρ : Ren.Injective ρ) :
    Function.Injective fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α) :=
  fun p q h => by by_contra hc; exact Ren.sigma_ne hρ hc h

variable [DecidableEq (Sigma α)]

/-- **A parameter's level survives a renaming**: the recursion matches a `pub` item's variable
against the one it is looking for, and an injective renaming cannot bring two of them together.

This is the thesis' "renommage **bien formé**" — the clause it leaves to that phrase, arity being
data it carries beside the system where here it is read off the list. So it is not an extra
assumption on `ρ` at all: invertibility already gives it. -/
theorem parLevel?_xRen {ρ : Ren S α} (hρ : ρ.Injective) :
    ∀ (Γ : XSystem S α ι) (p : Sigma α),
      parLevel? (xRen ρ Γ) ⟨p.1, ρ p.1 p.2⟩ = parLevel? Γ p := by
  intro Γ
  induction Γ with
  | nil => intro p; rfl
  | cons it rest ih =>
    intro p
    rw [xRen_cons, parLevel?, parLevel?, XItem.par_ren]
    cases hit : XItem.par it with
    | none => simpa using ih p
    | some q =>
      simp only [Option.map_some]
      by_cases hq : q = p
      · subst hq
        simp
      · simp [Ren.sigma_ne hρ hq, hq, ih p]

theorem parLevel_xRen {ρ : Ren S α} (hρ : ρ.Injective) (Γ : XSystem S α ι) (p : Sigma α) :
    parLevel (xRen ρ Γ) ⟨p.1, ρ p.1 p.2⟩ = parLevel Γ p := by
  rw [parLevel, parLevel, parLevel?_xRen hρ]

/-- **And so does a constraint variable's arity**, by the same argument at the other reading. -/
theorem dedLevel?_xRen {ρ : Ren S α} (hρ : ρ.Injective) :
    ∀ (Γ : XSystem S α ι) (p : Sigma α),
      dedLevel? (xRen ρ Γ) ⟨p.1, ρ p.1 p.2⟩ = dedLevel? Γ p := by
  intro Γ
  induction Γ with
  | nil => intro p; rfl
  | cons it rest ih =>
    intro p
    rw [xRen_cons, dedLevel?, dedLevel?, XItem.dedVar_ren]
    by_cases hd : XItem.dedVar it = some p
    · rw [hd]
      simp
    · have hne : (XItem.dedVar it).map (fun r => (⟨r.1, ρ r.1 r.2⟩ : Sigma α))
          ≠ some ⟨p.1, ρ p.1 p.2⟩ := by
        cases hdv : XItem.dedVar it with
        | none => simp
        | some q =>
          rw [hdv] at hd
          simp only [Option.map_some, ne_eq, Option.some.injEq]
          exact Ren.sigma_ne hρ fun hc => hd (by rw [hc])
      cases hpar : XItem.par it with
      | none => simp [hne, hd, XItem.par_ren, hpar, ih p]
      | some q => simp [hne, hd, XItem.par_ren, hpar, ih p]

theorem dedLevel_xRen {ρ : Ren S α} (hρ : ρ.Injective) (Γ : XSystem S α ι) (p : Sigma α) :
    dedLevel (xRen ρ Γ) ⟨p.1, ρ p.1 p.2⟩ = dedLevel Γ p := by
  rw [dedLevel, dedLevel, dedLevel?_xRen hρ]

end Levels

/-! ## The levels ignore the normality conditions and the records -/

section Drop

/-- **The slack items carry no term of the system**, so dropping them leaves `st(Σ)` alone: a
normality condition and a record are neither an environment rule nor a constraint. -/
theorem flatMap_measVals_xDropSlack (Γ : XSystem S α ι) :
    (xDropSlack Γ).flatMap XItem.measVals = Γ.flatMap XItem.measVals := by
  induction Γ with
  | nil => rfl
  | cons it rest ih =>
    by_cases hit : XItem.isSlack it = true
    · rw [xDropSlack_cons_slack hit, ih, List.flatMap_cons,
        show XItem.measVals it = [] from by
          cases it <;> simp_all [XItem.isSlack, XItem.measVals],
        List.nil_append]
    · rw [xDropSlack_cons_not_slack (by simpa using hit), List.flatMap_cons, List.flatMap_cons,
        ih]

theorem xSt_xDropSlack (Γ : XSystem S α ι) (i : ι) : xSt (xDropSlack Γ) i = xSt Γ i := by
  rw [xSt, xSt, flatMap_measVals_xDropSlack]

section Kept

variable [DecidableEq (Sigma α)]

/-- **A constraint of `K`** — or anything that is no constraint at all. -/
def XItem.dedIn (K : List (Sigma α)) : XItem S α ι → Bool
  | .ded (τ := τ) X _ => decide ((⟨τ, X⟩ : Sigma α) ∈ K)
  | _ => true

@[simp] theorem XItem.dedIn_substSo (K : List (Sigma α)) (μ : Subst S α α)
    (it : XItem S α ι) : XItem.dedIn K (XItem.substSo μ it) = XItem.dedIn K it := by
  cases it <;> rfl

/-- **What `≥` compares, with the constraints outside `K` dropped.** Splitting `xDropSlack` into
`xFrameList` and `xDedList` is *not* enough to compare two systems under `≥`: that order asks the
**one** list to agree, and two systems can agree on the rules of `Φ` in order and on the constraints
in order while interleaving the two differently. So the endgame's list equality is read here, on one
list; the two parts then serve as the **length** count (`length_xKeptList`) that turns the run's
sublist into an equality. -/
def xKeptList (K : List (Sigma α)) (Γ : XSystem S α ι) : XSystem S α ι :=
  Γ.filter fun it => !XItem.isSlack it && XItem.dedIn K it

@[simp] theorem xKeptList_append (K : List (Sigma α)) (A B : XSystem S α ι) :
    xKeptList K (A ++ B) = xKeptList K A ++ xKeptList K B := List.filter_append ..

theorem xKeptList_subset {K : List (Sigma α)} {Γ : XSystem S α ι} : xKeptList K Γ ⊆ Γ :=
  fun _ h => List.mem_of_mem_filter h

theorem xKeptList_cons_slack {it : XItem S α ι} (K : List (Sigma α))
    (h : XItem.isSlack it = true) (Γ : XSystem S α ι) :
    xKeptList K (it :: Γ) = xKeptList K Γ := by
  rw [xKeptList, List.filter_cons, xKeptList]
  simp [h]

theorem xKeptList_cons_ded_of_mem {τ : S.Srt} {X : α τ} {t : Val S α ι τ} {K : List (Sigma α)}
    (h : (⟨τ, X⟩ : Sigma α) ∈ K) (Γ : XSystem S α ι) :
    xKeptList K (XItem.ded X t :: Γ) = XItem.ded X t :: xKeptList K Γ := by
  rw [xKeptList, List.filter_cons, xKeptList]
  simp [XItem.isSlack, XItem.dedIn, h]

theorem xKeptList_cons_ded_of_not_mem {τ : S.Srt} {X : α τ} {t : Val S α ι τ}
    {K : List (Sigma α)} (h : (⟨τ, X⟩ : Sigma α) ∉ K) (Γ : XSystem S α ι) :
    xKeptList K (XItem.ded X t :: Γ) = xKeptList K Γ := by
  rw [xKeptList, List.filter_cons, xKeptList]
  simp [XItem.isSlack, XItem.dedIn, h]

@[simp] theorem XItem.dedIn_substFo (K : List (Sigma α)) (μ : Subst S α α)
    (it : XItem S α ι) : XItem.dedIn K (XItem.substFo μ it) = XItem.dedIn K it := by
  cases it <;> rfl

theorem xKeptList_xSubstFo (K : List (Sigma α)) (μ : Subst S α α) (Γ : XSystem S α ι) :
    xKeptList K (xSubstFo μ Γ) = xSubstFo μ (xKeptList K Γ) := by
  rw [xKeptList, xKeptList, xSubstFo, xSubstFo, List.filter_map]
  congr 1
  refine List.filter_congr fun it _ => ?_
  rw [Function.comp_apply, XItem.isSlack_substFo, XItem.dedIn_substFo]

theorem xKeptList_xSubstSo (K : List (Sigma α)) (ρ : Subst S α α) (Γ : XSystem S α ι) :
    xKeptList K (xSubstSo ρ Γ) = xSubstSo ρ (xKeptList K Γ) := by
  rw [xKeptList, xKeptList, xSubstSo, xSubstSo, List.filter_map]
  congr 1
  refine List.filter_congr fun it _ => ?_
  rw [Function.comp_apply, XItem.isSlack_substSo, XItem.dedIn_substSo]

/-- **A block of records and conditions contributes nothing to it.** -/
theorem xKeptList_eq_nil {A : XSystem S α ι} {K : List (Sigma α)}
    (h : ∀ it ∈ A, XItem.isSlack it = true ∨ XItem.dedIn K it = false) :
    xKeptList K A = [] := by
  rw [xKeptList, List.filter_eq_nil_iff]
  intro it hit
  rcases h it hit with hc | hc
  · simp [hc]
  · simp [hc]

theorem xKeptList_xRecordsFo (K : List (Sigma α)) (xs : List (Sigma α)) (μ : Subst S α α) :
    xKeptList K (xRecordsFo (ι := ι) xs μ) = [] := by
  refine xKeptList_eq_nil fun it hit => ?_
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hit
  exact Or.inl rfl

/-- **With every constraint tracked it is all of `xDropSlack`**, which is the shape `≥` reads. -/
theorem xKeptList_eq_xDropSlack {K : List (Sigma α)} {Γ : XSystem S α ι}
    (h : ∀ p ∈ xDedList Γ, p ∈ K) : xKeptList K Γ = xDropSlack Γ := by
  induction Γ with
  | nil => rfl
  | cons it rest ih =>
    cases it with
    | ded X t =>
      rw [xKeptList_cons_ded_of_mem (h _ (by rw [xDedList_cons_ded]; exact List.mem_cons_self ..)),
        xDropSlack_cons_not_slack rfl,
        ih fun p hp => h p (by rw [xDedList_cons_ded]; exact List.mem_cons_of_mem _ hp)]
    | _ =>
      first
        | rw [xKeptList_cons_slack _ rfl, xDropSlack_cons_slack rfl,
            ih fun p hp => h p (by rwa [xDedList_cons_of_none rfl])]
        | rw [xKeptList, List.filter_cons, xDropSlack_cons_not_slack rfl, ← xKeptList,
            ih fun p hp => h p (by rwa [xDedList_cons_of_none rfl])]
          simp [XItem.isSlack, XItem.dedIn]

theorem xKeptList_cons_keep {it : XItem S α ι} (K : List (Sigma α))
    (hs : XItem.isSlack it = false) (hd : XItem.dedIn K it = true) (Γ : XSystem S α ι) :
    xKeptList K (it :: Γ) = it :: xKeptList K Γ := by
  rw [xKeptList, List.filter_cons, xKeptList]
  simp [hs, hd]

/-- **Its length is what the two parts count**: every item it keeps is a rule `≥` compares or a
constraint of `K`. This is what makes the endgame's two list equalities add up to the one `≥`
asks for. -/
theorem length_xKeptList (K : List (Sigma α)) (Γ : XSystem S α ι) :
    (xKeptList K Γ).length
      = (xFrameList Γ).length + ((xDedList Γ).filter (· ∈ K)).length := by
  induction Γ with
  | nil => rfl
  | cons it rest ih =>
    cases it with
    | ded X t =>
      rw [xFrameList_cons_ded, xDedList_cons_ded]
      by_cases hc : (⟨_, X⟩ : Sigma α) ∈ K
      · rw [xKeptList_cons_ded_of_mem hc, List.filter_cons_of_pos (by simpa using hc),
          List.length_cons, List.length_cons, ih]
        omega
      · rw [xKeptList_cons_ded_of_not_mem hc, List.filter_cons_of_neg (by simpa using hc), ih]
    | _ =>
      first
        | rw [xKeptList_cons_slack _ rfl, xFrameList_cons_slack rfl, xDedList_cons_of_none rfl, ih]
        | · rw [xDedList_cons_of_none rfl, xFrameList, List.filter_cons_of_pos (by rfl),
                ← xFrameList, xKeptList, List.filter_cons_of_pos (by rfl), ← xKeptList,
                List.length_cons, List.length_cons, ih]
            omega

end Kept


/-! ### What a `Context` rule's block contributes to it

The endgame compares the system a phase reaches with the one the step before it started from, so
what the step *inserted* has to come out of the comparison. These four say it does: the block's
constraints are fresh, hence untracked; its normality conditions and its equation are slack; and the
one item that survives is `Context-1`'s own rule — the item the phase's `Discard` then takes away
again.
-/

section KeptBlock

variable [Kinds S] [DecidableEq (Sigma α)] {K : List (Sigma α)} {τ₀ : S.Srt}
  {l r : Term S α τ₀} {d : Decomp l} {Ys : (q : Sigma (Hole S α)) → α q.1}
  {rcp rcp' : Subst S (Hole S α) α}

theorem xKeptList_constraints (hYs : ∀ q ∈ d.ys, (⟨q.1, Ys q⟩ : Sigma α) ∉ K) :
    xKeptList K (d.constraints (ι := ι) Ys) = [] := by
  refine xKeptList_eq_nil fun it hit => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hit
  exact Or.inr (by simp [XItem.dedIn, hYs q hq])

theorem xKeptList_norms : xKeptList K (d.norms (ι := ι)) = [] := by
  refine xKeptList_eq_nil fun it hit => ?_
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp hit
  exact Or.inl rfl

/-- **`Context-2`'s block contributes nothing.** -/
theorem xKeptList_block₂ {ctx' : Term S (Hole S α) τ₀}
    (hYs : ∀ q ∈ d.ys, (⟨q.1, Ys q⟩ : Sigma α) ∉ K) :
    xKeptList K (d.block₂ (ι := ι) Ys rcp ctx') = [] := by
  have hb : d.block₂ (ι := ι) Ys rcp ctx' = d.constraints Ys ++ d.norms ++
      [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (ctx'.subst rcp)] := rfl
  rw [hb, xKeptList_append, xKeptList_append, xKeptList_constraints hYs, xKeptList_norms,
    xKeptList_cons_slack K (rfl : XItem.isSlack
      (XItem.eqn (ι := ι) (d.binders Ys) (d.ctx.subst rcp) (ctx'.subst rcp)) = true)]
  rfl

/-- **And `Context-1`'s block contributes exactly the rule it derives.** -/
theorem xKeptList_block₁ (hYs : ∀ q ∈ d.ys, (⟨q.1, Ys q⟩ : Sigma α) ∉ K) :
    xKeptList K (d.block₁ (ι := ι) Ys rcp rcp' r)
      = [XItem.know (d.ctx.subst rcp') (fun _ : ι => r)] := by
  have hb : d.block₁ (ι := ι) Ys rcp rcp' r = d.constraints Ys ++ d.norms ++
      [XItem.know (d.ctx.subst rcp') (fun _ : ι => r),
        XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')] := rfl
  rw [hb, xKeptList_append, xKeptList_append, xKeptList_constraints hYs, xKeptList_norms,
    xKeptList_cons_keep K rfl rfl, xKeptList_cons_slack K (rfl : XItem.isSlack
      (XItem.eqn (ι := ι) (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')) = true)]
  rfl

end KeptBlock

variable [DecidableEq (Sigma α)]

theorem parLevel?_cons_none {it : XItem S α ι} (h : XItem.par it = none) (Γ : XSystem S α ι)
    (p : Sigma α) : parLevel? (it :: Γ) p = parLevel? Γ p := by
  rw [parLevel?, h]

theorem parLevel?_cons_congr (it : XItem S α ι) {Γ Δ : XSystem S α ι} {p : Sigma α}
    (h : parLevel? Γ p = parLevel? Δ p) : parLevel? (it :: Γ) p = parLevel? (it :: Δ) p := by
  rw [parLevel?, parLevel?, h]

theorem dedLevel?_cons_none {it : XItem S α ι} (hp : XItem.par it = none)
    (hd : XItem.dedVar it = none) (Γ : XSystem S α ι) (p : Sigma α) :
    dedLevel? (it :: Γ) p = dedLevel? Γ p := by
  rw [dedLevel?, hd, hp]
  simp

theorem dedLevel?_cons_congr (it : XItem S α ι) {Γ Δ : XSystem S α ι} {p : Sigma α}
    (h : dedLevel? Γ p = dedLevel? Δ p) : dedLevel? (it :: Γ) p = dedLevel? (it :: Δ) p := by
  rw [dedLevel?, dedLevel?, h]

/-- **Removing items that declare no parameter leaves the parameter levels alone.** -/
theorem parLevel?_filter (f : XItem S α ι → Bool) :
    ∀ (Γ : XSystem S α ι), (∀ it ∈ Γ, f it = false → XItem.par it = none) →
      ∀ p : Sigma α, parLevel? (Γ.filter f) p = parLevel? Γ p := by
  intro Γ
  induction Γ with
  | nil => intro _ p; rfl
  | cons it rest ih =>
    intro hf p
    have hrest : ∀ jt ∈ rest, f jt = false → XItem.par jt = none :=
      fun jt hjt => hf jt (List.mem_cons_of_mem it hjt)
    rw [List.filter_cons]
    by_cases hit : f it = true
    · simp only [hit]
      exact parLevel?_cons_congr it (ih hrest p)
    · simp only [hit]
      rw [parLevel?_cons_none (hf it (List.mem_cons_self ..) (by simpa using hit))]
      exact ih hrest p

/-- **And the arities too**, a normality condition introducing no variable either. -/
theorem dedLevel?_filter (f : XItem S α ι → Bool) :
    ∀ (Γ : XSystem S α ι),
      (∀ it ∈ Γ, f it = false → XItem.par it = none ∧ XItem.dedVar it = none) →
      ∀ p : Sigma α, dedLevel? (Γ.filter f) p = dedLevel? Γ p := by
  intro Γ
  induction Γ with
  | nil => intro _ p; rfl
  | cons it rest ih =>
    intro hf p
    have hrest : ∀ jt ∈ rest, f jt = false →
        XItem.par jt = none ∧ XItem.dedVar jt = none :=
      fun jt hjt => hf jt (List.mem_cons_of_mem it hjt)
    rw [List.filter_cons]
    by_cases hit : f it = true
    · simp only [hit]
      exact dedLevel?_cons_congr it (ih hrest p)
    · obtain ⟨hpar, hded⟩ := hf it (List.mem_cons_self ..) (by simpa using hit)
      simp only [hit]
      rw [dedLevel?_cons_none hpar hded]
      exact ih hrest p

/-- **So a parameter's level is read off the system without those items.** -/
theorem parLevel_xDropSlack (Γ : XSystem S α ι) (p : Sigma α) :
    parLevel (xDropSlack Γ) p = parLevel Γ p := by
  rw [parLevel, parLevel, xDropSlack,
    parLevel?_filter _ Γ (fun it _ h => by cases it <;> simp_all [XItem.isSlack, XItem.par])]

/-- **And so is an arity.** -/
theorem dedLevel_xDropSlack (Γ : XSystem S α ι) (p : Sigma α) :
    dedLevel (xDropSlack Γ) p = dedLevel Γ p := by
  rw [dedLevel, dedLevel, xDropSlack,
    dedLevel?_filter _ Γ
      (fun it _ h => by cases it <;> simp_all [XItem.isSlack, XItem.par, XItem.dedVar])]

end Drop

/-! ## What a renaming does to the readings `prop:syst_equiv_sub` compares -/

section Readings

variable [DecidableEq (Sigma α)]

/-- **The variables of a renamed value are the renamed variables.** -/
theorem Val.vars_ren (ρ : Ren S α) {τ : S.Srt} (t : Val S α ι τ) :
    Val.vars (Val.isubst (diag ρ.toSubst) t)
      = (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) '' Val.vars t := by
  rw [Val.vars_isubst_diag]
  ext q
  simp only [imgVars, Set.mem_iUnion, Finset.mem_coe, exists_prop, Set.mem_image,
    Ren.toSubst, Term.varFinset_var, Finset.mem_singleton]
  exact ⟨fun ⟨p, hp, hq⟩ => ⟨p, hp, hq.symm⟩, fun ⟨p, hp, hq⟩ => ⟨p, hp, hq.symm⟩⟩

/-- **And the variables a renamed constraint covers are the renamed ones.** -/
theorem XItem.covered_ren (ρ : Ren S α) (it : XItem S α ι) :
    XItem.covered (XItem.ren ρ it)
      = (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) '' XItem.covered it := by
  cases it with
  | ded X t => exact Val.vars_ren ρ t
  | _ => simp [XItem.ren, XItem.covered]

end Readings

section ReadingsNoDec

/-- **A constraint asks for a variable exactly when its renaming does.** The forward direction is
free; the converse is where injectivity enters, a renamed value being a variable only if the value
was one and the several components agreeing only because `ρ` does not conflate. -/
theorem XItem.varRhs_ren {ρ : Ren S α} (hρ : ρ.Injective) (it : XItem S α ι) :
    XItem.VarRhs (XItem.ren ρ it) ↔ XItem.VarRhs it := by
  cases it with
  | @ded τ X t =>
    constructor
    · rintro ⟨x, hx⟩
      -- every component of `t` is a variable, and they all go to `x`
      have hcomp : ∀ i : ι, ∃ y : α τ, t i = Term.var y ∧ ρ τ y = x := by
        intro i
        have h := congrFun hx i
        rw [Val.isubst] at h
        cases hti : t i with
        | var y =>
          refine ⟨y, rfl, ?_⟩
          rw [hti] at h
          simpa [diag] using h
        | app f hf ts =>
          rw [hti, Term.subst_app] at h
          exact absurd h (by simp)
      by_cases hne : Nonempty ι
      · obtain ⟨i₀⟩ := hne
        obtain ⟨y₀, hy₀, hρy₀⟩ := hcomp i₀
        refine ⟨y₀, funext fun i => ?_⟩
        obtain ⟨y, hy, hρy⟩ := hcomp i
        rw [hy, hρ τ y y₀ (by rw [hρy, hρy₀])]
      · exact ⟨x, funext fun i => absurd ⟨i⟩ hne⟩
    · rintro ⟨x, rfl⟩
      exact ⟨ρ τ x, by funext i; rw [Val.isubst]; rfl⟩
  | _ => exact ⟨fun _ => trivial, fun _ => trivial⟩

/-- **And an equality constraint stays one.** -/
@[simp] theorem XItem.isEq_ren (ρ : Ren S α) (it : XItem S α ι) :
    XItem.IsEq (XItem.ren ρ it) ↔ XItem.IsEq it := by
  cases it <;> exact Iff.rfl

end ReadingsNoDec

/-! ## The recipes a renaming carries -/

section Pars

/-- **Every reading a system offers through an `Option`-valued field renames with it**, as soon as
the field does. `xPars`, `xDed` and `xSolved` are all of this shape, and so are the readings each
of the ten rules looks at — which is why (6), the per-rule replay, is a layer of lemmas like this
one and then ten mechanical arguments. -/
theorem image_of_mem_map_ren (ρ : Ren S α) (f : XItem S α ι → Option (Sigma α))
    (hf : ∀ it : XItem S α ι,
      f (XItem.ren ρ it) = (f it).map fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α))
    (Γ : XSystem S α ι) :
    {q : Sigma α | some q ∈ (xRen ρ Γ).map f}
      = (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) '' {q | some q ∈ Γ.map f} := by
  ext q
  constructor
  · intro hq
    obtain ⟨it, hit, hval⟩ := List.mem_map.mp hq
    obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
    rw [hf] at hval
    cases hp : f jt with
    | none =>
      rw [hp] at hval
      exact absurd hval (by simp)
    | some p =>
      rw [hp] at hval
      simp only [Option.map_some, Option.some.injEq] at hval
      exact ⟨p, List.mem_map.mpr ⟨jt, hjt, hp⟩, hval⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨jt, hjt, hval⟩ := List.mem_map.mp hp
    refine List.mem_map.mpr ⟨XItem.ren ρ jt, List.mem_map_of_mem hjt, ?_⟩
    rw [hf, hval]
    rfl

/-- **The parameters of a renamed system are the renamed parameters.** -/
theorem xPars_xRen (ρ : Ren S α) (Γ : XSystem S α ι) :
    xPars (xRen ρ Γ) = (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) '' xPars Γ :=
  image_of_mem_map_ren ρ XItem.par (XItem.par_ren ρ) Γ

/-- **And so are the variables its constraints introduce.** -/
theorem xDed_xRen (ρ : Ren S α) (Γ : XSystem S α ι) :
    xDed (xRen ρ Γ) = (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) '' xDed Γ :=
  image_of_mem_map_ren ρ XItem.dedVar (XItem.dedVar_ren ρ) Γ

/-- **And so does every reading given as a union over the items.** -/
theorem biUnion_of_ren (ρ : Ren S α) (f : XItem S α ι → Set (Sigma α))
    (hf : ∀ it : XItem S α ι,
      f (XItem.ren ρ it) = (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) '' f it)
    (Γ : XSystem S α ι) :
    (⋃ it ∈ xRen ρ Γ, f it)
      = (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) '' ⋃ it ∈ Γ, f it := by
  rw [Set.image_iUnion₂]
  ext q
  simp only [xRen, Set.mem_iUnion, List.mem_map, exists_prop]
  constructor
  · rintro ⟨it, ⟨jt, hjt, rfl⟩, hq⟩
    exact ⟨jt, hjt, by rwa [hf] at hq⟩
  · rintro ⟨jt, hjt, hq⟩
    exact ⟨XItem.ren ρ jt, ⟨jt, hjt, rfl⟩, by rwa [hf]⟩

/-- **The variable a renamed item binds is the renamed variable.** -/
@[simp] theorem XItem.bound_ren (ρ : Ren S α) (it : XItem S α ι) :
    XItem.bound (XItem.ren ρ it)
      = (XItem.bound it).map fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α) := by
  cases it <;> rfl

/-- **And the one it records as resolved.** -/
@[simp] theorem XItem.solvedVar_ren (ρ : Ren S α) (it : XItem S α ι) :
    XItem.solvedVar (XItem.ren ρ it)
      = (XItem.solvedVar it).map fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α) := by
  cases it <;> rfl

theorem xSolved_xRen (ρ : Ren S α) (Γ : XSystem S α ι) :
    xSolved (xRen ρ Γ) = (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) '' xSolved Γ :=
  image_of_mem_map_ren ρ XItem.solvedVar (XItem.solvedVar_ren ρ) Γ

/-- **And the variables it introduces** — where the equations' binders need the list to rename
with them, which `XItem.ren` does. -/
theorem XItem.intro_ren (ρ : Ren S α) (it : XItem S α ι) :
    XItem.intro (XItem.ren ρ it)
      = (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) '' XItem.intro it := by
  cases it <;> ext q <;>
    simp [XItem.ren, XItem.intro, XItem.bound, Set.mem_image, eq_comm]

theorem xIntro_xRen (ρ : Ren S α) (Γ : XSystem S α ι) :
    xIntro (xRen ρ Γ) = (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) '' xIntro Γ :=
  biUnion_of_ren ρ XItem.intro (XItem.intro_ren ρ) Γ

/-- **And a variable the system does not introduce has a renaming the renamed one does not.** -/
theorem not_mem_xIntro_ren (hinv : RenInv ρ σ) {Γ : XSystem S α ι} {p : Sigma α}
    (hp : p ∉ xIntro Γ) : (⟨p.1, ρ p.1 p.2⟩ : Sigma α) ∉ xIntro (xRen ρ Γ) := by
  rw [xIntro_xRen]
  rintro ⟨q, hq, hqe⟩
  obtain rfl : q = p := Ren.sigma_injective hinv.injective hqe
  exact hp hq

/-- **And one it has not resolved.** -/
theorem not_mem_xSolved_ren (hinv : RenInv ρ σ) {Γ : XSystem S α ι} {p : Sigma α}
    (hp : p ∉ xSolved Γ) : (⟨p.1, ρ p.1 p.2⟩ : Sigma α) ∉ xSolved (xRen ρ Γ) := by
  rw [xSolved_xRen]
  rintro ⟨q, hq, hqe⟩
  obtain rfl : q = p := Ren.sigma_injective hinv.injective hqe
  exact hp hq

end Pars

section Vars

variable [DecidableEq (Sigma α)]

/-- **The variables of a renamed term are the renamed variables.** -/
theorem Term.varFinset_ren (ρ : Ren S α) {τ : S.Srt} (M : Term S α τ) :
    (↑(M.subst ρ.toSubst).varFinset : Set (Sigma α))
      = (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) '' ↑M.varFinset := by
  ext q
  simp only [Term.varFinset_subst, Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion,
    Ren.toSubst_apply, Term.varFinset_var, Finset.coe_singleton, Set.mem_singleton_iff,
    Set.mem_image, exists_prop]
  exact ⟨fun ⟨p, hp, hq⟩ => ⟨p, hp, hq.symm⟩, fun ⟨p, hp, hq⟩ => ⟨p, hp, hq.symm⟩⟩

/-- **The variables of a renamed item's values are the renamed variables.** -/
theorem XItem.valVars_ren (ρ : Ren S α) (it : XItem S α ι) :
    XItem.valVars (XItem.ren ρ it)
      = (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) '' XItem.valVars it := by
  cases it <;>
    simp [XItem.ren, XItem.valVars, Val.vars_ren, Set.image_union]

theorem xValVars_xRen (ρ : Ren S α) (Γ : XSystem S α ι) :
    xValVars (xRen ρ Γ) = (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) '' xValVars Γ :=
  biUnion_of_ren ρ XItem.valVars (XItem.valVars_ren ρ) Γ

/-- **And of the values of `Φ` and `𝒞`**, which is what `Narrowing`'s redex premise reads. -/
theorem XItem.phiVars_ren (ρ : Ren S α) (it : XItem S α ι) :
    XItem.phiVars (XItem.ren ρ it)
      = (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) '' XItem.phiVars it := by
  cases it <;>
    simp [XItem.ren, XItem.phiVars, Val.vars_ren, Set.image_union]

theorem xPhiVars_xRen (ρ : Ren S α) (Γ : XSystem S α ι) :
    xPhiVars (xRen ρ Γ) = (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) '' xPhiVars Γ :=
  biUnion_of_ren ρ XItem.phiVars (XItem.phiVars_ren ρ) Γ

theorem xCovered_xRen (ρ : Ren S α) (Γ : XSystem S α ι) :
    xCovered (xRen ρ Γ) = (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) '' xCovered Γ :=
  biUnion_of_ren ρ XItem.covered (XItem.covered_ren ρ) Γ

/-- **And of its recipes.** -/
theorem XItem.recipeVars_ren (ρ : Ren S α) (it : XItem S α ι) :
    XItem.recipeVars (XItem.ren ρ it)
      = (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) '' XItem.recipeVars it := by
  cases it <;>
    simp [XItem.ren, XItem.recipeVars, Term.varFinset_ren, Set.image_union]

/-- **So `var(Σ)` renames**, which is what every freshness side condition of the ten rules reads
(`procedure.tex`'s "une variable n'apparaissant pas dans `var(Σ)`"). -/
theorem xVars_xRen (ρ : Ren S α) (Γ : XSystem S α ι) :
    xVars (xRen ρ Γ) = (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) '' xVars Γ := by
  rw [xVars, xVars, xValVars_xRen, biUnion_of_ren ρ XItem.recipeVars (XItem.recipeVars_ren ρ),
    xIntro_xRen, Set.image_union, Set.image_union]

/-- **A variable fresh for a system has a renaming fresh for the renamed one** — which is what
every rule that invents a variable needs of its freshness premise. -/
theorem not_mem_xVars_ren (hinv : RenInv ρ σ) {Γ : XSystem S α ι} {p : Sigma α}
    (hp : p ∉ xVars Γ) : (⟨p.1, ρ p.1 p.2⟩ : Sigma α) ∉ xVars (xRen ρ Γ) := by
  rw [xVars_xRen]
  rintro ⟨q, hq, hqe⟩
  obtain rfl : q = p := Ren.sigma_injective hinv.injective hqe
  exact hp hq

/-- **The variables of a renamed term, as a `Finset`** — the form the arity readings take their
supremum over. -/
theorem Term.varFinset_ren' (ρ : Ren S α) {τ : S.Srt} (M : Term S α τ) :
    (M.subst ρ.toSubst).varFinset
      = M.varFinset.image fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α) := by
  rw [Term.varFinset_subst]
  refine Finset.ext fun q => ?_
  simp only [Finset.mem_biUnion, Ren.toSubst_apply, Term.varFinset_var, Finset.mem_singleton,
    Finset.mem_image]
  exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩⟩

/-- **So `maxpar` is unchanged by a renaming.** -/
theorem maxpar_ren {ρ : Ren S α} (hρ : Ren.Injective ρ) (Γ : XSystem S α ι) {τ : S.Srt}
    (M : Term S α τ) : maxpar (xRen ρ Γ) (M.subst ρ.toSubst) = maxpar Γ M := by
  rw [maxpar, maxpar, Term.varFinset_ren', Finset.sup_image]
  exact Finset.sup_congr rfl fun p _ => parLevel_xRen hρ Γ p

/-- **And so is `maxar`**, for the same reason: it is a sup of `dedLevel` over the same variables,
and the renaming moves neither. -/
theorem maxar_ren {ρ : Ren S α} (hρ : Ren.Injective ρ) (Γ : XSystem S α ι) {τ : S.Srt}
    (M : Term S α τ) : maxar (xRen ρ Γ) (M.subst ρ.toSubst) = maxar Γ M := by
  rw [maxar, maxar, Term.varFinset_ren', Finset.sup_image]
  exact Finset.sup_congr rfl fun p _ => dedLevel_xRen hρ Γ p

/-- **And `def:ordering`'s order survives it**, which is the thesis' `N ⪯ M` on both sides of a
renaming — the premise `Discard` carries for `prop:total_strat_equations`. -/
theorem xPrec_ren {ρ : Ren S α} (hρ : Ren.Injective ρ) {Γ : XSystem S α ι} {τ τ' : S.Srt}
    {M : Term S α τ} {N : Term S α τ'} (h : XPrec Γ M N) :
    XPrec (xRen ρ Γ) (M.subst ρ.toSubst) (N.subst ρ.toSubst) := by
  refine ⟨by rw [maxpar_ren hρ, maxpar_ren hρ]; exact h.1, fun p hp => ?_⟩
  rw [Term.varFinset_ren'] at hp
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  rcases h.2 q hq with hc | hc
  · exact Or.inl (by rw [Term.varFinset_ren']; exact Finset.mem_image_of_mem _ hc)
  · refine Or.inr ?_
    rw [dedLevel_xRen hρ, maxpar_ren hρ]
    exact hc

/-- **And both ways**, which is what reading a *reverse* clause under the renaming needs: undo it
by `ρ⁻¹`. -/
theorem xPrec_ren_iff {ρ σ : Ren S α} (hinv : RenInv ρ σ) {Γ : XSystem S α ι} {τ τ' : S.Srt}
    {M : Term S α τ} {N : Term S α τ'} :
    XPrec (xRen ρ Γ) (M.subst ρ.toSubst) (N.subst ρ.toSubst) ↔ XPrec Γ M N := by
  refine ⟨fun h => ?_, xPrec_ren hinv.injective⟩
  have h' := xPrec_ren hinv.symm.injective h
  rwa [xRen_xRen hinv.left, Term.subst_ren_ren hinv.left, Term.subst_ren_ren hinv.left] at h'

end Vars

section Pub

variable [Kinds S]

/-- **A renamed term is public if the term was**, a renaming introducing no symbol. -/
theorem pubTerm_ren (ρ : Ren S α) {τ : S.Srt} {M : Term S α τ} (h : PubTerm M) :
    PubTerm (M.subst ρ.toSubst) :=
  h.subst fun υ w f hf => by rw [Ren.toSubst_apply] at hf; cases hf

end Pub

section Recipes

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **So a recipe stays a recipe** at the renamed system — the clause `XItemOk` reads of a
constraint before it reads the derivation. -/
theorem xRecipe_ren {ρ : Ren S α} {Γ : XSystem S α ι} {τ : S.Srt} {M : Term S α τ}
    (h : XRecipe Γ M) : XRecipe (xRen ρ Γ) (M.subst ρ.toSubst) := by
  refine ⟨pubTerm_ren ρ h.1, ?_⟩
  rw [Term.varFinset_ren, xPars_xRen]
  exact Set.image_mono h.2

/-- **And an open recipe stays one**, over the renamed parameters and constraint variables. -/
theorem xRecipeOpen_ren {ρ : Ren S α} {Γ : XSystem S α ι} {τ : S.Srt} {M : Term S α τ}
    (h : XRecipeOpen Γ M) : XRecipeOpen (xRen ρ Γ) (M.subst ρ.toSubst) := by
  refine ⟨pubTerm_ren ρ h.1, ?_⟩
  rw [Term.varFinset_ren, xPars_xRen, xDed_xRen, ← Set.image_union]
  exact Set.image_mono h.2

end Recipes

/-! ## The assignments, re-indexed through the renaming -/

section Assign

/-- **The recipe assignment of the renamed system**: at a renamed variable it gives the renamed
recipe. Defining it needs the *inverse* `σ`, which is why §4.1.3 asks the renaming to be
invertible: the assignment is read at an item's **binder**, so saying what it does at `ρ X` means
recovering `X`. -/
def rcRen (ρ σ : Ren S α) (rc : Subst S α α) : Subst S α α :=
  fun τ y => (rc τ (σ τ y)).subst ρ.toSubst

/-- **And the assignment of values.** -/
def lvRen (ρ σ : Ren S α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    ∀ τ : S.Srt, α τ → Val S α ι τ :=
  fun τ y => Val.isubst (diag ρ.toSubst) (lv τ (σ τ y))

variable {ρ σ : Ren S α}

@[simp] theorem rcRen_ren (h : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x)
    (rc : Subst S α α) (τ : S.Srt) (x : α τ) :
    rcRen ρ σ rc τ (ρ τ x) = (rc τ x).subst ρ.toSubst := by rw [rcRen, h]

@[simp] theorem lvRen_ren (h : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x)
    (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (τ : S.Srt) (x : α τ) :
    lvRen (ι := ι) ρ σ lv τ (ρ τ x) = Val.isubst (diag ρ.toSubst) (lv τ x) := by rw [lvRen, h]

/-- **Reading an assignment of the renamed system back at the system**: an assignment `θ` applied
after the renaming is the assignment `y ↦ (θ (ρ y))σ` applied before it. This is what inverts the
clauses of `Context-1` that quantify over *all* substitutions — the premise about the rule the step
adds, read at the phase's end. -/
theorem subst_comp_ren_inv (θ : Subst S α α) {τ : S.Srt} (t : Term S α τ) :
    t.subst (fun υ y => (θ υ (ρ υ y)).subst σ.toSubst)
      = ((t.subst ρ.toSubst).subst θ).subst σ.toSubst := by
  rw [Term.subst_subst, Term.subst_subst]
  rfl

/-- **And at a value.** -/
theorem isubst_comp_ren_inv (θ : Subst S α α) {τ : S.Srt} (v : Val S α ι τ) :
    Val.isubst (diag fun υ y => (θ υ (ρ υ y)).subst σ.toSubst) v
      = Val.isubst (diag σ.toSubst) (Val.isubst (diag θ) (Val.isubst (diag ρ.toSubst) v)) := by
  funext j
  rw [isubst_diag_apply, isubst_diag_apply, isubst_diag_apply, isubst_diag_apply]
  exact subst_comp_ren_inv θ (v j)

/-- **Where the conjugated assignment moves, the assignment moves** — the inversion every clause
about a unifier's support has to make, the renamed step's assignment being read at `ρ x` and the
old one at `x`. -/
theorem rcRen_ne_var (hinv : RenInv ρ σ) {rc : Subst S α α} {p : Sigma α}
    (hne : rcRen ρ σ rc p.1 p.2 ≠ Term.var p.2) :
    rc p.1 (σ p.1 p.2) ≠ Term.var (σ p.1 p.2) := by
  intro hc
  rw [rcRen, hc, Term.subst_var, Ren.toSubst_apply, hinv.right] at hne
  exact hne rfl

/-- **The renaming commutes with the recipe assignment**: reading a renamed recipe under the
renamed assignment is reading the recipe and then renaming. -/
theorem subst_rcRen (h : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x) (rc : Subst S α α)
    {τ : S.Srt} (M : Term S α τ) :
    (M.subst ρ.toSubst).subst (rcRen ρ σ rc) = (M.subst rc).subst ρ.toSubst := by
  rw [Term.subst_subst, Term.subst_subst]
  refine congrArg (fun θ : Subst S α α => M.subst θ) ?_
  funext υ x
  rw [Ren.toSubst_apply, Term.subst_var, rcRen_ren h]

/-- **Most-generality survives a renaming** — what the invariant replay of a renamed step reads: the
conjugate `rcRen ρ σ μ` of a most general unifier is one of the renamed problem. The factorisation
goes through `ρ`: a unifier of the renamed problem, read along `ρ`, is a unifier of the original,
and the inverse `σ` is what identifies the variable the conclusion is read at. -/
theorem Mgu.ren (hinv : RenInv ρ σ) {μ : Subst S α α}
    {eqs : List (Rule S α)} (h : Mgu μ eqs) :
    Mgu (rcRen ρ σ μ) (eqs.map (substEqn ρ.toSubst)) := by
  have hcomp : ∀ θ : Subst S α α, ∀ {υ : S.Srt} (t : Term S α υ),
      (t.subst ρ.toSubst).subst θ = t.subst fun ν x => θ ν (ρ ν x) := by
    intro θ υ t
    rw [Term.subst_subst]
    refine congrArg (fun θ' : Subst S α α => t.subst θ') ?_
    funext ν x
    rw [Ren.toSubst_apply, Term.subst_var]
  constructor
  · intro e he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    have h1 := subst_rcRen (ρ := ρ) (σ := σ) hinv.left μ e₀.lhs
    have h2 := subst_rcRen (ρ := ρ) (σ := σ) hinv.left μ e₀.rhs
    change (e₀.lhs.subst ρ.toSubst).subst (rcRen ρ σ μ)
      = (e₀.rhs.subst ρ.toSubst).subst (rcRen ρ σ μ)
    rw [h1, h2]
    exact congrArg (fun t => t.subst ρ.toSubst) (h.unifies e₀ he₀)
  · intro θ hθ τ y
    have hθ' : UnifiesAll (fun ν x => θ ν (ρ ν x)) eqs := by
      intro e he
      have h1 := hθ (substEqn ρ.toSubst e) (List.mem_map.mpr ⟨e, he, rfl⟩)
      change e.lhs.subst (fun ν x => θ ν (ρ ν x)) = e.rhs.subst (fun ν x => θ ν (ρ ν x))
      rw [← hcomp θ e.lhs, ← hcomp θ e.rhs]
      exact h1
    have h2 := h.general (fun ν x => θ ν (ρ ν x)) hθ' τ (σ τ y)
    rw [hinv.right] at h2
    change θ τ y = ((μ τ (σ τ y)).subst ρ.toSubst).subst θ
    rw [hcomp θ (μ τ (σ τ y))]
    exact h2

/-- **The renaming commutes with substituting the values** by a plain substitution, which is the
`diag` form the rules use. -/
theorem isubst_lvRen_fo (h : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x) (μ : Subst S α α)
    {τ : S.Srt} (t : Val S α ι τ) :
    Val.isubst (diag (rcRen ρ σ μ)) (Val.isubst (diag ρ.toSubst) t)
      = Val.isubst (diag ρ.toSubst) (Val.isubst (diag μ) t) := by
  funext i
  have h₁ : Val.isubst (diag (rcRen ρ σ μ)) (Val.isubst (diag ρ.toSubst) t) i
      = ((t i).subst ρ.toSubst).subst (rcRen ρ σ μ) := rfl
  have h₂ : Val.isubst (diag ρ.toSubst) (Val.isubst (diag μ) t) i
      = ((t i).subst μ).subst ρ.toSubst := rfl
  rw [h₁, h₂, subst_rcRen h]

/-- **And with the assignment of values.** -/
theorem isubst_lvRen (h : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x)
    (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) {τ : S.Srt} (t : Val S α ι τ) :
    Val.isubst (lvRen ρ σ lv) (Val.isubst (diag ρ.toSubst) t)
      = Val.isubst (diag ρ.toSubst) (Val.isubst lv t) := by
  funext i
  simp only [Val.isubst, Term.subst_subst]
  refine congrArg (fun θ : Subst S α α => (t i).subst θ) ?_
  funext υ x
  simp only [diag, Ren.toSubst_apply, Term.subst_var, lvRen_ren h, Val.isubst]

/-- **And a first-order substitution well formed for a system stays well formed** for the renamed
one, read through the renaming — which is the condition every rule that records a unifier carries
(`FoOk`). -/
theorem foOk_ren {ρ σ : Ren S α} (h : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x)
    {μ : Subst S α α} {Γ : XSystem S α ι} (hμ : FoOk μ Γ) :
    FoOk (rcRen ρ σ μ) (xRen ρ Γ) := by
  intro p hp
  rw [xSolved_xRen] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  rw [rcRen_ren h, hμ q hq, Term.subst_var, Ren.toSubst_apply]

/-- **A renaming commutes with substituting the values**, which is how the rules that record a
unifier build their output. -/
theorem XItem.substFo_ren (h : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x) (μ : Subst S α α)
    (it : XItem S α ι) :
    XItem.substFo (rcRen ρ σ μ) (XItem.ren ρ it) = XItem.ren ρ (XItem.substFo μ it) := by
  cases it <;>
    simp [XItem.substFo, XItem.ren, isubst_lvRen_fo h]

/-- **And with substituting the recipes.** -/
theorem XItem.substSo_ren (h : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x) (μ : Subst S α α)
    (it : XItem S α ι) :
    XItem.substSo (rcRen ρ σ μ) (XItem.ren ρ it) = XItem.ren ρ (XItem.substSo μ it) := by
  cases it <;>
    simp [XItem.substSo, XItem.ren, subst_rcRen h]

theorem xSubstFo_ren (h : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x) (μ : Subst S α α)
    (Γ : XSystem S α ι) :
    xSubstFo (rcRen ρ σ μ) (xRen ρ Γ) = xRen ρ (xSubstFo μ Γ) := by
  rw [xSubstFo, xRen, xRen, xSubstFo, List.map_map, List.map_map]
  exact List.map_congr_left fun it _ => XItem.substFo_ren h μ it

theorem xSubstSo_ren (h : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x) (μ : Subst S α α)
    (Γ : XSystem S α ι) :
    xSubstSo (rcRen ρ σ μ) (xRen ρ Γ) = xRen ρ (xSubstSo μ Γ) := by
  rw [xSubstSo, xRen, xRen, xSubstSo, List.map_map, List.map_map]
  exact List.map_congr_left fun it _ => XItem.substSo_ren h μ it

/-- **A renaming that fixes everything a substitution touches leaves the substitution alone.** This
is what the branching clause needs of the renaming it builds to absorb a rule's invented names: the
unifier the step applies is read over the system's own variables and the rewrite rule's, and the
renaming moves neither, so the conjugate is the unifier itself. -/
theorem rcRen_eq_self_of_fix [DecidableEq (Sigma α)] (hinv : RenInv ρ σ) {μ : Subst S α α}
    {V : Set (Sigma α)} (hsupp : ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → p ∈ V)
    (hclosed : ∀ p ∈ V, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ V)
    (hfix : ∀ p ∈ V, ρ p.1 p.2 = p.2) : rcRen ρ σ μ = μ := by
  -- the inverse fixes `V` too, and so carries its complement into itself
  have hfixσ : ∀ p ∈ V, σ p.1 p.2 = p.2 := by
    intro p hp
    have h := hinv.left p.1 p.2
    rw [hfix p hp] at h
    exact h
  have hout : ∀ p : Sigma α, p ∉ V → (⟨p.1, σ p.1 p.2⟩ : Sigma α) ∉ V := by
    intro p hp hc
    have heq : σ p.1 p.2 = p.2 :=
      (hfix ⟨p.1, σ p.1 p.2⟩ hc).symm.trans (hinv.right p.1 p.2)
    rw [heq] at hc
    exact hp hc
  funext τ x
  by_cases hx : (⟨τ, x⟩ : Sigma α) ∈ V
  · rw [rcRen, hfixσ ⟨τ, x⟩ hx]
    refine Term.subst_eq_self_of_eq_var fun q hq => ?_
    rw [Ren.toSubst_apply, hfix q (hclosed ⟨τ, x⟩ hx q hq)]
  · have h1 : μ τ (σ τ x) = Term.var (σ τ x) := by
      by_contra hc
      exact hout ⟨τ, x⟩ hx (hsupp ⟨τ, σ τ x⟩ hc)
    have h2 : μ τ x = Term.var x := by
      by_contra hc
      exact hx (hsupp ⟨τ, x⟩ hc)
    rw [rcRen, h1, h2, Term.subst_var, Ren.toSubst_apply, hinv.right]

/-- **A renaming carries the one-point substitution to the one-point substitution** at the renamed
variable and the renamed term, which is how `Coalesce`, `Imitate` and `Project` record what they
resolve. -/
theorem rcRen_oneSubst [DecidableEq (Sigma α)] (hinv : RenInv ρ σ) {τ₀ : S.Srt} (x : α τ₀)
    (M : Term S α τ₀) :
    rcRen ρ σ (oneSubst x M) = oneSubst (ρ τ₀ x) (M.subst ρ.toSubst) := by
  funext τ y
  have hiff : ((⟨τ, σ τ y⟩ : Sigma α) = ⟨τ₀, x⟩) ↔ ((⟨τ, y⟩ : Sigma α) = ⟨τ₀, ρ τ₀ x⟩) := by
    constructor
    · rintro hc
      simp only [Sigma.mk.injEq] at hc ⊢
      obtain ⟨rfl, hh⟩ := hc
      exact ⟨rfl, heq_of_eq (by rw [← eq_of_heq hh, hinv.right])⟩
    · rintro hc
      simp only [Sigma.mk.injEq] at hc ⊢
      obtain ⟨rfl, hh⟩ := hc
      exact ⟨rfl, heq_of_eq (by rw [eq_of_heq hh, hinv.left])⟩
  rw [rcRen, oneSubst, oneSubst]
  by_cases hc : (⟨τ, y⟩ : Sigma α) = ⟨τ₀, ρ τ₀ x⟩
  · rw [dite_eq_left_of_eq_true (eq_true (hiff.mpr hc)),
      dite_eq_left_of_eq_true (eq_true hc)]
    obtain rfl : τ = τ₀ := congrArg Sigma.fst hc
    rfl
  · rw [dite_eq_right_of_eq_false (eq_false fun h => hc (hiff.mp h)),
      dite_eq_right_of_eq_false (eq_false hc), Term.subst_var, Ren.toSubst_apply, hinv.right]

/-- **The records a unifier leaves rename with it.** -/
theorem xRecordsFo_ren (hinv : RenInv ρ σ) (xs : List (Sigma α)) (μ : Subst S α α) :
    xRen ρ (xRecordsFo (ι := ι) xs μ)
      = xRecordsFo (xs.map fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) (rcRen ρ σ μ) := by
  rw [xRecordsFo, xRecordsFo, xRen, List.map_map, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  rw [Function.comp_apply, Function.comp_apply, XItem.ren, rcRen_ren hinv.left]
  rfl

/-- **The identity assignments are their own renamings**, which is what lets the *syntactic*
facts `▷_{Φ,𝒞}` rename: they are read at `idSubst` and `dsubstVars`. -/
theorem rcRen_idSubst (hinv : RenInv ρ σ) :
    rcRen ρ σ (Term.idSubst : Subst S α α) = Term.idSubst := by
  funext τ y
  change Term.subst ρ.toSubst (Term.var (σ τ y)) = Term.var y
  rw [Term.subst_var, Ren.toSubst_apply, hinv.right]

theorem lvRen_dsubstVars (hinv : RenInv ρ σ) :
    lvRen ρ σ (dsubstVars S α ι) = dsubstVars S α ι := by
  funext τ y i
  change Term.subst (fun ν z => diag ρ.toSubst ν z i) (Term.var (σ τ y)) = Term.var y
  rw [Term.subst_var]
  change ρ.toSubst τ (σ τ y) = Term.var y
  rw [Ren.toSubst_apply, hinv.right]

/-- **The fact a renamed item offers as a constraint or a rule is the renamed fact**, which is
`XItem.fact_ren` with the constraints included — the reading `▷_{Φ,𝒞}` uses. -/
theorem XItem.factC_ren (h : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x) (rc : Subst S α α)
    (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (it : XItem S α ι) {F : XFact S α ι}
    (hf : XItem.factC rc lv it = some F) :
    XItem.factC (rcRen ρ σ rc) (lvRen ρ σ lv) (XItem.ren ρ it)
      = some ⟨F.1, F.2.1.subst ρ.toSubst, Val.isubst (diag ρ.toSubst) F.2.2⟩ := by
  cases it with
  | ded X t =>
    simp only [XItem.factC, Option.some.injEq] at hf
    subst hf
    simp [XItem.ren, XItem.factC, rcRen_ren h, isubst_lvRen h]
  | know M t =>
    simp only [XItem.factC, XItem.fact, Option.some.injEq] at hf
    subst hf
    simp [XItem.ren, XItem.factC, XItem.fact, subst_rcRen h rc M, isubst_lvRen h lv t]
  | _ => exact absurd hf (by simp [XItem.factC, XItem.fact])

theorem mem_xFactsC_ren (h : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x) {rc : Subst S α α}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ : XSystem S α ι} {F : XFact S α ι}
    (hmem : F ∈ xFactsC rc lv Γ) :
    (⟨F.1, F.2.1.subst ρ.toSubst, Val.isubst (diag ρ.toSubst) F.2.2⟩ : XFact S α ι)
      ∈ xFactsC (rcRen ρ σ rc) (lvRen ρ σ lv) (xRen ρ Γ) := by
  obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hmem
  exact List.mem_map.mpr ⟨XItem.ren ρ it, mem_xRen_of_mem hit,
    XItem.factC_ren h rc lv it hfact⟩

end Assign

section DedSyn

variable [Kinds S] {ρ σ : Ren S α}

/-- **A derivation renames**, recipe and value together. This is `XDed.substFo_of_facts` and
`XDed.substSo_of_facts` at once, which is what a renaming needs — both sides of a fact move. -/
theorem XDed.substBoth {F F' : Set (XFact S α ι)} {θ : Subst S α α}
    (hmap : ∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), (⟨τ, M, t⟩ : XFact S α ι) ∈ F →
      XDed F' (M.subst θ) (Val.isubst (diag θ) t)) :
    ∀ {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}, XDed F M t →
      XDed F' (M.subst θ) (Val.isubst (diag θ) t) := by
  intro τ M t h
  induction h with
  | fact hk => exact hmap _ _ _ hk
  | @app υ g hg hpub Ms ts _ ih =>
    have heq : Val.isubst (diag θ) (fun j => Term.app g hg fun i => ts i j)
        = fun j => Term.app g hg fun i => Val.isubst (diag θ) (ts i) j := by
      funext j
      rw [Val.isubst, Term.subst_app]
      rfl
    rw [heq, Term.subst_app]
    exact .app hg hpub _ _ ih

/-- **And a syntactic derivation renames**, which is the premise `Discard` reads. -/
theorem xDedSyn_ren (hinv : RenInv ρ σ) {Γ : XSystem S α ι} {τ : S.Srt}
    {M : Term S α τ} {t : Val S α ι τ} (hd : XDed (xFactsSyn Γ) M t) :
    XDed (xFactsSyn (xRen ρ Γ)) (M.subst ρ.toSubst) (Val.isubst (diag ρ.toSubst) t) := by
  refine XDed.substBoth (fun _ M₀ t₀ hm => .fact ?_) hd
  have hc := mem_xFactsC_ren hinv.left hm
  rwa [rcRen_idSubst hinv, lvRen_dsubstVars hinv] at hc

end DedSyn

/-! ## The semantics travels with the renaming -/

section Semantics

variable {ρ σ : Ren S α}

/-- **Normality travels forwards too**, which the inverse is what makes true: a step at the renamed
term is a step at the term, read back through `σ`. -/
theorem normal_ren (h : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x) {R : Rules S α} {τ : S.Srt}
    {t : Term S α τ} (hn : Normal R t) : Normal R (t.subst ρ.toSubst) := by
  intro u hu
  refine hn (u.subst σ.toSubst) ?_
  have hs := hu.subst σ.toSubst
  rwa [Term.subst_ren_ren h] at hs

/-- **And so does a disequality.** -/
theorem neqv_ren (h : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x) {E : Rules S α} {τ : S.Srt}
    {u v : Val S α ι τ} (hne : Val.Neqv E u v) :
    Val.Neqv E (Val.isubst (diag ρ.toSubst) u) (Val.isubst (diag ρ.toSubst) v) := by
  intro i hc
  refine hne i ?_
  have hu : Val.isubst (diag ρ.toSubst) u i = (u i).subst ρ.toSubst := rfl
  have hv : Val.isubst (diag ρ.toSubst) v i = (v i).subst ρ.toSubst := rfl
  rw [hu, hv] at hc
  have hs := conv_subst hc σ.toSubst
  rwa [Term.subst_ren_ren h, Term.subst_ren_ren h] at hs

/-- **And an equality**, `=ᴱ` being a congruence — this one needs no inverse. -/
theorem eqv_ren (ρ : Ren S α) {E : Rules S α} {τ : S.Srt} {u v : Val S α ι τ}
    (he : Val.Eqv E u v) :
    Val.Eqv E (Val.isubst (diag ρ.toSubst) u) (Val.isubst (diag ρ.toSubst) v) := by
  intro i
  have hu : Val.isubst (diag ρ.toSubst) u i = (u i).subst ρ.toSubst := rfl
  have hv : Val.isubst (diag ρ.toSubst) v i = (v i).subst ρ.toSubst := rfl
  rw [hu, hv]
  exact conv_subst (he i) _

/-- **The fact a renamed item offers is the renamed fact.** -/
theorem XItem.fact_ren (h : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x) (rc : Subst S α α)
    (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (it : XItem S α ι) {F : XFact S α ι}
    (hf : XItem.fact rc lv it = some F) :
    XItem.fact (rcRen ρ σ rc) (lvRen ρ σ lv) (XItem.ren ρ it)
      = some ⟨F.1, F.2.1.subst ρ.toSubst, Val.isubst (diag ρ.toSubst) F.2.2⟩ := by
  cases it with
  | know M₀ t₀ =>
    rw [XItem.fact, Option.some.injEq] at hf
    subst hf
    rw [XItem.ren, XItem.fact, subst_rcRen h rc M₀, isubst_lvRen h lv t₀]
  | _ => exact absurd hf (by simp [XItem.fact])

/-- **So the facts of the renamed system are the renamed facts.** -/
theorem mem_xFacts_ren (h : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x) {rc : Subst S α α}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ : XSystem S α ι} {F : XFact S α ι}
    (hmem : F ∈ xFacts rc lv Γ) :
    (⟨F.1, F.2.1.subst ρ.toSubst, Val.isubst (diag ρ.toSubst) F.2.2⟩ : XFact S α ι)
      ∈ xFacts (rcRen ρ σ rc) (lvRen ρ σ lv) (xRen ρ Γ) := by
  obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hmem
  exact List.mem_map.mpr ⟨XItem.ren ρ it, mem_xRen_of_mem hit,
    XItem.fact_ren h rc lv it hfact⟩

/-- **And a derivation over them renames.** -/
theorem xDed_ren [Kinds S] (h : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x) {rc : Subst S α α}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ : XSystem S α ι} {τ : S.Srt} {M : Term S α τ}
    {t : Val S α ι τ} (hd : XDed (xFacts rc lv Γ) M t) :
    XDed (xFacts (rcRen ρ σ rc) (lvRen ρ σ lv) (xRen ρ Γ)) (M.subst ρ.toSubst)
      (Val.isubst (diag ρ.toSubst) t) :=
  XDed.substBoth (fun _ _ _ hm => .fact (mem_xFacts_ren h hm)) hd

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {weak : Bool}

/-- **An item's condition travels with the renaming**, clause by clause: the recipe stays a recipe
(`xRecipe_ren`), the derivation renames (`xDed_ren`), the equalities and disequalities and the
normality conditions travel by the three semantic facts above, and the records travel by the two
commutations — the renamed assignment at a renamed binder being the renamed value. -/
theorem xItemOk_ren (h : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x) {rc : Subst S α α}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ pre : XSystem S α ι} {it : XItem S α ι}
    (hok : XItemOk E R weak rc lv Γ pre it) :
    XItemOk E R weak (rcRen ρ σ rc) (lvRen ρ σ lv) (xRen ρ Γ) (xRen ρ pre)
      (XItem.ren ρ it) := by
  cases it with
  | pub w => trivial
  | ded X t =>
    obtain ⟨hrec, hded⟩ := hok
    refine ⟨by rw [rcRen_ren h]; exact xRecipe_ren hrec, ?_⟩
    cases weak with
    | true =>
      obtain ⟨t', hd', heq'⟩ := hded
      exact ⟨Val.isubst (diag ρ.toSubst) t', by rw [rcRen_ren h]; exact xDed_ren h hd',
        by rw [isubst_lvRen h]; exact eqv_ren ρ heq'⟩
    | false =>
      rw [rcRen_ren h, isubst_lvRen h]
      exact xDed_ren h hded
  | eq u v =>
    change Val.Eqv E (Val.isubst (lvRen ρ σ lv) (Val.isubst (diag ρ.toSubst) u))
      (Val.isubst (lvRen ρ σ lv) (Val.isubst (diag ρ.toSubst) v))
    rw [isubst_lvRen h, isubst_lvRen h]
    exact eqv_ren ρ hok
  | neq u v =>
    change Val.Neqv E (Val.isubst (lvRen ρ σ lv) (Val.isubst (diag ρ.toSubst) u))
      (Val.isubst (lvRen ρ σ lv) (Val.isubst (diag ρ.toSubst) v))
    rw [isubst_lvRen h, isubst_lvRen h]
    exact neqv_ren h hok
  | know M t => trivial
  | eqn Zs M N => trivial
  | norm t =>
    cases weak with
    | true => trivial
    | false =>
      change ∀ i, Normal R (Val.isubst (lvRen ρ σ lv) (Val.isubst (diag ρ.toSubst) t) i)
      rw [isubst_lvRen h]
      exact fun i => normal_ren h (hok i)
  | solFo x t =>
    cases weak with
    | true =>
      change Val.Eqv E (lvRen ρ σ lv _ (ρ _ x))
        (Val.isubst (lvRen ρ σ lv) (Val.isubst (diag ρ.toSubst) t))
      rw [lvRen_ren h, isubst_lvRen h]
      exact eqv_ren ρ hok
    | false =>
      change lvRen ρ σ lv _ (ρ _ x)
        = Val.isubst (lvRen ρ σ lv) (Val.isubst (diag ρ.toSubst) t)
      rw [lvRen_ren h, isubst_lvRen h, hok]
  | solSo X M =>
    change rcRen ρ σ rc _ (ρ _ X) = (M.subst ρ.toSubst).subst (rcRen ρ σ rc)
    rw [rcRen_ren h, subst_rcRen h, hok]

/-- **And so does the whole run**, the prefix renaming along with the system. -/
theorem xRunsFrom_ren (h : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x) {rc : Subst S α α}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ : XSystem S α ι} :
    ∀ (Δ pre : XSystem S α ι), XRunsFrom E R weak rc lv Γ pre Δ →
      XRunsFrom E R weak (rcRen ρ σ rc) (lvRen ρ σ lv) (xRen ρ Γ) (xRen ρ pre) (xRen ρ Δ) := by
  intro Δ
  induction Δ with
  | nil => exact fun _ _ => trivial
  | cons it rest ih =>
    intro pre hrun
    rw [XRunsFrom_cons] at hrun
    refine (XRunsFrom_cons ..).mpr ⟨xItemOk_ren h hrun.1, ?_⟩
    have hih := ih (pre ++ [it]) hrun.2
    rwa [xRen_append] at hih

/-- **`prop:syst_equiv_sub` (5), in the direction the transport is defined**: a solution of `Σ` is a
solution of `Σρ`, with the assignments read through the inverse. The clause the thesis states is the
other direction, and it is this one applied at `σ`, since `Σρσ = Σ`. -/
theorem xSatBy_ren (h : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x) {rc : Subst S α α}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ : XSystem S α ι}
    (hsat : XSatBy E R weak rc lv Γ) :
    XSatBy E R weak (rcRen ρ σ rc) (lvRen ρ σ lv) (xRen ρ Γ) := by
  have hr := xRunsFrom_ren h Γ [] hsat
  rwa [xRen_nil] at hr

end Semantics

/-! ## Dropping the items a solution does not see -/

section Drop2

/-- **Filtering a list cannot change what its readings offer**, when every item filtered out
offers nothing. Both readings a solution looks at — the facts of `Φ, 𝒞` and the parameters — are of
this shape, and a normality condition offers neither. -/
theorem mem_map_filter_iff {β : Type} (f : XItem S α ι → Option β)
    (g : XItem S α ι → Bool) (hg : ∀ it : XItem S α ι, g it = false → f it = none) :
    ∀ (Γ : XSystem S α ι) (b : β), some b ∈ (Γ.filter g).map f ↔ some b ∈ Γ.map f := by
  intro Γ
  induction Γ with
  | nil => exact fun b => Iff.rfl
  | cons it rest ih =>
    intro b
    by_cases hit : g it = true
    · rw [List.filter_cons_of_pos hit, List.map_cons, List.map_cons, List.mem_cons,
        List.mem_cons, ih b]
    · rw [List.filter_cons_of_neg (by simpa using hit), List.map_cons, List.mem_cons,
        hg it (by simpa using hit), ih b]
      simp

theorem xFacts_xDropSlack (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (Γ : XSystem S α ι) : xFacts rc lv (xDropSlack Γ) = xFacts rc lv Γ := by
  ext F
  exact mem_map_filter_iff (XItem.fact rc lv) _
    (fun it h => by cases it <;> simp_all [XItem.isSlack, XItem.fact]) Γ F

theorem xPars_xDropSlack (Γ : XSystem S α ι) : xPars (xDropSlack Γ) = xPars Γ := by
  ext p
  exact mem_map_filter_iff XItem.par _
    (fun it h => by cases it <;> simp_all [XItem.isSlack, XItem.par]) Γ p

/-- **A block of such items declares no parameter**, so appending one leaves the arity
reading of a prefix alone — which is all the condition on a constraint's recipe looks at. -/
theorem xPars_append_slack {A : XSystem S α ι} (hA : ∀ it ∈ A, XItem.isSlack it = true) :
    ∀ pre : XSystem S α ι, xPars (pre ++ A) = xPars pre := by
  intro pre
  ext p
  simp only [xPars, List.map_append, List.mem_append, Set.mem_ofPred_eq, or_iff_left_iff_imp]
  intro hc
  obtain ⟨it, hit, hpar⟩ := List.mem_map.mp hc
  have hn := hA it hit
  cases it <;> simp_all [XItem.isSlack, XItem.par]

/-- **And a solution reads the prefix only through that**, so two prefixes with the same parameters
make the same conditions. -/
theorem xItemOk_congr_pars [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {weak : Bool}
    {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ pre pre' : XSystem S α ι}
    (hpars : xPars pre = xPars pre') {it : XItem S α ι}
    (h : XItemOk E R weak rc lv Γ pre it) : XItemOk E R weak rc lv Γ pre' it := by
  cases it with
  | ded X t => exact ⟨⟨h.1.1, hpars ▸ h.1.2⟩, h.2⟩
  | _ => exact h

/-- **Peeling a block off the front of a run.** -/
theorem xRunsFrom_append_left [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {weak : Bool}
    {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ : XSystem S α ι} :
    ∀ (A B pre : XSystem S α ι), XRunsFrom E R weak rc lv Γ pre (A ++ B) →
      XRunsFrom E R weak rc lv Γ (pre ++ A) B := by
  intro A
  induction A with
  | nil => exact fun B pre h => by simpa using h
  | cons it rest ih =>
    intro B pre h
    rw [List.cons_append, XRunsFrom_cons] at h
    have hih := ih B (pre ++ [it]) h.2
    rwa [List.append_assoc] at hih

/-- **And it only ever asks for *more* parameters**, so a longer prefix is no obstacle. -/
theorem xItemOk_mono_pars [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {weak : Bool}
    {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ pre pre' : XSystem S α ι}
    (hpars : xPars pre ⊆ xPars pre') {it : XItem S α ι}
    (h : XItemOk E R weak rc lv Γ pre it) : XItemOk E R weak rc lv Γ pre' it := by
  cases it with
  | ded X t => exact ⟨RecipeIn.mono hpars h.1, h.2⟩
  | _ => exact h

/-- **A whole run reads its prefix only through the parameters too.** -/
theorem xRunsFrom_congr_pars [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {weak : Bool}
    {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ : XSystem S α ι} :
    ∀ (Δ pre pre' : XSystem S α ι), xPars pre = xPars pre' →
      XRunsFrom E R weak rc lv Γ pre Δ → XRunsFrom E R weak rc lv Γ pre' Δ := by
  intro Δ
  induction Δ with
  | nil => exact fun _ _ _ _ => trivial
  | cons it rest ih =>
    intro pre pre' hpars h
    rw [XRunsFrom_cons] at h ⊢
    refine ⟨xItemOk_congr_pars hpars h.1, ih (pre ++ [it]) (pre' ++ [it]) ?_ h.2⟩
    rw [xPars_append, xPars_append, hpars]

/-- **Moving a par-free item to the right past a block leaves a solution a solution.** The prefix
is read only through its parameters, so the items the move steps over see the same ones, and the
item itself ends up with a longer prefix than it had. -/
theorem xRunsFrom_move_one [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {weak : Bool}
    {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ : XSystem S α ι} :
    ∀ (B pre : XSystem S α ι) (it : XItem S α ι), XItem.par it = none →
      XRunsFrom E R weak rc lv Γ pre (it :: B) →
      XRunsFrom E R weak rc lv Γ pre (B ++ [it]) := by
  intro B
  induction B with
  | nil => exact fun pre it _ h => by simpa using h
  | cons jt rest ih =>
    intro pre it hpar h
    rw [XRunsFrom_cons] at h
    obtain ⟨hit, hrun⟩ := h
    rw [XRunsFrom_cons] at hrun
    obtain ⟨hjt, hrest⟩ := hrun
    have hpre : xPars (pre ++ [it]) = xPars pre := by
      rw [xPars_append]
      simp [xPars, hpar]
    rw [List.cons_append, XRunsFrom_cons]
    refine ⟨xItemOk_congr_pars hpre hjt, ih (pre ++ [jt]) it hpar ?_⟩
    rw [XRunsFrom_cons]
    refine ⟨xItemOk_mono_pars ?_ hit, ?_⟩
    · rw [xPars_append]
      exact Set.subset_union_left
    · refine xRunsFrom_congr_pars rest (pre ++ [it] ++ [jt]) (pre ++ [jt] ++ [it]) ?_ hrest
      rw [xPars_append, xPars_append, xPars_append, xPars_append]
      exact Set.union_right_comm ..

/-- **And so does moving a whole par-free block.** -/
theorem xRunsFrom_move_block [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {weak : Bool}
    {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ : XSystem S α ι} :
    ∀ (Δ B pre : XSystem S α ι), (∀ it ∈ Δ, XItem.par it = none) →
      XRunsFrom E R weak rc lv Γ pre (Δ ++ B) → XRunsFrom E R weak rc lv Γ pre (B ++ Δ) := by
  intro Δ
  induction Δ with
  | nil => exact fun B pre _ h => by simpa using h
  | cons it rest ih =>
    intro B pre hpar h
    rw [List.cons_append] at h
    have h1 := xRunsFrom_move_one (rest ++ B) pre it (hpar it (List.mem_cons_self ..)) h
    rw [List.append_assoc] at h1
    have h2 := ih (B ++ [it]) pre (fun jt hjt => hpar jt (List.mem_cons_of_mem _ hjt)) h1
    rw [List.append_assoc] at h2
    simpa using h2

/-- **The front of a run is a run.** -/
theorem xRunsFrom_of_append [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {weak : Bool}
    {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ : XSystem S α ι} :
    ∀ (A B pre : XSystem S α ι),
      XRunsFrom E R weak rc lv Γ pre (A ++ B) → XRunsFrom E R weak rc lv Γ pre A := by
  intro A
  induction A with
  | nil => exact fun _ _ _ => trivial
  | cons it rest ih =>
    intro B pre h
    rw [List.cons_append, XRunsFrom_cons] at h
    exact (XRunsFrom_cons ..).mpr ⟨h.1, ih B (pre ++ [it]) h.2⟩

/-- **And two runs compose.** -/
theorem xRunsFrom_append [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {weak : Bool}
    {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ : XSystem S α ι} :
    ∀ (A B pre : XSystem S α ι), XRunsFrom E R weak rc lv Γ pre A →
      XRunsFrom E R weak rc lv Γ (pre ++ A) B → XRunsFrom E R weak rc lv Γ pre (A ++ B) := by
  intro A
  induction A with
  | nil => exact fun B pre _ h => by simpa using h
  | cons it rest ih =>
    intro B pre hA hB
    rw [XRunsFrom_cons] at hA
    rw [List.cons_append, XRunsFrom_cons]
    refine ⟨hA.1, ih B (pre ++ [it]) hA.2 ?_⟩
    have he : pre ++ [it] ++ rest = pre ++ it :: rest := by simp
    rwa [he]

/-- **The facts do not move**, being a set. -/
theorem xFacts_perm {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    {Γ Δ : XSystem S α ι} (h : Γ.Perm Δ) : xFacts rc lv Γ = xFacts rc lv Δ := by
  ext F
  exact ⟨fun hF => (h.map _).mem_iff.mp hF, fun hF => (h.map _).mem_iff.mpr hF⟩

/-- **What a list whose non-normality part begins with `it` looks like**: a block of normality
conditions, then `it`, then the rest. -/
theorem exists_dropSlack_cons : ∀ (Δ : XSystem S α ι) (it : XItem S α ι) (L : XSystem S α ι),
    xDropSlack Δ = it :: L → ∃ A rest : XSystem S α ι, Δ = A ++ it :: rest ∧
      (∀ jt ∈ A, XItem.isSlack jt = true) ∧ xDropSlack rest = L := by
  intro Δ
  induction Δ with
  | nil => exact fun it L h => absurd h (by simp [xDropSlack])
  | cons jt rest ih =>
    intro it L h
    by_cases hjt : XItem.isSlack jt = true
    · rw [xDropSlack_cons_slack hjt] at h
      obtain ⟨A, rest', hdec, hA, hL⟩ := ih it L h
      exact ⟨jt :: A, rest', by rw [hdec, List.cons_append], fun kt hkt => by
        rcases List.mem_cons.mp hkt with rfl | hkt'
        · exact hjt
        · exact hA kt hkt', hL⟩
    · rw [xDropSlack_cons_not_slack (by simpa using hjt), List.cons.injEq] at h
      exact ⟨[], rest, by rw [h.1, List.nil_append], fun kt hkt => absurd hkt (by simp), h.2⟩

/-- **And a solution reads the system only through its facts.** -/
theorem xItemOk_congr_facts [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {weak : Bool}
    {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {G G' pre : XSystem S α ι}
    (hfacts : xFacts rc lv G = xFacts rc lv G') {it : XItem S α ι}
    (h : XItemOk E R weak rc lv G pre it) : XItemOk E R weak rc lv G' pre it := by
  cases it with
  | ded X t =>
    refine ⟨h.1, ?_⟩
    cases weak with
    | true =>
      obtain ⟨t', hd', heq'⟩ := h.2
      exact ⟨t', hfacts ▸ hd', heq'⟩
    | false => exact hfacts ▸ h.2
  | _ => exact h


/-- **A run reads its system only through the facts.** -/
theorem xRunsFrom_congr_facts [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {weak : Bool}
    {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {G G' : XSystem S α ι}
    (hfacts : xFacts rc lv G = xFacts rc lv G') :
    ∀ (Δ pre : XSystem S α ι), XRunsFrom E R weak rc lv G pre Δ →
      XRunsFrom E R weak rc lv G' pre Δ := by
  intro Δ
  induction Δ with
  | nil => exact fun _ _ => trivial
  | cons it rest ih =>
    intro pre h
    rw [XRunsFrom_cons] at h ⊢
    exact ⟨xItemOk_congr_facts hfacts h.1, ih (pre ++ [it]) h.2⟩

/-- **A solution survives a par-free block's being moved to the right**, which is the half of the
block-position repair that is about the solution: a `Context` block declares no parameter, so moving
it to the end of its arity zone (`exists_zone_end`) keeps every item's condition — the facts are a
set and do not move at all, the items the block steps over see the same parameters, and the block's
own items end up with a longer prefix than they had. -/
theorem xSatBy_move_block [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {weak : Bool}
    {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {A C B Δ : XSystem S α ι}
    (hpar : ∀ it ∈ Δ, XItem.par it = none)
    (h : XSatBy E R weak rc lv (A ++ Δ ++ C ++ B)) :
    XSatBy E R weak rc lv (A ++ C ++ Δ ++ B) := by
  have hmidperm : (Δ ++ C).Perm (C ++ Δ) := List.perm_append_comm
  have hperm : (A ++ Δ ++ C ++ B).Perm (A ++ C ++ Δ ++ B) := by
    have h1 : A ++ Δ ++ C ++ B = A ++ ((Δ ++ C) ++ B) := by simp
    have h2 : A ++ C ++ Δ ++ B = A ++ ((C ++ Δ) ++ B) := by simp
    rw [h1, h2]
    exact (hmidperm.append_right B).append_left A
  have hpars : xPars ([] ++ A ++ (Δ ++ C)) = xPars ([] ++ A ++ (C ++ Δ)) := by
    simp only [xPars_append]
    rw [Set.union_comm (xPars Δ)]
  have h' : XRunsFrom E R weak rc lv (A ++ C ++ Δ ++ B) [] (A ++ ((Δ ++ C) ++ B)) := by
    refine xRunsFrom_congr_facts (xFacts_perm hperm) _ [] ?_
    have he : A ++ Δ ++ C ++ B = A ++ ((Δ ++ C) ++ B) := by simp
    rw [← he]
    exact h
  have hmid := xRunsFrom_append_left A ((Δ ++ C) ++ B) [] h'
  have hgoal : XRunsFrom E R weak rc lv (A ++ C ++ Δ ++ B) [] (A ++ ((C ++ Δ) ++ B)) :=
    xRunsFrom_append A ((C ++ Δ) ++ B) [] (xRunsFrom_of_append A ((Δ ++ C) ++ B) [] h')
      (xRunsFrom_append (C ++ Δ) B ([] ++ A)
        (xRunsFrom_move_block Δ C ([] ++ A) hpar (xRunsFrom_of_append (Δ ++ C) B ([] ++ A) hmid))
        (xRunsFrom_congr_pars B ([] ++ A ++ (Δ ++ C)) ([] ++ A ++ (C ++ Δ)) hpars
          (xRunsFrom_append_left (Δ ++ C) B ([] ++ A) hmid)))
  rw [XSatBy]
  simpa only [List.append_assoc] using hgoal

/-- **Neither a normality condition's own clause nor a record's reads the prefix at all** — the
prefix is read only by a constraint, through the recipe that answers it. -/
theorem xItemOk_slack_congr_pre [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {weak : Bool}
    {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {G pre pre' : XSystem S α ι}
    {jt : XItem S α ι} (hjn : XItem.isSlack jt = true)
    (h : XItemOk E R weak rc lv G pre jt) : XItemOk E R weak rc lv G pre' jt := by
  cases jt with
  | norm t => exact h
  | solFo x t => exact h
  | solSo X M => exact h
  | eqn Zs A B => exact h
  | _ => exact absurd hjn (by simp [XItem.isSlack])

/-- **A solution survives dropping the items it does not read** — the normality conditions and the
first-order records. The two systems agree once those are dropped, so their facts agree and the
remaining items appear in both in the same order; their prefixes differ, but only by items that
declare no parameter, and the prefix is read only through its parameters. -/
theorem xRunsFrom_dropSlack [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {weak : Bool}
    {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {G G' : XSystem S α ι}
    (hfacts : xFacts rc lv G = xFacts rc lv G') :
    ∀ (Δ Δ' pre pre' : XSystem S α ι), xDropSlack Δ = xDropSlack Δ' → xPars pre = xPars pre' →
      (∀ it ∈ Δ, XItem.isSlack it = true → XItemOk E R weak rc lv G pre it) →
      XRunsFrom E R weak rc lv G' pre' Δ' → XRunsFrom E R weak rc lv G pre Δ := by
  intro Δ
  induction Δ with
  | nil => exact fun _ _ _ _ _ _ _ => trivial
  | cons it rest ih =>
    intro Δ' pre pre' hdrop hpars hnorm hrun
    have hnormpars : ∀ (X : XSystem S α ι) (jt : XItem S α ι), XItem.isSlack jt = true →
        xPars (X ++ [jt]) = xPars X := fun X jt hjt => by
      rw [xPars_append_slack (fun kt hkt => by
        rw [List.mem_singleton.mp hkt]; exact hjt)]
    by_cases hit : XItem.isSlack it = true
    · -- a normality condition: its own condition is given, and the rest still matches `Δ'`
      refine (XRunsFrom_cons ..).mpr ⟨hnorm it (List.mem_cons_self ..) hit, ?_⟩
      rw [xDropSlack_cons_slack hit] at hdrop
      refine ih Δ' (pre ++ [it]) pre' hdrop (by rw [hnormpars pre it hit]; exact hpars)
        (fun jt hjt hjn => xItemOk_slack_congr_pre hjn
          (hnorm jt (List.mem_cons_of_mem it hjt) hjn)) hrun
    · -- otherwise `Δ'` opens with a block of normality conditions, then the same item
      rw [xDropSlack_cons_not_slack (by simpa using hit)] at hdrop
      obtain ⟨A, rest', rfl, hA, hL⟩ := exists_dropSlack_cons Δ' it (xDropSlack rest) hdrop.symm
      have hrun' := xRunsFrom_append_left A (it :: rest') pre' hrun
      rw [XRunsFrom_cons] at hrun'
      have hparsA : xPars (pre' ++ A) = xPars pre := by
        rw [xPars_append_slack hA, hpars]
      refine (XRunsFrom_cons ..).mpr
        ⟨xItemOk_congr_facts hfacts.symm (xItemOk_congr_pars hparsA hrun'.1), ?_⟩
      refine ih rest' (pre ++ [it]) (pre' ++ A ++ [it]) hL.symm ?_ ?_ hrun'.2
      · rw [xPars_append, xPars_append, hparsA]
      · exact fun jt hjt hjn => xItemOk_slack_congr_pre hjn
          (hnorm jt (List.mem_cons_of_mem it hjt) hjn)

end Drop2

/-! ## Renaming an elementary replacement

`Narrowing` is the one rule of `tab:proc_rules2` whose data is not a substitution but §2.5's
elementary replacement `{t₀ ↦ r}`, and the one whose rewrite rule comes from `R` rather than from
the frame. Both need a word.

A replacement renames by renaming its arguments and its target. That the *matching* renames in
**both** directions is where invertibility is used: `Replaces` has a `miss` constructor carrying a
*negated* match, so replaying it needs "the renamed term matches the renamed replacement **only
if** the term matches the replacement", which is false for a non-injective `ρ`.

And the replayed step reduces by the **renamed rule**, which must therefore be in `R`. That is no
new assumption: §4.1 reads the rules as a "fresh rule drawn from `R`", which
`Preliminaires/RuleRenaming.lean` turns into the closure `renClosure R`, and the development already
runs over that closure. `RulesRenClosed` is the property the replay needs and
`rulesRenClosed_renClosure` discharges it — so the cost is nil, but it has to be *stated*: the
thesis' (6) is silent about it.
-/

section Repl

variable {ρ σ : Ren S α}

/-- **A renamed replacement**: the same head symbol, its arguments and its target renamed. -/
def _root_.Preliminaires.ElemRepl.ren (ρ : Ren S α) (e : ElemRepl S α) : ElemRepl S α where
  head := e.head
  args := fun i => (e.args i).subst ρ.toSubst
  target := e.target.subst ρ.toSubst

@[simp] theorem ElemRepl.ren_head (ρ : Ren S α) (e : ElemRepl S α) :
    (e.ren ρ).head = e.head := rfl

@[simp] theorem ElemRepl.ren_args (ρ : Ren S α) (e : ElemRepl S α)
    (i : Fin (S.arity e.head)) : (e.ren ρ).args i = (e.args i).subst ρ.toSubst := rfl

@[simp] theorem ElemRepl.ren_target (ρ : Ren S α) (e : ElemRepl S α) :
    (e.ren ρ).target = e.target.subst ρ.toSubst := rfl

/-- **What a replacement matches, it matches renamed.** -/
theorem ElemRepl.ren_matches (ρ : Ren S α) {e : ElemRepl S α} {τ : S.Srt} {t : Term S α τ}
    (hm : e.Matches (∅ : Rules S α) t) :
    (e.ren ρ).Matches (∅ : Rules S α) (t.subst ρ.toSubst) := by
  obtain ⟨hτ, ws, rfl, hall⟩ := hm
  simp only [conv_empty_iff] at hall
  refine ⟨hτ, fun i => (ws i).subst ρ.toSubst, Term.subst_app .., fun i => ?_⟩
  exact conv_empty_iff.mpr (congrArg (fun t => Term.subst ρ.toSubst t) (hall i))

/-- **And conversely**, at an application: this is the direction `Replaces`' `miss` case needs, and
the one that fails without injectivity. -/
theorem ElemRepl.matches_of_ren_matches (h : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x)
    {e : ElemRepl S α} {τ : S.Srt} {f : S.Op} {hf : S.resSort f = τ}
    {ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)}
    (hm : (e.ren ρ).Matches (∅ : Rules S α) ((Term.app f hf ts).subst ρ.toSubst)) :
    e.Matches (∅ : Rules S α) (Term.app f hf ts) := by
  obtain ⟨hτ, ws, heq, hall⟩ := hm
  simp only [conv_empty_iff] at hall
  rw [Term.subst_app, Term.app.injEq] at heq
  obtain ⟨rfl, hws⟩ := heq
  obtain rfl : (fun i => (ts i).subst ρ.toSubst) = ws := eq_of_heq hws
  refine ⟨hf, ts, rfl, fun i => ?_⟩
  exact conv_empty_iff.mpr (Term.subst_ren_injective h (hall i))

/-- **A syntactic replacement replays under a renaming.** -/
theorem synReplaces_ren (h : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x) {e : ElemRepl S α}
    {τ : S.Srt} {t u : Term S α τ} (hr : SynReplaces e t u) :
    SynReplaces (e.ren ρ) (t.subst ρ.toSubst) (u.subst ρ.toSubst) := by
  induction hr with
  | var x => exact Replaces.var _
  | @hit υ t hτ hm =>
    cases hτ
    exact Replaces.hit rfl (ElemRepl.ren_matches ρ hm)
  | @miss υ g hg vs us hnm _ ih =>
    rw [Term.subst_app, Term.subst_app]
    exact Replaces.miss
      (fun hc => hnm (ElemRepl.matches_of_ren_matches h (by rwa [Term.subst_app]))) ih

/-- **`Narrowing`'s normalisation conditions rename with the replacement.** -/
theorem xNorms_ren (ρ : Ren S α) (e : ElemRepl S α) :
    xRen ρ (xNorms (ι := ι) e) = xNorms (e.ren ρ) := by
  rw [xNorms, xRen_ofFn]
  rfl

/-- **And so does the narrowed system, item by item.** -/
theorem XItem.Narrows.ren (h : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x) {e : ElemRepl S α}
    {it it' : XItem S α ι} (hn : XItem.Narrows e it it') :
    XItem.Narrows (e.ren ρ) (XItem.ren ρ it) (XItem.ren ρ it') := by
  cases hn with
  | pub w => exact .pub _
  | ded X hr => exact .ded _ fun i => synReplaces_ren h (hr i)
  | eq hu hv => exact .eq (fun i => synReplaces_ren h (hu i)) fun i => synReplaces_ren h (hv i)
  | neq hu hv => exact .neq (fun i => synReplaces_ren h (hu i)) fun i => synReplaces_ren h (hv i)
  | know M hr => exact .know _ fun i => synReplaces_ren h (hr i)
  | eqn Zs M N => exact .eqn _ _ _
  | norm t => exact .norm _
  | solFo x t => exact .solFo _ _
  | solSo X M => exact .solSo _ _

theorem xRen_narrows (h : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x) {e : ElemRepl S α}
    {Γ Γ' : XSystem S α ι} (hnar : List.Forall₂ (XItem.Narrows e) Γ Γ') :
    List.Forall₂ (XItem.Narrows (e.ren ρ)) (xRen ρ Γ) (xRen ρ Γ') := by
  induction hnar with
  | nil => exact List.Forall₂.nil
  | cons hhd _ ih => exact List.Forall₂.cons (hhd.ren h) ih

/-- **A normalisation condition of a renamed system is a renamed normalisation condition** — the
inversion `Narrowing`'s side condition on `𝒩` needs. -/
theorem exists_norm_of_mem_xRen {ρ : Ren S α} {Γ : XSystem S α ι} {υ : S.Srt}
    {t : Val S α ι υ} (hmem : XItem.norm t ∈ xRen ρ Γ) :
    ∃ t₀ : Val S α ι υ, XItem.norm t₀ ∈ Γ ∧ t = Val.isubst (diag ρ.toSubst) t₀ := by
  obtain ⟨it, hit, hite⟩ := List.mem_map.mp hmem
  cases it <;> simp only [XItem.ren, XItem.norm.injEq, reduceCtorEq] at hite
  obtain ⟨rfl, hh⟩ := hite
  exact ⟨_, hit, (eq_of_heq hh).symm⟩

/-- **A rule of a renamed frame is a renamed rule**, the inversion the sixth component's bound
reads. -/
theorem exists_know_of_mem_xRen {ρ : Ren S α} {Γ : XSystem S α ι} {υ : S.Srt}
    {M : Term S α υ} {t : Val S α ι υ} (hmem : XItem.know M t ∈ xRen ρ Γ) :
    ∃ (M₀ : Term S α υ) (t₀ : Val S α ι υ), XItem.know M₀ t₀ ∈ Γ ∧
      M = M₀.subst ρ.toSubst ∧ t = Val.isubst (diag ρ.toSubst) t₀ := by
  obtain ⟨it, hit, hite⟩ := List.mem_map.mp hmem
  cases it <;> simp only [XItem.ren, XItem.know.injEq, reduceCtorEq] at hite
  obtain ⟨rfl, hM, ht⟩ := hite
  exact ⟨_, _, hit, (eq_of_heq hM).symm, (eq_of_heq ht).symm⟩

/-- **§4.1's renaming convention, as a property of the rule set**: `R` holds every renaming of
every rule it holds. The closure `renClosure R` has it, and `→_{renClosure R}` is `→_R`. -/
def RulesRenClosed (R : Rules S α) : Prop :=
  ∀ (υ : S.Srt) (a b : Term S α υ), (⟨υ, a, b⟩ : Rule S α) ∈ R →
    ∀ θ : Subst S α α, IsRen θ → (⟨υ, a.subst θ, b.subst θ⟩ : Rule S α) ∈ R

theorem rulesRenClosed_renClosure (R : Rules S α) : RulesRenClosed (renClosure R) :=
  fun _ _ _ hq _ hθ => mem_renClosure_subst hq hθ

/-- **An invertible renaming is injective on any term's variables.** -/
theorem injOnVars_toSubst [DecidableEq (Sigma α)] {ρ : Ren S α} (hρ : Ren.Injective ρ)
    {τ : S.Srt} (t : Term S α τ) : InjOnVars ρ.toSubst t := fun υ x y _ _ h =>
  hρ υ x y (Term.var.inj h)

/-- **And the closure the thesis means is closed under them** — which is all a *replay* uses of
`RulesRenClosed`, the renamings it applies being the invertible ones. A collapsing renaming would
leave that closure, and must: a step at a collapsed copy is an instance of the step at an injective
one, not a renaming of it. -/
theorem mem_renClosureInj_ren [DecidableEq (Sigma α)] {R : Rules S α} {ρ : Ren S α}
    (hρ : Ren.Injective ρ) {υ : S.Srt} {a b : Term S α υ}
    (h : (⟨υ, a, b⟩ : Rule S α) ∈ renClosureInj R) :
    (⟨υ, a.subst ρ.toSubst, b.subst ρ.toSubst⟩ : Rule S α) ∈ renClosureInj R :=
  mem_renClosureInj_subst h (Ren.isRen_toSubst ρ) (injOnVars_toSubst hρ a)

/-- **The rules renamed by a renaming**, as a set. -/
def rulesRen (ρ : Ren S α) (R : Rules S α) : Rules S α :=
  {q | ∃ r ∈ R, q = ⟨r.sort, r.lhs.subst ρ.toSubst, r.rhs.subst ρ.toSubst⟩}

/-- **An invertibly renamed copy of the rules has the same injective closure as the rules.** This
is what lets §4.5's measure be read at a copy of the input rules whose variables are reserved —
the enumerators keep reading the input rules, and every step they make is a step over the closure
of either. Each direction composes the renamings: a fresh copy of the renamed rule is a fresh copy
of the rule through `ρ`, and a fresh copy of the rule is a fresh copy of the renamed one through the
inverse, with injectivity on the variables transported along `ρ`. -/
theorem renClosureInj_rulesRen [DecidableEq (Sigma α)] {R : Rules S α} {ρ σ : Ren S α}
    (hinv : RenInv ρ σ) : renClosureInj (rulesRen ρ R) = renClosureInj R := by
  ext ⟨τ, a, b⟩
  rw [mem_renClosureInj_iff, mem_renClosureInj_iff]
  constructor
  · rintro ⟨l', r', θ, ⟨⟨υ, l, r⟩, hR, hlr⟩, hθ, hinj, rfl, rfl⟩
    obtain ⟨rfl, hlr⟩ := Sigma.mk.inj hlr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq hlr)
    refine ⟨l, r, fun υ x => (ρ.toSubst υ x).subst θ, hR, fun υ x => ?_, ?_,
      Term.subst_subst _ _ _, Term.subst_subst _ _ _⟩
    · exact hθ υ (ρ υ x)
    · intro υ x y hx hy hxy
      refine hinv.injective υ x y (hinj υ (ρ υ x) (ρ υ y) ?_ ?_ hxy)
      · rw [Term.varFinset_subst, Finset.mem_biUnion]
        exact ⟨⟨υ, x⟩, hx, by simp⟩
      · rw [Term.varFinset_subst, Finset.mem_biUnion]
        exact ⟨⟨υ, y⟩, hy, by simp⟩
  · rintro ⟨l, r, θ, hR, hθ, hinj, rfl, rfl⟩
    have hcomp : ∀ {υ : S.Srt} (t : Term S α υ),
        (t.subst ρ.toSubst).subst (fun υ y => θ υ (σ υ y)) = t.subst θ := by
      intro υ t
      rw [Term.subst_subst]
      exact Term.subst_congr fun p _ => by simp [hinv.left]
    refine ⟨l.subst ρ.toSubst, r.subst ρ.toSubst, fun υ y => θ υ (σ υ y),
      ⟨⟨τ, l, r⟩, hR, rfl⟩, fun υ y => hθ υ (σ υ y), ?_, (hcomp l).symm, (hcomp r).symm⟩
    intro υ x' y' hx' hy' hxy
    rw [Term.varFinset_subst, Finset.mem_biUnion] at hx' hy'
    obtain ⟨⟨υx, x⟩, hx, hx'⟩ := hx'
    obtain ⟨⟨υy, y⟩, hy, hy'⟩ := hy'
    simp only [Ren.toSubst_apply, Term.varFinset_var, Finset.mem_singleton] at hx' hy'
    obtain ⟨rfl, hx'⟩ := Sigma.mk.inj hx'
    obtain ⟨rfl, hy'⟩ := Sigma.mk.inj hy'
    obtain rfl := eq_of_heq hx'
    obtain rfl := eq_of_heq hy'
    simp only [hinv.left] at hxy
    rw [hinj υ x y hx hy hxy]

/-- **A rule the renaming fixes is the same rule.** This is what §4.5 has in place of
`RulesRenClosed`, which a **finite** `R` cannot satisfy: §4.1's convention reserves the rewrite
rules' own variables, so a renaming that respects the reservations leaves every rule where it is,
and the replayed step fires at the very rule the old one did. -/
theorem mem_of_rule_fix [DecidableEq (Sigma α)] {R : Rules S α} {υ : S.Srt} {a b : Term S α υ}
    (hfix : ∀ rule ∈ R, ∀ p ∈ rule.lhs.varFinset ∪ rule.rhs.varFinset, ρ p.1 p.2 = p.2)
    (hR : (⟨υ, a, b⟩ : Rule S α) ∈ R) :
    (⟨υ, a.subst ρ.toSubst, b.subst ρ.toSubst⟩ : Rule S α) ∈ R := by
  have ha : a.subst ρ.toSubst = a := Term.subst_eq_self_of_eq_var fun p hp => by
    rw [Ren.toSubst_apply, hfix _ hR p (Finset.mem_union_left _ hp)]
  have hb : b.subst ρ.toSubst = b := Term.subst_eq_self_of_eq_var fun p hp => by
    rw [Ren.toSubst_apply, hfix _ hR p (Finset.mem_union_right _ hp)]
  rw [ha, hb]
  exact hR

/-- **A renamed non-variable subterm of a renamed term is a subterm of the term.** The dag of a
renamed term is the renamed dag: the only nodes a substitution adds are the values it puts at the
variables, and a renaming puts variables there. This is what `Narrowing`'s side condition on `𝒩`
reads — the replaced term must not already be marked normal. -/
theorem mem_subterms_ren (h : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x) {υ : S.Srt} {f : S.Op}
    {hf : S.resSort f = υ} {ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)} :
    ∀ {τ : S.Srt} {t : Term S α τ},
      (⟨υ, (Term.app f hf ts).subst ρ.toSubst⟩ : (υ' : S.Srt) × Term S α υ')
        ∈ (t.subst ρ.toSubst).subterms →
      (⟨υ, Term.app f hf ts⟩ : (υ' : S.Srt) × Term S α υ') ∈ t.subterms := by
  intro τ t
  induction t with
  | var x =>
    intro hc
    rw [Term.subst_var, Ren.toSubst_apply, Term.subterms_var, Set.mem_singleton_iff,
      Sigma.mk.injEq] at hc
    obtain ⟨rfl, hh⟩ := hc
    exact absurd (eq_of_heq hh) (Term.subst_ne_var_of_ne_var (fun y => by simp) _)
  | app g hg us ih =>
    intro hc
    rw [Term.subst_app, Term.subterms_app] at hc
    rcases hc with hc | hc
    · rw [Sigma.mk.injEq] at hc
      obtain ⟨rfl, hh⟩ := hc
      have hroot : Term.app f hf ts = Term.app g hg us :=
        Term.subst_ren_injective h ((eq_of_heq hh).trans (Term.subst_app ρ.toSubst g hg us).symm)
      rw [hroot]
      exact Term.self_mem_subterms _
    · rw [Set.mem_iUnion] at hc
      obtain ⟨i, hi⟩ := hc
      exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, ih i hi⟩)

end Repl

section Agree

variable [DecidableEq (Sigma α)] {ρ₀ : Subst S α α} {ρ : Ren S α}

/-- **A renaming that fixes a term's variables fixes the term** — which is how §4.1's reservation
of the rewrite rules' variables makes a rule of `ℛ` a rule of `ℛ` again on the other side of a
renaming. -/
theorem Term.subst_ren_eq_self {τ : S.Srt} {t : Term S α τ}
    (h : ∀ p ∈ t.varFinset, ρ p.1 p.2 = p.2) : t.subst ρ.toSubst = t :=
  Term.subst_eq_self_of_eq_var fun p hp => by rw [Ren.toSubst_apply, h p hp]

/-- **A renaming that fixes a value's variables fixes the value.** -/
theorem Val.isubst_ren_eq_self {τ : S.Srt} {t : Val S α ι τ}
    (hfo : ∀ p ∈ Val.vars t, ρ p.1 p.2 = p.2) :
    Val.isubst (diag ρ.toSubst) t = t := by
  funext i
  rw [isubst_diag_apply]
  refine Term.subst_eq_self_of_eq_var fun p hp => ?_
  rw [Ren.toSubst, hfo p (Set.mem_iUnion.mpr ⟨i, hp⟩)]

/-- **A renaming that fixes an item's variables fixes the item** — the three readings being the
values, the recipes and what the item introduces, which is where an equation's binders sit. -/
theorem XItem.ren_eq_self_of_fix {it : XItem S α ι}
    (hv : ∀ p ∈ XItem.valVars it, ρ p.1 p.2 = p.2)
    (hr : ∀ p ∈ XItem.recipeVars it, ρ p.1 p.2 = p.2)
    (hi : ∀ p ∈ XItem.intro it, ρ p.1 p.2 = p.2) : XItem.ren ρ it = it := by
  cases it with
  | @pub τ w =>
    rw [XItem.ren, hi ⟨τ, w⟩ rfl]
  | @ded τ X t =>
    rw [XItem.ren, hi ⟨τ, X⟩ rfl, Val.isubst_ren_eq_self hv]
  | eq u v =>
    rw [XItem.ren, Val.isubst_ren_eq_self fun p hp => hv p (Or.inl hp),
      Val.isubst_ren_eq_self fun p hp => hv p (Or.inr hp)]
  | neq u v =>
    rw [XItem.ren, Val.isubst_ren_eq_self fun p hp => hv p (Or.inl hp),
      Val.isubst_ren_eq_self fun p hp => hv p (Or.inr hp)]
  | know M t =>
    rw [XItem.ren, Val.isubst_ren_eq_self hv, Term.subst_ren_eq_self hr]
  | eqn Zs M N =>
    have hz : (Zs.map fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) = Zs := by
      refine (List.map_congr_left fun p hp => ?_).trans (List.map_id _)
      rw [hi p hp]
      rfl
    rw [XItem.ren, hz, Term.subst_ren_eq_self fun p hp => hr p (Or.inl hp),
      Term.subst_ren_eq_self fun p hp => hr p (Or.inr hp)]
  | norm t =>
    rw [XItem.ren, Val.isubst_ren_eq_self hv]
  | @solFo τ x t =>
    rw [XItem.ren, hi ⟨τ, x⟩ rfl, Val.isubst_ren_eq_self hv]
  | @solSo τ X M =>
    rw [XItem.ren, hi ⟨τ, X⟩ rfl, Term.subst_ren_eq_self hr]

/-- **And a renaming that fixes a system's variables fixes the system.** This is what lets a cover
move a rule's *fresh* names and leave the system they are fresh for alone. -/
theorem xRen_eq_self_of_fix {Γ : XSystem S α ι} (h : ∀ p ∈ xVars Γ, ρ p.1 p.2 = p.2) :
    xRen ρ Γ = Γ := by
  rw [xRen]
  refine (List.map_congr_left fun it hit => ?_).trans (List.map_id _)
  refine XItem.ren_eq_self_of_fix (fun p hp => h p ?_) (fun p hp => h p ?_) (fun p hp => h p ?_)
  · exact Or.inl (Or.inl (Set.mem_biUnion hit hp))
  · exact Or.inl (Or.inr (Set.mem_biUnion hit hp))
  · exact Or.inr (Set.mem_biUnion hit hp)

/-! ### Reading the record's images in the renamed system

The endgame compares the system the phase reaches with `Σρ` for an **invertible renaming** `ρ`
agreeing with the record `ρ₀`, and what the run's lemmas produce are the record's images. These
three say when the two readings agree, item by item: on the recipes the renaming must agree with
the record, on the values it must be the identity, and on an equation's binders it must fix the
names.
-/

/-- **A rule's image under the record is a rule of the renamed system.** -/
theorem mem_xRen_know_of_agree {Γ : XSystem S α ι} {τ : S.Srt} {M₀ : Term S α τ}
    {t : Val S α ι τ} (hit : XItem.know M₀ t ∈ Γ)
    (hagree : ∀ p ∈ M₀.varFinset, ρ₀ p.1 p.2 = Term.var (ρ p.1 p.2))
    (hfo : ∀ p ∈ Val.vars t, ρ p.1 p.2 = p.2) :
    XItem.know (M₀.subst ρ₀) t ∈ xRen ρ Γ := by
  refine List.mem_map.mpr ⟨XItem.know M₀ t, hit, ?_⟩
  rw [XItem.ren, Val.isubst_ren_eq_self (ι := ι) hfo]
  exact congrArg (fun M => XItem.know M t)
    (Term.subst_congr fun p hp => by rw [hagree p hp, Ren.toSubst]).symm

/-- **And a constraint's.** -/
theorem mem_xRen_ded_of_agree {Γ : XSystem S α ι} {τ : S.Srt} {X : α τ} {t : Val S α ι τ}
    (hit : XItem.ded X t ∈ Γ) (hfo : ∀ p ∈ Val.vars t, ρ p.1 p.2 = p.2) :
    XItem.ded (ρ τ X) t ∈ xRen ρ Γ := by
  refine List.mem_map.mpr ⟨XItem.ded X t, hit, ?_⟩
  rw [XItem.ren, Val.isubst_ren_eq_self (ι := ι) hfo]

/-- **And an equation's**, where the binders must be names the renaming fixes — the reservation of
`𝒴`, read at the equation rather than at the clause of `Qadd`. -/
theorem mem_xRen_eqn_of_agree {Γ : XSystem S α ι} {Zs : List (Sigma α)} {τ : S.Srt}
    {A B : Term S α τ} (hit : XItem.eqn Zs A B ∈ Γ)
    (hZs : ∀ p ∈ Zs, ρ p.1 p.2 = p.2)
    (hagreeA : ∀ p ∈ A.varFinset, ρ₀ p.1 p.2 = Term.var (ρ p.1 p.2))
    (hagreeB : ∀ p ∈ B.varFinset, ρ₀ p.1 p.2 = Term.var (ρ p.1 p.2)) :
    XItem.eqn Zs (A.subst ρ₀) (B.subst ρ₀) ∈ xRen ρ Γ := by
  refine List.mem_map.mpr ⟨XItem.eqn Zs A B, hit, ?_⟩
  rw [XItem.ren]
  have hz : (Zs.map fun p => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) = Zs := by
    refine (List.map_congr_left fun p hp => ?_).trans (List.map_id _)
    rw [hZs p hp]
    rfl
  have hA : A.subst ρ₀ = A.subst ρ.toSubst :=
    Term.subst_congr fun p hp => by rw [hagreeA p hp, Ren.toSubst]
  have hB : B.subst ρ₀ = B.subst ρ.toSubst :=
    Term.subst_congr fun p hp => by rw [hagreeB p hp, Ren.toSubst]
  rw [hz, hA, hB]

end Agree

/-! ### The terms of a renamed system

§4.5's first component is read at `xSt Γ i`, the dag of the system's values at one index, and the
renamed system's dag is the renamed dag. That needs one fact about terms: a **renaming** adds no
node, because what it puts at a variable is a variable, so the dag of `tρ` is the image of the dag
of `t`. (A general substitution does add nodes, which is what `ncard_subterms_subst` has to pay
for.)
-/

section StRen

/-- **The dag of a renamed term is the renamed dag.** -/
theorem Term.subterms_subst_ren (ρ : Ren S α) {τ : S.Srt} (t : Term S α τ) :
    (t.subst ρ.toSubst).subterms
      = (fun w : (υ : S.Srt) × Term S α υ =>
          (⟨w.1, w.2.subst ρ.toSubst⟩ : (υ : S.Srt) × Term S α υ)) '' t.subterms := by
  induction t with
  | var x => simp
  | app f hf ts ih =>
    simp only [Term.subst_app, Term.subterms_app, Set.image_insert_eq, Set.image_iUnion, ih]

/-- **A renaming does not change a term's size**, putting one variable where one variable was. -/
theorem Term.size_subst_ren (ρ : Ren S α) {τ : S.Srt} (t : Term S α τ) :
    (t.subst ρ.toSubst).size = t.size := by
  induction t with
  | var x => rfl
  | app f hf ts ih =>
    rw [Term.subst_app, Term.size_app, Term.size_app]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => ih i)

/-- **A proper subterm of a renamed term is a renamed proper subterm**, read both ways: the
forward half holds of any substitution, and the inverse undoes it. -/
theorem isProperSubterm_ren_iff {ρ σ : Ren S α} (hinv : RenInv ρ σ) {τ τ' : S.Srt}
    {s : Term S α τ} {t : Term S α τ'} :
    IsProperSubterm (s.subst ρ.toSubst) (t.subst ρ.toSubst) ↔ IsProperSubterm s t := by
  refine ⟨fun h => ?_, fun h => h.subst _⟩
  have h' := h.subst σ.toSubst
  rwa [Term.subst_ren_ren hinv.left, Term.subst_ren_ren hinv.left] at h'

/-- **The values the measure reads off a renamed item are the renamed values.** -/
theorem XItem.measVals_ren (ρ : Ren S α) (it : XItem S α ι) :
    XItem.measVals (XItem.ren ρ it)
      = (XItem.measVals it).map fun q =>
          (⟨q.1, Val.isubst (diag ρ.toSubst) q.2⟩ : (τ : S.Srt) × Val S α ι τ) := by
  cases it <;> simp [XItem.ren, XItem.measVals]

/-- **And so are the values the measure reads off the whole system.** -/
theorem flatMap_measVals_xRen (ρ : Ren S α) (Γ : XSystem S α ι) :
    (xRen ρ Γ).flatMap XItem.measVals
      = (Γ.flatMap XItem.measVals).map fun q =>
          (⟨q.1, Val.isubst (diag ρ.toSubst) q.2⟩ : (τ : S.Srt) × Val S α ι τ) := by
  rw [xRen, List.flatMap_map, List.map_flatMap]
  exact List.flatMap_congr fun it _ => XItem.measVals_ren ρ it

/-- **So the dag of a renamed system is the renamed dag**, index by index. -/
theorem xSt_xRen (ρ : Ren S α) (Γ : XSystem S α ι) (i : ι) :
    xSt (xRen ρ Γ) i
      = (fun w : STerm S α => (⟨w.1, w.2.subst ρ.toSubst⟩ : STerm S α)) '' xSt Γ i := by
  have hfl := flatMap_measVals_xRen (ι := ι) ρ Γ
  ext w
  simp only [xSt, hfl, Set.mem_iUnion, List.mem_map, Set.mem_image, exists_prop]
  constructor
  · rintro ⟨q, ⟨r, hr, rfl⟩, hw⟩
    dsimp only at hw
    rw [isubst_diag_apply, Term.subterms_subst_ren, Set.mem_image] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact ⟨v, ⟨r, hr, hv⟩, rfl⟩
  · rintro ⟨v, ⟨r, hr, hv⟩, rfl⟩
    refine ⟨_, ⟨r, hr, rfl⟩, ?_⟩
    dsimp only
    rw [isubst_diag_apply, Term.subterms_subst_ren]
    exact ⟨v, hv, rfl⟩

/-- **A renaming conjugated twice is the identity**, which is what reads an assignment of the
renamed system back at the system. -/
theorem rcRen_rcRen {ρ σ : Ren S α} (hinv : RenInv ρ σ) (rc : Subst S α α) :
    rcRen ρ σ (rcRen σ ρ rc) = rc := by
  funext τ y
  rw [rcRen, rcRen, hinv.right, Term.subst_ren_ren hinv.right]

end StRen

/-! ## Renaming a decomposition

The two `Context` rules cut a rewrite rule by a decomposition (`def:decomp`), whose context is a
term **over holes that hold the terms they stand for**. So a renaming acts on it twice over: on the
holes, which are terms, and through them on the context. `holeRen` is that induced renaming, and
`Decomp.ren` carries a decomposition of `l` to one of `lρ` — `def:decomp`'s nine clauses, each from
the clause it renames. Two of them need the renaming to be *invertible* rather than merely
sort-preserving: `nodup`, because the holes must stay distinct, and `zsVar`, whose "`z_j` is a
variable of none of the `lᵢ`" is a negative statement.
-/

section Decomps

variable {ρ σ : Ren S α}

/-- **The renaming a renaming induces on the holes.** A hole holds a term, so it renames with
it. -/
def holeRen (ρ : Ren S α) : Ren S (Hole S α) := fun _ m => m.subst ρ.toSubst

theorem renInv_holeRen (hinv : RenInv ρ σ) : RenInv (holeRen ρ) (holeRen σ) :=
  ⟨fun _ m => Term.subst_ren_ren hinv.left m, fun _ m => Term.subst_ren_ren hinv.right m⟩

/-- **A hole of a renamed context is a renamed hole**, and conversely. -/
theorem holeIn_subst_ren_iff {β : S.Srt → Type} (ν : Ren S β) {q : Sigma β} :
    ∀ {τ : S.Srt} (D : Term S β τ),
      HoleIn q (D.subst ν.toSubst) ↔ ∃ q₀ : Sigma β, HoleIn q₀ D ∧ q = ⟨q₀.1, ν q₀.1 q₀.2⟩ := by
  intro τ D
  induction D with
  | var x =>
    rw [Term.subst_var, Ren.toSubst_apply, holeIn_var]
    exact ⟨fun hc => ⟨⟨_, x⟩, rfl, hc⟩, fun ⟨q₀, hq₀, hqe⟩ => by rw [hqe, hq₀]⟩
  | app f hf Ds ih =>
    rw [Term.subst_app, holeIn_app]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨q₀, hq₀, hqe⟩ := (ih i).mp hi
      exact ⟨q₀, (holeIn_app f hf Ds).mpr ⟨i, hq₀⟩, hqe⟩
    · rintro ⟨q₀, hq₀, hqe⟩
      obtain ⟨i, hi⟩ := (holeIn_app f hf Ds).mp hq₀
      exact ⟨i, (ih i).mpr ⟨q₀, hi, hqe⟩⟩

/-- **Reading a renamed context's holes as their terms is reading them and then renaming** —
`def:decomp`'s `l = D[l₁,…]` on both sides of a renaming. -/
theorem subst_holes_ren (ρ : Ren S α) {τ : S.Srt} (D : Term S (Hole S α) τ) :
    (D.subst (holeRen ρ).toSubst).subst (fun _ m => m)
      = (D.subst (fun _ m => m)).subst ρ.toSubst := by
  rw [Term.subst_subst, Term.subst_subst]
  rfl

section HoleVars

variable [DecidableEq (Sigma α)]

/-- **A hole that holds a variable of a term still holds one of the renamed term.** -/
theorem holeVarIn_ren (ρ : Ren S α) {q : Sigma (Hole S α)} {υ : S.Srt} {t : Term S α υ}
    (hv : HoleVarIn q t) :
    HoleVarIn (⟨q.1, holeRen ρ q.1 q.2⟩ : Sigma (Hole S α)) (t.subst ρ.toSubst) := by
  obtain ⟨y, hy, hmem⟩ := hv
  refine ⟨ρ q.1 y, ?_, ?_⟩
  · change (q.2).subst ρ.toSubst = Term.var (ρ q.1 y)
    rw [hy, Term.subst_var, Ren.toSubst_apply]
  · rw [Term.varFinset_ren']
    exact Finset.mem_image_of_mem _ hmem

/-- **And conversely** — the direction `zsVar` needs, where invertibility is used. -/
theorem holeVarIn_of_ren (hinv : RenInv ρ σ) {q : Sigma (Hole S α)} {υ : S.Srt}
    {t : Term S α υ}
    (hv : HoleVarIn (⟨q.1, holeRen ρ q.1 q.2⟩ : Sigma (Hole S α)) (t.subst ρ.toSubst)) :
    HoleVarIn q t := by
  obtain ⟨y', hy', hmem⟩ := hv
  rw [Term.varFinset_ren', Finset.mem_image] at hmem
  obtain ⟨⟨p₁, p₂⟩, hp, hpe⟩ := hmem
  simp only [Sigma.mk.injEq] at hpe
  obtain ⟨rfl, hh⟩ := hpe
  obtain rfl : ρ q.1 p₂ = y' := eq_of_heq hh
  have hb := Term.subst_ren_ren hinv.left (q.2)
  rw [show (q.2).subst ρ.toSubst = Term.var (ρ q.1 p₂) from hy', Term.subst_var,
    Ren.toSubst_apply, hinv.left] at hb
  exact ⟨p₂, hb.symm, hp⟩

end HoleVars

section Decomp

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **`def:decomp` renames.** -/
def Decomp.ren (hinv : RenInv ρ σ) {τ₀ : S.Srt} {l : Term S α τ₀}
    (d : Decomp l) : Decomp (l.subst ρ.toSubst) where
  ctx := d.ctx.subst (holeRen ρ).toSubst
  pubCtx := pubTerm_ren _ d.pubCtx
  inst := by rw [subst_holes_ren, d.inst]
  ls := d.ls.map fun q => ⟨q.1, holeRen ρ q.1 q.2⟩
  ys := d.ys.map fun q => ⟨q.1, holeRen ρ q.1 q.2⟩
  zs := d.zs.map fun q => ⟨q.1, holeRen ρ q.1 q.2⟩
  mem_pars := fun q => by
    rw [holeIn_subst_ren_iff, ← List.map_append, ← List.map_append]
    constructor
    · rintro ⟨q₀, hq₀, rfl⟩
      exact List.mem_map_of_mem ((d.mem_pars q₀).mp hq₀)
    · intro hq
      obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
      exact ⟨q₀, (d.mem_pars q₀).mpr hq₀, rfl⟩
  nodup := by
    rw [← List.map_append, ← List.map_append]
    exact d.nodup.map (Ren.sigma_injective (renInv_holeRen hinv).injective)
  lsApp := by
    intro q hq y
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    exact Term.subst_ne_var_of_ne_var (d.lsApp q₀ hq₀) y
  ysVar := by
    intro q hq
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    obtain ⟨p₀, hp₀, hvar⟩ := d.ysVar q₀ hq₀
    exact ⟨_, List.mem_map_of_mem hp₀, holeVarIn_ren ρ hvar⟩
  zsVar := by
    intro q hq
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    obtain ⟨⟨y, hy⟩, hno⟩ := d.zsVar q₀ hq₀
    refine ⟨⟨ρ q₀.1 y, ?_⟩, ?_⟩
    · change (q₀.2).subst ρ.toSubst = Term.var (ρ q₀.1 y)
      rw [hy, Term.subst_var, Ren.toSubst_apply]
    · intro p hp hc
      obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
      exact hno p₀ hp₀ (holeVarIn_of_ren hinv hc)

/-- **And a proper decomposition stays proper**: the context is still not a bare hole. -/
theorem Decomp.proper_ren (hinv : RenInv ρ σ) {τ₀ : S.Srt} {l : Term S α τ₀} {d : Decomp l}
    (hd : d.Proper) : (d.ren hinv).Proper :=
  fun m => Term.subst_ne_var_of_ne_var hd m

@[simp] theorem Decomp.ren_ctx (hinv : RenInv ρ σ) {τ₀ : S.Srt} {l : Term S α τ₀}
    (d : Decomp l) : (d.ren hinv).ctx = d.ctx.subst (holeRen ρ).toSubst := rfl

@[simp] theorem Decomp.ren_ls (hinv : RenInv ρ σ) {τ₀ : S.Srt} {l : Term S α τ₀}
    (d : Decomp l) :
    (d.ren hinv).ls = d.ls.map fun q => (⟨q.1, holeRen ρ q.1 q.2⟩ : Sigma (Hole S α)) := rfl

@[simp] theorem Decomp.ren_ys (hinv : RenInv ρ σ) {τ₀ : S.Srt} {l : Term S α τ₀}
    (d : Decomp l) :
    (d.ren hinv).ys = d.ys.map fun q => (⟨q.1, holeRen ρ q.1 q.2⟩ : Sigma (Hole S α)) := rfl

@[simp] theorem Decomp.ren_zs (hinv : RenInv ρ σ) {τ₀ : S.Srt} {l : Term S α τ₀}
    (d : Decomp l) :
    (d.ren hinv).zs = d.zs.map fun q => (⟨q.1, holeRen ρ q.1 q.2⟩ : Sigma (Hole S α)) := rfl

theorem Decomp.ren_pars (hinv : RenInv ρ σ) {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l) :
    (d.ren hinv).pars = d.pars.map fun q => (⟨q.1, holeRen ρ q.1 q.2⟩ : Sigma (Hole S α)) := by
  have hl : (d.ren hinv).pars = (d.ren hinv).ls ++ (d.ren hinv).ys ++ (d.ren hinv).zs := rfl
  have hr : d.pars = d.ls ++ d.ys ++ d.zs := rfl
  rw [hl, hr, Decomp.ren_ls, Decomp.ren_ys, Decomp.ren_zs, List.map_append, List.map_append]

/-- **Casting a decomposition along an equation of its left-hand side leaves its data alone.** -/
theorem Decomp.ctx_cast {τ₀ : S.Srt} : ∀ {a b : Term S α τ₀} (h : a = b) (d : Decomp a),
    (h ▸ d : Decomp b).ctx = d.ctx
  | _, _, rfl, _ => rfl

theorem Decomp.ls_cast {τ₀ : S.Srt} : ∀ {a b : Term S α τ₀} (h : a = b) (d : Decomp a),
    (h ▸ d : Decomp b).ls = d.ls
  | _, _, rfl, _ => rfl

theorem Decomp.ys_cast {τ₀ : S.Srt} : ∀ {a b : Term S α τ₀} (h : a = b) (d : Decomp a),
    (h ▸ d : Decomp b).ys = d.ys
  | _, _, rfl, _ => rfl

theorem Decomp.zs_cast {τ₀ : S.Srt} : ∀ {a b : Term S α τ₀} (h : a = b) (d : Decomp a),
    (h ▸ d : Decomp b).zs = d.zs
  | _, _, rfl, _ => rfl

/-- **A decomposition of a fresh copy of a left-hand side is the renaming of a decomposition of
the left-hand side itself.** The copy is `lθ` for a renaming `θ` injective on `l`'s variables — the
shape `renClosureInj` hands out — and that is not an invertible renaming; but it agrees on `l`'s
variables with one (`exists_renInv_of_injOn`), so `lθ = lρ'` for an invertible `ρ'`, and
`Decomp.ren` carries the decomposition back along `ρ'`'s inverse and forward again. What comes out
is a decomposition `d₀` of `l` whose renaming has exactly the four data fields of `d`, which is what
a branching datum over `ℛ` itself needs of a step taken over the closure (finding 144). -/
theorem exists_decomp_ren_of_injOnVars {θ : Subst S α α}
    (hθ : IsRen θ) {τ₀ : S.Srt} {l : Term S α τ₀} (hinj : InjOnVars θ l)
    (d : Decomp (l.subst θ)) :
    ∃ (ρ' σ' : Ren S α) (hinv : RenInv ρ' σ') (d₀ : Decomp l),
      (∀ p ∈ l.varFinset, ρ'.toSubst p.1 p.2 = θ p.1 p.2) ∧
      (∀ p : Sigma α, p ∉ l.varFinset →
        (∀ q ∈ l.varFinset, ∀ y : α q.1, θ q.1 q.2 = Term.var y → (⟨q.1, y⟩ : Sigma α) ≠ p) →
        ρ' p.1 p.2 = p.2) ∧
      d.ctx = (d₀.ren hinv).ctx ∧ d.ls = (d₀.ren hinv).ls ∧ d.ys = (d₀.ren hinv).ys ∧
        d.zs = (d₀.ren hinv).zs := by
  obtain ⟨ρ', σ', hinv, hρθ, hfix'⟩ := exists_renInv_of_isRen_injOnVars hθ hinj
  have hl : l.subst θ = l.subst ρ'.toSubst :=
    Term.subst_congr fun p hp => (hρθ p hp).symm
  -- read `d` at the invertible copy, pull it back, and push it forward again
  have hback : (l.subst ρ'.toSubst).subst σ'.toSubst = l := Term.subst_ren_ren hinv.left l
  refine ⟨ρ', σ', hinv, hback ▸ (hl ▸ d).ren hinv.symm, hρθ, hfix', ?_, ?_, ?_, ?_⟩
  · rw [Decomp.ren_ctx, Decomp.ctx_cast, Decomp.ren_ctx, Decomp.ctx_cast,
      Term.subst_ren_ren (renInv_holeRen hinv).right]
  · rw [Decomp.ren_ls, Decomp.ls_cast, Decomp.ren_ls, Decomp.ls_cast, List.map_map]
    symm
    refine (List.map_congr_left fun q _ => ?_).trans (List.map_id d.ls)
    simp [Function.comp, holeRen, Term.subst_ren_ren hinv.right]
  · rw [Decomp.ren_ys, Decomp.ys_cast, Decomp.ren_ys, Decomp.ys_cast, List.map_map]
    symm
    refine (List.map_congr_left fun q _ => ?_).trans (List.map_id d.ys)
    simp [Function.comp, holeRen, Term.subst_ren_ren hinv.right]
  · rw [Decomp.ren_zs, Decomp.zs_cast, Decomp.ren_zs, Decomp.zs_cast, List.map_map]
    symm
    refine (List.map_congr_left fun q _ => ?_).trans (List.map_id d.zs)
    simp [Function.comp, holeRen, Term.subst_ren_ren hinv.right]

/-- **The variables the holes `l₁,…,lₙ` contribute rename**, which is where §4.1's convention on a
`Context` rule's unifier is read. -/
theorem Decomp.lsVars_ren (hinv : RenInv ρ σ) {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l) :
    (d.ren hinv).lsVars = (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) '' d.lsVars := by
  ext w
  constructor
  · intro hw
    obtain ⟨q, hq, hwq⟩ := Set.mem_iUnion₂.mp hw
    rw [Decomp.ren_ls] at hq
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    rw [Finset.mem_coe, holeRen, Term.varFinset_ren', Finset.mem_image] at hwq
    obtain ⟨w₀, hw₀, rfl⟩ := hwq
    exact ⟨w₀, Set.mem_iUnion₂.mpr ⟨q₀, hq₀, Finset.mem_coe.mpr hw₀⟩, rfl⟩
  · rintro ⟨w₀, hw₀, rfl⟩
    obtain ⟨q₀, hq₀, hwq⟩ := Set.mem_iUnion₂.mp hw₀
    refine Set.mem_iUnion₂.mpr ⟨⟨q₀.1, holeRen ρ q₀.1 q₀.2⟩, ?_, ?_⟩
    · rw [Decomp.ren_ls]
      exact List.mem_map_of_mem hq₀
    · rw [Finset.mem_coe, holeRen, Term.varFinset_ren', Finset.mem_image]
      exact ⟨w₀, Finset.mem_coe.mp hwq, rfl⟩

/-- **A hole of the renamed decomposition is a renamed hole.** -/
theorem Decomp.exists_mem_pars_of_ren (hinv : RenInv ρ σ) {τ₀ : S.Srt} {l : Term S α τ₀}
    {d : Decomp l} {q : Sigma (Hole S α)} (hq : q ∈ (d.ren hinv).pars) :
    ∃ q₀ ∈ d.pars, q = ⟨q₀.1, holeRen ρ q₀.1 q₀.2⟩ := by
  rw [Decomp.ren_pars] at hq
  obtain ⟨q₀, hq₀, hqe⟩ := List.mem_map.mp hq
  exact ⟨q₀, hq₀, hqe.symm⟩

end Decomp

end Decomps

/-! ### What a `Context` rule inserts, renamed

Both `Context` rules read the frame through a recipe assignment `rcp` indexed by the holes, and
invent one fresh variable `Y_q` per hole of `d.ys ++ d.zs`. Under a renaming the holes move, so both
have to be re-indexed through the *inverse* renaming on the holes — `rcpRen` and `ysRen`, the
hole-indexed `rcRen`.
-/

section BlockRen

variable {ρ σ : Ren S α}

/-- The recipes, re-indexed through the renamed holes. -/
def rcpRen (ρ σ : Ren S α) (rcp : Subst S (Hole S α) α) : Subst S (Hole S α) α :=
  fun τ m => (rcp τ (m.subst σ.toSubst)).subst ρ.toSubst

/-- The fresh variables, re-indexed through the renamed holes. -/
def ysRen (ρ σ : Ren S α) (Ys : (q : Sigma (Hole S α)) → α q.1) :
    (q : Sigma (Hole S α)) → α q.1 :=
  fun q => ρ q.1 (Ys ⟨q.1, (q.2).subst σ.toSubst⟩)

theorem rcpRen_ren (hinv : RenInv ρ σ) (rcp : Subst S (Hole S α) α) {τ : S.Srt}
    (m : Hole S α τ) : rcpRen ρ σ rcp τ (holeRen ρ τ m) = (rcp τ m).subst ρ.toSubst := by
  change (rcp τ ((m.subst ρ.toSubst).subst σ.toSubst)).subst ρ.toSubst = _
  rw [Term.subst_ren_ren hinv.left]

theorem ysRen_ren (hinv : RenInv ρ σ) (Ys : (q : Sigma (Hole S α)) → α q.1)
    (q : Sigma (Hole S α)) :
    ysRen ρ σ Ys ⟨q.1, holeRen ρ q.1 q.2⟩ = ρ q.1 (Ys q) := by
  change ρ q.1 (Ys ⟨q.1, ((q.2).subst ρ.toSubst).subst σ.toSubst⟩) = _
  rw [Term.subst_ren_ren hinv.left]

/-- The values the holes stand for, re-indexed through the renamed holes. -/
def tvRen (ρ σ : Ren S α) (tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ) :
    ∀ τ : S.Srt, Term S α τ → Val S α ι τ :=
  fun τ m => Val.isubst (diag ρ.toSubst) (tv τ (m.subst σ.toSubst))

theorem tvRen_ren (hinv : RenInv ρ σ) (tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ)
    {τ : S.Srt} (m : Hole S α τ) :
    tvRen ρ σ tv τ (holeRen ρ τ m) = Val.isubst (diag ρ.toSubst) (tv τ m) := by
  change Val.isubst (diag ρ.toSubst) (tv τ ((m.subst ρ.toSubst).subst σ.toSubst)) = _
  rw [Term.subst_ren_ren hinv.left]

/-- **The unification problem a renamed `Context` step poses is the renamed problem** — the list
bookkeeping `Mgu.ren` has to be read through: the renamed decomposition's `lᵢ` are the renamed ones
(`Decomp.ren_ls`) and the re-indexed `tv` gives the renamed value there (`tvRen_ren`). -/
theorem eqs_ren_of_decomp [Kinds S] [DecidableEq (Sigma α)] (hinv : RenInv ρ σ) {τ₀ : S.Srt}
    {l : Term S α τ₀} (d : Decomp l)
    (tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ) (i : ι) :
    ((d.ren hinv).ls.map fun q => (⟨q.1, tvRen ρ σ tv q.1 q.2 i, q.2⟩ : Rule S α))
      = (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α)).map (substEqn ρ.toSubst) := by
  rw [Decomp.ren_ls, List.map_map, List.map_map]
  refine List.map_congr_left fun q _ => ?_
  have h1 : tvRen ρ σ tv q.1 (holeRen ρ q.1 q.2) i = (tv q.1 q.2 i).subst ρ.toSubst := by
    rw [tvRen_ren hinv, isubst_diag_apply]
  change (⟨q.1, tvRen ρ σ tv q.1 (holeRen ρ q.1 q.2) i, holeRen ρ q.1 q.2⟩ : Rule S α)
    = ⟨q.1, (tv q.1 q.2 i).subst ρ.toSubst, (q.2).subst ρ.toSubst⟩
  rw [h1]
  rfl

/-- **The same with the hole's term on the left**, which is the orientation §2.2's algorithm has to
read the problem at for its answer to be the oriented unifier. -/
theorem eqs_ren_of_decomp' [Kinds S] [DecidableEq (Sigma α)] (hinv : RenInv ρ σ) {τ₀ : S.Srt}
    {l : Term S α τ₀} (d : Decomp l)
    (tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ) (i : ι) :
    ((d.ren hinv).ls.map fun q => (⟨q.1, q.2, tvRen ρ σ tv q.1 q.2 i⟩ : Rule S α))
      = (d.ls.map fun q => (⟨q.1, q.2, tv q.1 q.2 i⟩ : Rule S α)).map (substEqn ρ.toSubst) := by
  rw [Decomp.ren_ls, List.map_map, List.map_map]
  refine List.map_congr_left fun q _ => ?_
  have h1 : tvRen ρ σ tv q.1 (holeRen ρ q.1 q.2) i = (tv q.1 q.2 i).subst ρ.toSubst := by
    rw [tvRen_ren hinv, isubst_diag_apply]
  change (⟨q.1, holeRen ρ q.1 q.2, tvRen ρ σ tv q.1 (holeRen ρ q.1 q.2) i⟩ : Rule S α)
    = ⟨q.1, (q.2).subst ρ.toSubst, (tv q.1 q.2 i).subst ρ.toSubst⟩
  rw [h1]
  rfl

/-- **Reading a renamed context under the re-indexed recipes is reading it and then renaming** —
the commutation both `Context` rules' recipes need. -/
theorem subst_rcpRen (hinv : RenInv ρ σ) (rcp : Subst S (Hole S α) α) {τ : S.Srt}
    (D : Term S (Hole S α) τ) :
    (D.subst (holeRen ρ).toSubst).subst (rcpRen ρ σ rcp) = (D.subst rcp).subst ρ.toSubst := by
  rw [Term.subst_subst, Term.subst_subst]
  refine congrArg (fun θ : Subst S (Hole S α) α => D.subst θ) ?_
  funext υ m
  change rcpRen ρ σ rcp υ (holeRen ρ υ m) = (rcp υ m).subst ρ.toSubst
  exact rcpRen_ren hinv rcp m

end BlockRen

section BlockDec

variable [Kinds S] [DecidableEq (Sigma α)] {ρ σ : Ren S α}

/-- **The constraints the rule invents rename.** -/
theorem Decomp.constraints_ren (hinv : RenInv ρ σ) {τ₀ : S.Srt} {l : Term S α τ₀}
    (d : Decomp l) (Ys : (q : Sigma (Hole S α)) → α q.1) :
    xRen ρ (d.constraints (ι := ι) Ys) = (d.ren hinv).constraints (ysRen ρ σ Ys) := by
  have hl : xRen ρ (d.constraints (ι := ι) Ys)
      = d.ys.map fun q => XItem.ren ρ (XItem.ded (Ys q) (fun _ : ι => q.2)) := xRen_map ρ _ _
  have hr : (d.ren hinv).constraints (ι := ι) (ysRen ρ σ Ys)
      = d.ys.map fun q => XItem.ded (ysRen ρ σ Ys ⟨q.1, holeRen ρ q.1 q.2⟩)
          (fun _ : ι => holeRen ρ q.1 q.2) := List.map_map ..
  rw [hl, hr]
  exact List.map_congr_left fun q _ => by rw [ysRen_ren hinv]; rfl

/-- **And so do its normalisation conditions.** -/
theorem Decomp.norms_ren (hinv : RenInv ρ σ) {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l) :
    xRen ρ (d.norms (ι := ι)) = (d.ren hinv).norms := by
  have hl : xRen ρ (d.norms (ι := ι))
      = d.ls.map fun q => XItem.ren ρ (XItem.norm (fun _ : ι => q.2)) := xRen_map ρ _ _
  have hr : (d.ren hinv).norms (ι := ι)
      = d.ls.map fun q => XItem.norm (fun _ : ι => holeRen ρ q.1 q.2) := List.map_map ..
  rw [hl, hr]
  rfl

/-- **And the variables the equation binds.** -/
theorem Decomp.binders_ren (hinv : RenInv ρ σ) {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    (Ys : (q : Sigma (Hole S α)) → α q.1) :
    (d.binders Ys).map (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α))
      = (d.ren hinv).binders (ysRen ρ σ Ys) := by
  have hl : (d.binders Ys).map (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α))
      = d.zs.map fun q => (⟨q.1, ρ q.1 (Ys q)⟩ : Sigma α) := List.map_map ..
  have hr : (d.ren hinv).binders (ysRen ρ σ Ys)
      = d.zs.map fun q => (⟨q.1, ysRen ρ σ Ys ⟨q.1, holeRen ρ q.1 q.2⟩⟩ : Sigma α) :=
    List.map_map ..
  rw [hl, hr]
  exact List.map_congr_left fun q _ => by rw [ysRen_ren hinv]

/-- **So the block `Context-1` inserts renames.** -/
theorem Decomp.block₁_ren (hinv : RenInv ρ σ) {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    (Ys : (q : Sigma (Hole S α)) → α q.1) (rcp rcp' : Subst S (Hole S α) α)
    (r : Term S α τ₀) :
    xRen ρ (d.block₁ (ι := ι) Ys rcp rcp' r)
      = (d.ren hinv).block₁ (ysRen ρ σ Ys) (rcpRen ρ σ rcp) (rcpRen ρ σ rcp')
          (r.subst ρ.toSubst) := by
  have hl : d.block₁ (ι := ι) Ys rcp rcp' r
      = d.constraints Ys ++ d.norms ++
        [XItem.know (d.ctx.subst rcp') (fun _ : ι => r),
          XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')] := rfl
  have hr : (d.ren hinv).block₁ (ι := ι) (ysRen ρ σ Ys) (rcpRen ρ σ rcp) (rcpRen ρ σ rcp')
        (r.subst ρ.toSubst)
      = (d.ren hinv).constraints (ysRen ρ σ Ys) ++ (d.ren hinv).norms ++
        [XItem.know ((d.ren hinv).ctx.subst (rcpRen ρ σ rcp'))
            (fun _ : ι => r.subst ρ.toSubst),
          XItem.eqn ((d.ren hinv).binders (ysRen ρ σ Ys))
            ((d.ren hinv).ctx.subst (rcpRen ρ σ rcp))
            ((d.ren hinv).ctx.subst (rcpRen ρ σ rcp'))] := rfl
  rw [hl, hr, xRen_append, xRen_append, xRen_cons, xRen_cons, xRen_nil,
    d.constraints_ren hinv Ys, d.norms_ren hinv, ← d.binders_ren hinv Ys]
  simp only [XItem.ren, Decomp.ren_ctx, subst_rcpRen hinv]
  rfl

/-- **A `Context-2` block replays under a renaming that fixes the rule's own variables**: only the
family of fresh variables the block binds moves, and the recipes follow it. This is the computation
the cover's class argument comes down to, as `xSubstSo_ren` was at `Imitate`. -/
theorem block₂_ren_of_fix {ρ : Ren S α} {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {Ys Ys' : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α}
    (ctx' : Term S (Hole S α) τ₀) (hvars' : ∀ q : Sigma (Hole S α), HoleIn q ctx' → q ∈ d.pars)
    (hYs : ∀ q ∈ d.ys ++ d.zs, ρ q.1 (Ys q) = Ys' q)
    (hholes : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, ρ p.1 p.2 = p.2)
    (hrcp : ∀ q ∈ d.pars, (rcp q.1 q.2).subst ρ.toSubst = rcp' q.1 q.2) :
    xRen ρ (d.block₂ (ι := ι) Ys rcp ctx') = d.block₂ Ys' rcp' ctx' := by
  have hhole : ∀ q ∈ d.pars, Val.isubst (diag ρ.toSubst) (fun _ : ι => q.2) =
      (fun _ : ι => q.2) := by
    intro q hq
    exact Val.isubst_ren_eq_self fun p hp => by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
      exact hholes q hq p (Finset.mem_coe.mp hj)
  have hctxsub : ∀ c : Term S (Hole S α) τ₀, (∀ q : Sigma (Hole S α), HoleIn q c → q ∈ d.pars) →
      (c.subst rcp).subst ρ.toSubst = c.subst rcp' := by
    intro c hc
    rw [Term.subst_subst]
    exact Term.subst_congr_holes (allHoles_iff.mpr fun q hq => hrcp q (hc q hq))
  rw [Decomp.block₂, Decomp.block₂, xRen_append, xRen_append]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_
  · rw [Decomp.constraints, Decomp.constraints, xRen, List.map_map]
    refine List.map_congr_left fun q hq => ?_
    rw [Function.comp_apply, XItem.ren, hYs q (List.mem_append_left _ hq),
      hhole q (List.mem_append_left _ (List.mem_append_right _ hq))]
  · change xRen ρ (d.ls.map fun q => XItem.norm (ι := ι) fun _ => q.2)
      = d.ls.map fun q => XItem.norm (ι := ι) fun _ => q.2
    rw [xRen, List.map_map]
    refine List.map_congr_left fun q hq => ?_
    rw [Function.comp_apply, XItem.ren,
      hhole q (List.mem_append_left _ (List.mem_append_left _ hq))]
  · rw [xRen, List.map_cons, List.map_nil, XItem.ren, Decomp.binders, Decomp.binders,
      List.map_map, hctxsub d.ctx fun q hq => d.mem_pars_of_holeIn hq, hctxsub ctx' hvars']
    refine congrArg (fun Zs => [XItem.eqn (ι := ι) Zs (d.ctx.subst rcp') (ctx'.subst rcp')]) ?_
    refine List.map_congr_left fun q hq => ?_
    rw [Function.comp_apply, hYs q (List.mem_append_right _ hq)]

/-- **And a `Context-1` block replays the same way.** It carries two recipes instead of one — the
offered `M` and the closed `M'` the rule it adds derives the right-hand side with — and the
right-hand side itself, which the renaming leaves alone because it is the rule's own. -/
theorem block₁_ren_of_fix {ρ : Ren S α} {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {Ys Ys' : (q : Sigma (Hole S α)) → α q.1}
    {rcp₁ rcp₂ rcp₁' rcp₂' : Subst S (Hole S α) α} {r : Term S α τ₀}
    (hYs : ∀ q ∈ d.ys ++ d.zs, ρ q.1 (Ys q) = Ys' q)
    (hholes : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, ρ p.1 p.2 = p.2)
    (hrvars : ∀ p ∈ r.varFinset, ρ p.1 p.2 = p.2)
    (hrcp₁ : ∀ q ∈ d.pars, (rcp₁ q.1 q.2).subst ρ.toSubst = rcp₁' q.1 q.2)
    (hrcp₂ : ∀ q ∈ d.pars, (rcp₂ q.1 q.2).subst ρ.toSubst = rcp₂' q.1 q.2) :
    xRen ρ (d.block₁ (ι := ι) Ys rcp₁ rcp₂ r) = d.block₁ Ys' rcp₁' rcp₂' r := by
  have hhole : ∀ q ∈ d.pars, Val.isubst (diag ρ.toSubst) (fun _ : ι => q.2) =
      (fun _ : ι => q.2) := by
    intro q hq
    exact Val.isubst_ren_eq_self fun p hp => by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
      exact hholes q hq p (Finset.mem_coe.mp hj)
  have hctx : ∀ rcpa rcpb : Subst S (Hole S α) α,
      (∀ q ∈ d.pars, (rcpa q.1 q.2).subst ρ.toSubst = rcpb q.1 q.2) →
      (d.ctx.subst rcpa).subst ρ.toSubst = d.ctx.subst rcpb := by
    intro rcpa rcpb h
    rw [Term.subst_subst]
    exact Term.subst_congr_holes (allHoles_iff.mpr fun q hq => h q (d.mem_pars_of_holeIn hq))
  have hrval : Val.isubst (diag ρ.toSubst) (fun _ : ι => r) = (fun _ : ι => r) :=
    Val.isubst_ren_eq_self fun p hp => by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
      exact hrvars p (Finset.mem_coe.mp hj)
  rw [Decomp.block₁, Decomp.block₁, xRen_append, xRen_append]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_
  · rw [Decomp.constraints, Decomp.constraints, xRen, List.map_map]
    refine List.map_congr_left fun q hq => ?_
    rw [Function.comp_apply, XItem.ren, hYs q (List.mem_append_left _ hq),
      hhole q (List.mem_append_left _ (List.mem_append_right _ hq))]
  · change xRen ρ (d.ls.map fun q => XItem.norm (ι := ι) fun _ => q.2)
      = d.ls.map fun q => XItem.norm (ι := ι) fun _ => q.2
    rw [xRen, List.map_map]
    refine List.map_congr_left fun q hq => ?_
    rw [Function.comp_apply, XItem.ren,
      hhole q (List.mem_append_left _ (List.mem_append_left _ hq))]
  · rw [xRen, List.map_cons, List.map_cons, List.map_nil, XItem.ren, XItem.ren,
      Decomp.binders, Decomp.binders, List.map_map, hctx rcp₁ rcp₁' hrcp₁,
      hctx rcp₂ rcp₂' hrcp₂, hrval]
    refine congrArg (fun Zs => [XItem.know (ι := ι) (d.ctx.subst rcp₂') (fun _ => r),
      XItem.eqn Zs (d.ctx.subst rcp₁') (d.ctx.subst rcp₂')]) ?_
    refine List.map_congr_left fun q hq => ?_
    rw [Function.comp_apply, hYs q (List.mem_append_right _ hq)]

/-- **And so does `Context-2`'s.** -/
theorem Decomp.block₂_ren (hinv : RenInv ρ σ) {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    (Ys : (q : Sigma (Hole S α)) → α q.1) (rcp : Subst S (Hole S α) α)
    (ctx' : Term S (Hole S α) τ₀) :
    xRen ρ (d.block₂ (ι := ι) Ys rcp ctx')
      = (d.ren hinv).block₂ (ysRen ρ σ Ys) (rcpRen ρ σ rcp)
          (ctx'.subst (holeRen ρ).toSubst) := by
  have hl : d.block₂ (ι := ι) Ys rcp ctx'
      = d.constraints Ys ++ d.norms ++
        [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (ctx'.subst rcp)] := rfl
  have hr : (d.ren hinv).block₂ (ι := ι) (ysRen ρ σ Ys) (rcpRen ρ σ rcp)
        (ctx'.subst (holeRen ρ).toSubst)
      = (d.ren hinv).constraints (ysRen ρ σ Ys) ++ (d.ren hinv).norms ++
        [XItem.eqn ((d.ren hinv).binders (ysRen ρ σ Ys))
            ((d.ren hinv).ctx.subst (rcpRen ρ σ rcp))
            ((ctx'.subst (holeRen ρ).toSubst).subst (rcpRen ρ σ rcp))] := rfl
  rw [hl, hr, xRen_append, xRen_append, xRen_cons, xRen_nil,
    d.constraints_ren hinv Ys, d.norms_ren hinv, ← d.binders_ren hinv Ys]
  simp only [XItem.ren, Decomp.ren_ctx, subst_rcpRen hinv]

end BlockDec

/-! ### The premises both `Context` rules share

Eleven of the two rules' premises are word for word the same, and so are their replays: each is
the reading of one of `d`'s three hole lists through `Decomp.ren`, with `rcpRen`, `ysRen` and
`tvRen` at the holes. They are proved once here. What is left to the rules themselves is the block
they insert — `Decomp.block₁_ren` against `Decomp.block₂_ren` — and, for `Context-1`, the four
premises about the second recipe `M'` and the closing substitution `zc`.
-/

section CtxPremPlain

variable {ρ σ : Ren S α} {μ : Subst S α α} {xs : List (Sigma α)}

/-- **The unifier's support renames** — the premise every unifying rule carries. -/
theorem rcRen_eq_var_of_not_mem_map (hinv : RenInv ρ σ)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2) :
    ∀ p : Sigma α, p ∉ xs.map (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) →
      rcRen ρ σ μ p.1 p.2 = Term.var p.2 := by
  intro p hp
  have hq : (⟨p.1, σ p.1 p.2⟩ : Sigma α) ∉ xs := fun hc =>
    hp (List.mem_map.mpr ⟨⟨p.1, σ p.1 p.2⟩, hc, by simp only [hinv.right]⟩)
  rw [rcRen, hsupp _ hq, Term.subst_var, Ren.toSubst_apply, hinv.right]

/-- **The unifier's support is fresh for the renamed system.** -/
theorem xCtxXsfresh_ren (hinv : RenInv ρ σ) (hxsfresh : ∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ Γ₂)) :
    ∀ p ∈ xs.map (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)),
      p ∉ xIntro (xRen ρ Γ₁ ++ xRen ρ Γ₂) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  rw [← xRen_append]
  exact not_mem_xIntro_ren hinv (hxsfresh q hq)

end CtxPremPlain

section CtxPremDec

variable [DecidableEq (Sigma α)] {ρ σ : Ren S α} {Γ₁ Γ₂ : XSystem S α ι}
  {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {μ : Subst S α α} {xs : List (Sigma α)}

/-- **The variables a hole contributes rename** — what `hxs` and `hμvars` read. -/
theorem mem_vars_tvRen (hinv : RenInv ρ σ) (q : Sigma (Hole S α)) {p : Sigma α}
    (hp : p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset) :
    (⟨p.1, ρ p.1 p.2⟩ : Sigma α) ∈ Val.vars (tvRen ρ σ tv q.1 (holeRen ρ q.1 q.2))
      ∪ ↑((holeRen ρ q.1 q.2).varFinset) := by
  rw [tvRen_ren hinv, Val.vars_ren, holeRen, Term.varFinset_ren, ← Set.image_union]
  exact Set.mem_image_of_mem _ hp

/-- A variable of the re-indexed unifier's image at a renamed variable is a renamed variable of
the unifier's image. -/
theorem exists_mem_varFinset_rcRen (hinv : RenInv ρ σ) (μ : Subst S α α) (p q : Sigma α)
    (hq : q ∈ (rcRen ρ σ μ p.1 (ρ p.1 p.2)).varFinset) :
    ∃ w : Sigma α, w ∈ (μ p.1 p.2).varFinset ∧ q = ⟨w.1, ρ w.1 w.2⟩ := by
  rw [rcRen_ren hinv.left, ← Finset.mem_coe, Term.varFinset_ren] at hq
  obtain ⟨w, hw, hwe⟩ := hq
  exact ⟨w, Finset.mem_coe.mp hw, hwe.symm⟩

/-- **And so is its image.** -/
theorem xCtxMuimg_ren (hinv : RenInv ρ σ)
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧ q ∉ xSolved (Γ₁ ++ Γ₂)) :
    ∀ p ∈ xs.map (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)),
      ∀ q ∈ (rcRen ρ σ μ p.1 p.2).varFinset,
      q ∉ xs.map (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) ∧
        q ∉ xSolved (xRen ρ Γ₁ ++ xRen ρ Γ₂) := by
  have hinj : Function.Injective (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) :=
    Ren.sigma_injective hinv.injective
  intro p hp q hq
  obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
  obtain ⟨w, hw, rfl⟩ := exists_mem_varFinset_rcRen hinv μ p₀ q hq
  obtain ⟨hwxs, hwsolved⟩ := hμimg p₀ hp₀ w hw
  refine ⟨fun hc => hwxs ?_, ?_⟩
  · obtain ⟨w', hw', hwe'⟩ := List.mem_map.mp hc
    obtain rfl : w' = w := hinj hwe'
    exact hw'
  · rw [← xRen_append]
    exact not_mem_xSolved_ren hinv hwsolved

end CtxPremDec

section CtxPremDecomp

variable [Kinds S] [DecidableEq (Sigma α)] {ρ σ : Ren S α} {Γ₁ Γ₂ : XSystem S α ι}
  {τ₀ : S.Srt} {l : Term S α τ₀} {d : Decomp l} {rcp : Subst S (Hole S α) α}
  {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {Ys : (q : Sigma (Hole S α)) → α q.1}
  {μ : Subst S α α} {xs : List (Sigma α)}

/-- **The environment rules the decomposition reuses rename.** -/
theorem xCtxRules_ren (hinv : RenInv ρ σ)
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2)) :
    ∀ q ∈ (d.ren hinv).ls,
      XRule (xRen ρ Γ₁ ++ xRen ρ Γ₂) (rcpRen ρ σ rcp q.1 q.2) (tvRen ρ σ tv q.1 q.2) := by
  intro q hq
  rw [Decomp.ren_ls] at hq
  obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
  rw [rcpRen_ren hinv, tvRen_ren hinv, ← xRen_append]
  exact xRule_ren ρ (hrules q₀ hq₀)

/-- **And the fresh recipes the rule puts at the remaining holes.** -/
theorem xCtxFresh_ren (hinv : RenInv ρ σ)
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = Term.var (Ys q)) :
    ∀ q ∈ (d.ren hinv).ys ++ (d.ren hinv).zs,
      rcpRen ρ σ rcp q.1 q.2 = Term.var (ysRen ρ σ Ys q) := by
  intro q hq
  rw [Decomp.ren_ys, Decomp.ren_zs, ← List.map_append] at hq
  obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
  rw [rcpRen_ren hinv, ysRen_ren hinv, hfresh q₀ hq₀, Term.subst_var, Ren.toSubst_apply]

/-- **The unifier's equations rename.** -/
theorem xCtxUnif_ren (hinv : RenInv ρ σ)
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2)) :
    ∀ q ∈ (d.ren hinv).ls, Val.isubst (diag (rcRen ρ σ μ)) (tvRen ρ σ tv q.1 q.2)
      = Val.isubst (diag (rcRen ρ σ μ)) (fun _ => q.2) := by
  intro q hq
  rw [Decomp.ren_ls] at hq
  obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
  rw [tvRen_ren hinv, isubst_lvRen_fo hinv.left, hunif q₀ hq₀]
  change _ = Val.isubst (diag (rcRen ρ σ μ)) (Val.isubst (diag ρ.toSubst) (fun _ => q₀.2))
  rw [isubst_lvRen_fo hinv.left]

/-- **Where the unifier's support lives renames.** -/
theorem xCtxXs_ren (hinv : RenInv ρ σ)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset) :
    ∀ p ∈ xs.map (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)),
      ∃ q ∈ (d.ren hinv).ls, p ∈ Val.vars (tvRen ρ σ tv q.1 q.2) ∪ ↑(q.2).varFinset := by
  intro p hp
  obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
  obtain ⟨q₀, hq₀, hmem⟩ := hxs p₀ hp₀
  exact ⟨⟨q₀.1, holeRen ρ q₀.1 q₀.2⟩, by rw [Decomp.ren_ls]; exact List.mem_map_of_mem hq₀,
    mem_vars_tvRen hinv q₀ hmem⟩

/-- **The legality of the recipes it reuses renames.** -/
theorem xCtxLeg_ren (hinv : RenInv ρ σ) (hleg : ∀ q ∈ d.ls, XRecipeOpen Γ₁ (rcp q.1 q.2)) :
    ∀ q ∈ (d.ren hinv).ls, XRecipeOpen (xRen ρ Γ₁) (rcpRen ρ σ rcp q.1 q.2) := by
  intro q hq
  rw [Decomp.ren_ls] at hq
  obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
  rw [rcpRen_ren hinv]
  exact xRecipeOpen_ren (hleg q₀ hq₀)

/-- **And the coverage of their values.** -/
theorem xCtxCovls_ren (hinv : RenInv ρ σ)
    (hcovls : ∀ q ∈ d.ls, Val.vars (tv q.1 q.2) ⊆ xCovered Γ₁) :
    ∀ q ∈ (d.ren hinv).ls, Val.vars (tvRen ρ σ tv q.1 q.2) ⊆ xCovered (xRen ρ Γ₁) := by
  intro q hq
  rw [Decomp.ren_ls] at hq
  obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
  rw [tvRen_ren hinv, Val.vars_ren, xCovered_xRen]
  exact Set.image_mono (hcovls q₀ hq₀)

/-- **The fresh variables stay fresh**, for the system, for the unifier's support and for the
holes — the three-way freshness §4.3.5 needs. -/
theorem xCtxYnew_ren (hinv : RenInv ρ σ)
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
      xVars (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs} ∪ ⋃ q' ∈ d.pars, ↑(q'.2).varFinset) :
    ∀ q ∈ (d.ren hinv).ys ++ (d.ren hinv).zs, (⟨q.1, ysRen ρ σ Ys q⟩ : Sigma α) ∉
      xVars (xRen ρ Γ₁ ++ xRen ρ Γ₂)
        ∪ {p : Sigma α | p ∈ xs.map (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α))}
        ∪ ⋃ q' ∈ (d.ren hinv).pars, ↑(q'.2).varFinset := by
  have hinj : Function.Injective (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) :=
    Ren.sigma_injective hinv.injective
  intro q hq
  rw [Decomp.ren_ys, Decomp.ren_zs, ← List.map_append] at hq
  obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
  rw [ysRen_ren hinv]
  intro hc
  refine hYnew q₀ hq₀ ?_
  rcases hc with hc | hc
  · rcases hc with hc | hc
    · refine Or.inl (Or.inl ?_)
      rw [← xRen_append, xVars_xRen] at hc
      obtain ⟨w, hw, hwe⟩ := hc
      obtain rfl : w = ⟨q₀.1, Ys q₀⟩ := hinj hwe
      exact hw
    · refine Or.inl (Or.inr ?_)
      obtain ⟨w, hw, hwe⟩ := List.mem_map.mp hc
      obtain rfl : w = ⟨q₀.1, Ys q₀⟩ := hinj hwe
      exact hw
  · refine Or.inr ?_
    rw [Set.mem_iUnion₂] at hc
    obtain ⟨q', hq', hmem⟩ := hc
    obtain ⟨q₀', hq₀', rfl⟩ := Decomp.exists_mem_pars_of_ren hinv hq'
    rw [Set.mem_iUnion₂]
    refine ⟨q₀', hq₀', ?_⟩
    have hmem' : (⟨q₀.1, ρ q₀.1 (Ys q₀)⟩ : Sigma α)
        ∈ (↑((q₀'.2).subst ρ.toSubst).varFinset : Set (Sigma α)) := hmem
    rw [Term.varFinset_ren] at hmem'
    obtain ⟨w, hw, hwe⟩ := hmem'
    obtain rfl : w = ⟨q₀.1, Ys q₀⟩ := hinj hwe
    exact hw

/-- **And distinct.** -/
theorem xCtxYinj_ren (hinv : RenInv ρ σ)
    (hYinj : ∀ q ∈ d.ys ++ d.zs, ∀ q' ∈ d.ys ++ d.zs,
      (⟨q.1, Ys q⟩ : Sigma α) = ⟨q'.1, Ys q'⟩ → q = q') :
    ∀ q ∈ (d.ren hinv).ys ++ (d.ren hinv).zs, ∀ q' ∈ (d.ren hinv).ys ++ (d.ren hinv).zs,
      (⟨q.1, ysRen ρ σ Ys q⟩ : Sigma α) = ⟨q'.1, ysRen ρ σ Ys q'⟩ → q = q' := by
  intro q hq q' hq' hc
  rw [Decomp.ren_ys, Decomp.ren_zs, ← List.map_append] at hq hq'
  obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
  obtain ⟨q₀', hq₀', rfl⟩ := List.mem_map.mp hq'
  rw [ysRen_ren hinv, ysRen_ren hinv] at hc
  obtain rfl : q₀ = q₀' := hYinj q₀ hq₀ q₀' hq₀' (Ren.sigma_injective hinv.injective hc)
  rfl

/-- **The holes' own variables are unsolved for the renamed system.** -/
theorem xCtxQfo_ren (hinv : RenInv ρ σ)
    (hqfo : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xSolved (Γ₁ ++ Γ₂)) :
    ∀ q ∈ (d.ren hinv).pars, ∀ p ∈ (q.2).varFinset,
      p ∉ xSolved (xRen ρ Γ₁ ++ xRen ρ Γ₂) := by
  intro q hq p hp
  obtain ⟨q₀, hq₀, rfl⟩ := Decomp.exists_mem_pars_of_ren hinv hq
  rw [holeRen, Term.varFinset_ren', Finset.mem_image] at hp
  obtain ⟨w, hw, rfl⟩ := hp
  rw [← xRen_append]
  exact not_mem_xSolved_ren hinv (hqfo q₀ hq₀ w hw)

/-- **And fresh for it**, which is §4.1's renaming convention read at the holes. -/
theorem xCtxQfresh_ren (hinv : RenInv ρ σ)
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂)) :
    ∀ q ∈ (d.ren hinv).pars, ∀ p ∈ (q.2).varFinset,
      p ∉ xVars (xRen ρ Γ₁ ++ xRen ρ Γ₂) := by
  intro q hq p hp
  obtain ⟨q₀, hq₀, rfl⟩ := Decomp.exists_mem_pars_of_ren hinv hq
  rw [holeRen, Term.varFinset_ren', Finset.mem_image] at hp
  obtain ⟨w, hw, rfl⟩ := hp
  rw [← xRen_append]
  exact not_mem_xVars_ren hinv (hqfresh q₀ hq₀ w hw)

/-- **And the unifier creates no variables outside them.** -/
theorem xCtxMuvars_ren (hinv : RenInv ρ σ)
    (hμvars : ∀ p ∈ xs, ∀ w ∈ (μ p.1 p.2).varFinset,
      ∃ q ∈ d.ls, w ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset) :
    ∀ p ∈ xs.map (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)),
      ∀ w ∈ (rcRen ρ σ μ p.1 p.2).varFinset,
      ∃ q ∈ (d.ren hinv).ls, w ∈ Val.vars (tvRen ρ σ tv q.1 q.2) ∪ ↑(q.2).varFinset := by
  intro p hp w hw
  obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
  obtain ⟨w₀, hw₀, rfl⟩ := exists_mem_varFinset_rcRen hinv μ p₀ w hw
  obtain ⟨q₀, hq₀, hmem⟩ := hμvars p₀ hp₀ w₀ hw₀
  exact ⟨⟨q₀.1, holeRen ρ q₀.1 q₀.2⟩, by rw [Decomp.ren_ls]; exact List.mem_map_of_mem hq₀,
    mem_vars_tvRen hinv q₀ hmem⟩

/-- **And the convention the step records of its unifier replays**: a common matcher for the renamed
problem is the old one conjugated, and the renamed unifier fixes a variable of the renamed system
exactly when the old one fixes the variable it renames. -/
theorem xCtxMufix_ren (hinv : RenInv ρ σ) {Γ₁ Γ₂ : XSystem S α ι}
    (hμfix : ∀ i : ι, (∃ ν : Subst S α α, ∀ q ∈ d.ls, (q.2).subst ν = tv q.1 q.2 i) →
      ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2) :
    ∀ i : ι, (∃ ν : Subst S α α, ∀ q ∈ (d.ren hinv).ls,
        (q.2).subst ν = tvRen ρ σ tv q.1 q.2 i) →
      ∀ p ∈ xVars (xRen ρ Γ₁ ++ xRen ρ Γ₂), rcRen ρ σ μ p.1 p.2 = Term.var p.2 := by
  intro i hcm p hp
  have hcm₀ : ∃ ν : Subst S α α, ∀ q ∈ d.ls, (q.2).subst ν = tv q.1 q.2 i := by
    obtain ⟨ν, hν⟩ := hcm
    refine ⟨fun υ y => (ν υ (ρ υ y)).subst σ.toSubst, fun q hq => ?_⟩
    have h := hν ⟨q.1, holeRen ρ q.1 q.2⟩ (by rw [Decomp.ren_ls]; exact List.mem_map_of_mem hq)
    dsimp only at h
    rw [tvRen_ren hinv, isubst_diag_apply, holeRen] at h
    rw [subst_comp_ren_inv ν (q.2), h, Term.subst_ren_ren hinv.left]
  by_contra hc
  rw [← xRen_append, xVars_xRen] at hp
  obtain ⟨p₀, hp₀, rfl⟩ := hp
  have h1 := rcRen_ne_var hinv hc
  rw [hinv.left] at h1
  exact h1 (hμfix i hcm₀ p₀ hp₀)

end CtxPremDecomp

/-! ## The rules replay under a renaming

`prop:syst_equiv_sub` (6) is the thesis' "si `Σ' ⟹ Σ₁'` par une règle **R**, alors il existe `Σ₁`
tel que `Σ₁ ≥ Σ₁'` et `Σ ⟹ Σ₁` par la même règle". With the layer above, each rule is a matter of
renaming its own constructor's data: the premises rename by the readings, the output by the three
substitution commutations. `Fail` does not appear — it produces `none`, so it is never a step of a
derivation.
-/

section Rules

variable [Kinds S] [DecidableEq (Sigma α)] {ρ σ : Ren S α}

/-- **`Coalesce` replays.** Two constraints on the same value stay two constraints on the same
value, the recipe it resolves to renames with it, and the one-point substitution it records goes to
the one-point substitution at the renamed variable (`rcRen_oneSubst`). -/
theorem xStep_coalesce_ren (hinv : RenInv ρ σ) {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt}
    {X₁ X₂ : α τ} {t : Val S α ι τ} (hne : (⟨τ, X₁⟩ : Sigma α) ≠ ⟨τ, X₂⟩) :
    XStep (xRen ρ (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)))
      (some (xRen ρ (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))))) := by
  rw [← xSubstSo_ren hinv.left, rcRen_oneSubst hinv]
  simp only [xRen_append, xRen_cons, XItem.ren, Term.subst_var, Ren.toSubst_apply]
  exact XStep.coalesce (Ren.sigma_ne hinv.injective hne)

/-- **`Imitate` replays.** The fresh variables it invents go to their renamings, which are fresh
for the renamed system because `var(Σ)` renames (`xVars_xRen`) and pairwise distinct because the
renaming is injective. -/
theorem xStep_imitate_ren (hinv : RenInv ρ σ) {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ}
    {f : S.Op} (hf : S.resSort f = τ) (hpub : Kinds.Pub f)
    (Xs : (i : Fin (S.arity f)) → α (S.argSort f i))
    (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i))
    (hXs : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉
      xVars (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hXsnd : ∀ i j, (⟨S.argSort f i, Xs i⟩ : Sigma α) = ⟨S.argSort f j, Xs j⟩ → i = j) :
    XStep (xRen ρ (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
      (some (xRen ρ (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)))) := by
  rw [← xSubstSo_ren hinv.left, rcRen_oneSubst hinv]
  simp only [xRen_append, xRen_cons, xRen_ofFn, XItem.ren, Term.subst_app, Term.subst_var,
    Ren.toSubst_apply, isubst_diag_app]
  refine XStep.imitate hf hpub (fun i => ρ _ (Xs i))
    (fun i => Val.isubst (diag ρ.toSubst) (ts i)) (fun i hc => ?_) (fun i j hc => ?_)
  · have hfresh := not_mem_xVars_ren hinv (hXs i)
    simp only [xRen_append, xRen_cons, XItem.ren, isubst_diag_app] at hfresh
    exact hfresh hc
  · exact hXsnd i j (Ren.sigma_injective hinv.injective (by simpa using hc))

/-- **`Project` replays.** Twelve premises, and each one is a lemma of the layer: the rule of the
frame by `xRule_ren`, its legality by `xRecipeOpen_ren`, the occurs-check and the support
conditions by the injectivity of the renaming, the coverage and freshness conditions by
`xCovered_xRen`, `xIntro_xRen` and `xSolved_xRen`, the unifier's equation by `isubst_lvRen_fo`, and
its well-formedness by `foOk_ren`. The output is the three substitution commutations and
`xRecordsFo_ren`. -/
theorem xStep_project_ren (hinv : RenInv ρ σ) {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ}
    {t : Val S α ι τ} {M : Term S α τ} {f : S.Op} (hf : S.resSort f = τ)
    (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)) {μ : Subst S α α}
    {xs : List (Sigma α)}
    (hrule : XRule (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) M t)
    (hleg : XRecipeOpen Γ₁ M) (hX : (⟨τ, X⟩ : Sigma α) ∉ M.varFinset)
    (hcovt : Val.vars t ⊆ xCovered Γ₁)
    (hunif : Val.isubst (diag μ) t
      = Val.isubst (diag μ) (fun j => Term.app f hf fun i => ts i j))
    (hμ : FoOk μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ Val.vars t ∪ Val.vars (fun j => Term.app f hf fun i => ts i j))
    (hxsnd : xs.Nodup)
    (hxsfresh : ∀ p ∈ xs,
      p ∉ xIntro (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧
      q ∉ xSolved (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ Val.vars t ∪ Val.vars (fun j => Term.app f hf fun i => ts i j : Val S α ι τ))
    (hmgu : ∀ i : ι, Mgu μ [(⟨τ, t i, Term.app f hf fun k => ts k i⟩ : Rule S α)]) :
    XStep (xRen ρ (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
      (some (xRen ρ (xSubstFo μ (xSubstSo (oneSubst X M)
        (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++ xRecordsFo xs μ))) := by
  -- the renamed data
  set img : Sigma α → Sigma α := fun p => (⟨p.1, ρ p.1 p.2⟩ : Sigma α) with himg
  have hinj : Function.Injective img := Ren.sigma_injective hinv.injective
  -- the renamed premises, each from its lemma of the layer
  have hrule' := xRule_ren ρ hrule
  have hμ' := foOk_ren hinv.left hμ
  have hcovt' : Val.vars (Val.isubst (diag ρ.toSubst) t) ⊆ xCovered (xRen ρ Γ₁) := by
    rw [Val.vars_ren, xCovered_xRen]
    exact Set.image_mono hcovt
  have hX' : (⟨τ, ρ τ X⟩ : Sigma α) ∉ (M.subst ρ.toSubst).varFinset := by
    intro hc
    rw [← Finset.mem_coe, Term.varFinset_ren] at hc
    obtain ⟨q, hq, hqe⟩ := hc
    exact hX (by
      obtain rfl : q = ⟨τ, X⟩ := hinj hqe
      exact Finset.mem_coe.mp hq)
  have hunif' : Val.isubst (diag (rcRen ρ σ μ)) (Val.isubst (diag ρ.toSubst) t)
      = Val.isubst (diag (rcRen ρ σ μ))
        (Val.isubst (diag ρ.toSubst) (fun j => Term.app f hf fun i => ts i j)) := by
    rw [isubst_lvRen_fo hinv.left, isubst_lvRen_fo hinv.left, hunif]
  have hsupp' : ∀ p : Sigma α, p ∉ xs.map img → rcRen ρ σ μ p.1 p.2 = Term.var p.2 := by
    intro p hp
    have hq : (⟨p.1, σ p.1 p.2⟩ : Sigma α) ∉ xs := fun hc =>
      hp (by
        refine List.mem_map.mpr ⟨⟨p.1, σ p.1 p.2⟩, hc, ?_⟩
        simp only [himg, hinv.right])
    rw [rcRen, hsupp _ hq, Term.subst_var, Ren.toSubst_apply, hinv.right]
  have himgvars : ∀ (p : Sigma α) (q : Sigma α), q ∈ (rcRen ρ σ μ (img p).1 (img p).2).varFinset →
      ∃ r : Sigma α, r ∈ (μ p.1 p.2).varFinset ∧ q = img r := by
    intro p q hq
    rw [himg, rcRen_ren hinv.left, ← Finset.mem_coe, Term.varFinset_ren] at hq
    obtain ⟨r, hr, hre⟩ := hq
    exact ⟨r, Finset.mem_coe.mp hr, hre.symm⟩
  have hout : xRen ρ (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
        ++ xRecordsFo xs μ)
      = xSubstFo (rcRen ρ σ μ) (xSubstSo (oneSubst (ρ τ X) (M.subst ρ.toSubst))
          (xRen ρ Γ₁ ++ XItem.solSo (ρ τ X) (M.subst ρ.toSubst) :: xRen ρ Γ₂))
        ++ xRecordsFo (xs.map img) (rcRen ρ σ μ) := by
    rw [xRen_append, xRecordsFo_ren hinv, ← xSubstFo_ren hinv.left, ← xSubstSo_ren hinv.left,
      rcRen_oneSubst hinv]
    simp [xRen_append, xRen_cons, XItem.ren, himg]
  rw [hout]
  rw [← xSubstSo_ren hinv.left, rcRen_oneSubst hinv] at hμ'
  simp only [xRen_append, xRen_cons, XItem.ren] at hμ'
  simp only [xRen_append, xRen_cons, XItem.ren, isubst_diag_app] at hrule' hμ' ⊢
  refine XStep.project hf (fun i => Val.isubst (diag ρ.toSubst) (ts i)) hrule'
    (xRecipeOpen_ren hleg) hX' hcovt' ?_ hμ' hsupp' ?_ (hxsnd.map hinj) ?_ ?_ ?_ (fun i => ?_)
  case refine_6 =>
    have h := Mgu.ren (ρ := ρ) (σ := σ) hinv (hmgu i)
    simp only [List.map_cons, List.map_nil, substEqn, Rule.sort, Rule.lhs, Rule.rhs,
      Term.subst_app] at h
    simpa [isubst_diag_apply] using h
  · rw [← isubst_diag_app]
    exact hunif'
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    rw [← isubst_diag_app, Val.vars_ren, Val.vars_ren, ← Set.image_union]
    exact Set.mem_image_of_mem _ (hxs q hq)
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hfr := not_mem_xIntro_ren hinv (hxsfresh q hq)
    simp only [xRen_append, xRen_cons, XItem.ren, isubst_diag_app] at hfr
    exact hfr
  · intro p hp q hq
    obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
    obtain ⟨r, hr, rfl⟩ := himgvars p₀ q hq
    obtain ⟨hrxs, hrsolved⟩ := hμimg p₀ hp₀ r hr
    refine ⟨fun hc => hrxs ?_, ?_⟩
    · obtain ⟨r', hr', hre'⟩ := List.mem_map.mp hc
      obtain rfl : r' = r := hinj hre'
      exact hr'
    · have hso := not_mem_xSolved_ren hinv hrsolved
      simp only [xRen_append, xRen_cons, XItem.ren, isubst_diag_app] at hso
      exact hso
  · intro p hp q hq
    obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
    obtain ⟨r, hr, rfl⟩ := himgvars p₀ q hq
    rw [← isubst_diag_app, Val.vars_ren, Val.vars_ren, ← Set.image_union]
    exact Set.mem_image_of_mem _ (hμvars p₀ hp₀ r hr)

/-- **So a pre-resolution step replays**, which is `prop:syst_equiv_sub` (6) for `tab:proc_rules1`.
`Fail` is not a case: it concludes at `none`, so it cannot be a step of a derivation and `cases`
discards it. -/
theorem xStep_ren (hinv : RenInv ρ σ) {Γ Δ : XSystem S α ι} (hstep : XStep Γ (some Δ)) :
    XStep (xRen ρ Γ) (some (xRen ρ Δ)) := by
  cases hstep with
  | coalesce hne => exact xStep_coalesce_ren hinv hne
  | imitate hf hpub Xs ts hXs hXsnd => exact xStep_imitate_ren hinv hf hpub Xs ts hXs hXsnd
  | project hf ts hrule hleg hX hcovt hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars hmgu =>
    exact xStep_project_ren hinv hf ts hrule hleg hX hcovt hunif hμ hsupp hxs hxsnd hxsfresh
      hμimg hμvars hmgu

/-! ### `tab:proc_rules2`'s rules -/

variable {R : Rules S α}

/-- **`Narrowing` replays**, over a rule set closed under renaming. Its data is an elementary
replacement rather than a substitution, so the replacement renames by `ElemRepl.ren`, the narrowed
system by `xRen_narrows`, and the normalisation conditions it adds by `xNorms_ren`. Its rule comes
from `R`, so the replayed step reduces by the renamed rule: hence `hRren`, which is §4.1's renaming
convention and holds of `renClosure R`. The remaining thirteen premises are the readings, as on
`Project`.

Every premise below is stated at the *renamed* replaced term `t₀ρ = f(t₁ρ,…,tₙρ)` written as
`(f(t₁,…,tₙ))ρ`, which is the same term as `(ρ⬝e)`'s own — the equality is `rfl`, and leaving the
substitution on the outside is what lets the commutation lemmas fire. -/
theorem xMainStep_narrowing_ren (hinv : RenInv ρ σ) {R : Rules S α}
    {Γ Γ' : XSystem S α ι} {e : ElemRepl S α} {l : Term S α (S.resSort e.head)}
    {μ : Subst S α α} {xs : List (Sigma α)}
    (hR' : (⟨S.resSort e.head, l.subst ρ.toSubst, e.target.subst ρ.toSubst⟩ : Rule S α) ∈ R)
    (hl : ∀ y : α (S.resSort e.head), l ≠ .var y)
    (hrvars : e.target.varFinset ⊆ l.varFinset)
    (hunif : (Term.app e.head rfl e.args).subst μ = l.subst μ)
    (hnar : List.Forall₂ (XItem.Narrows e) Γ Γ') (hμ : FoOk μ (Γ' ++ xNorms e))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ (Term.app e.head rfl e.args).varFinset ∪ l.varFinset)
    (hnorm : ∀ (υ : S.Srt) (t : Val S α ι υ), XItem.norm t ∈ Γ → ∀ i : ι,
      (⟨S.resSort e.head, Term.app e.head rfl e.args⟩ : (τ' : S.Srt) × Term S α τ')
        ∉ (t i).subterms)
    (hxsnd : xs.Nodup) (hxsfresh : ∀ p ∈ xs, p ∉ xIntro Γ)
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧ q ∉ xSolved Γ)
    (hvfo : ∀ p ∈ (Term.app e.head rfl e.args).varFinset ∪ l.varFinset, p ∉ xSolved Γ)
    (hlfresh : ∀ p ∈ l.varFinset, p ∉ xVars Γ)
    (ht₀vars : ∀ p ∈ (Term.app e.head rfl e.args).varFinset, p ∈ xPhiVars Γ)
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ (Term.app e.head rfl e.args).varFinset ∪ l.varFinset)
    (hmgu : Mgu μ [(⟨S.resSort e.head, Term.app e.head rfl e.args, l⟩ : Rule S α)])
    (ht₀st : ∃ i : ι, (⟨S.resSort e.head, Term.app e.head rfl e.args⟩ : STerm S α) ∈ xSt Γ i) :
    XMainStep R (xRen ρ Γ) (xRen ρ (xSubstFo μ (Γ' ++ xNorms e) ++ xRecordsFo xs μ)) := by
  have hinj : Function.Injective (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) :=
    Ren.sigma_injective hinv.injective
  have himgvars : ∀ (p : Sigma α) (q : Sigma α),
      q ∈ (rcRen ρ σ μ p.1 (ρ p.1 p.2)).varFinset →
      ∃ r : Sigma α, r ∈ (μ p.1 p.2).varFinset ∧ q = ⟨r.1, ρ r.1 r.2⟩ := by
    intro p q hq
    rw [rcRen_ren hinv.left, ← Finset.mem_coe, Term.varFinset_ren] at hq
    obtain ⟨r, hr, hre⟩ := hq
    exact ⟨r, Finset.mem_coe.mp hr, hre.symm⟩
  have hunion : ((Term.app e.head rfl e.args).subst ρ.toSubst).varFinset
        ∪ (l.subst ρ.toSubst).varFinset
      = ((Term.app e.head rfl e.args).varFinset ∪ l.varFinset).image
          (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) := by
    rw [Finset.image_union, Term.varFinset_ren', Term.varFinset_ren']
  have hrvars' : (e.target.subst ρ.toSubst).varFinset ⊆ (l.subst ρ.toSubst).varFinset := by
    rw [Term.varFinset_ren', Term.varFinset_ren']
    exact Finset.image_subset_image hrvars
  have hunif' : ((Term.app e.head rfl e.args).subst ρ.toSubst).subst (rcRen ρ σ μ)
      = (l.subst ρ.toSubst).subst (rcRen ρ σ μ) := by
    rw [subst_rcRen hinv.left, subst_rcRen hinv.left, hunif]
  have hμ' := foOk_ren hinv.left hμ
  simp only [xRen_append, xNorms_ren] at hμ'
  have hsupp' : ∀ p : Sigma α,
      p ∉ xs.map (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) →
      rcRen ρ σ μ p.1 p.2 = Term.var p.2 := by
    intro p hp
    have hq : (⟨p.1, σ p.1 p.2⟩ : Sigma α) ∉ xs := fun hc =>
      hp (List.mem_map.mpr ⟨⟨p.1, σ p.1 p.2⟩, hc, by simp only [hinv.right]⟩)
    rw [rcRen, hsupp _ hq, Term.subst_var, Ren.toSubst_apply, hinv.right]
  have hxs' : ∀ p ∈ xs.map (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)),
      p ∈ ((Term.app e.head rfl e.args).subst ρ.toSubst).varFinset
        ∪ (l.subst ρ.toSubst).varFinset := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    rw [hunion]
    exact Finset.mem_image_of_mem _ (hxs q hq)
  have hnorm' : ∀ (υ : S.Srt) (t : Val S α ι υ), XItem.norm t ∈ xRen ρ Γ → ∀ i : ι,
      (⟨S.resSort e.head, (Term.app e.head rfl e.args).subst ρ.toSubst⟩ :
        (τ' : S.Srt) × Term S α τ') ∉ (t i).subterms := by
    intro υ t ht i hc
    obtain ⟨t₀, htmem, rfl⟩ := exists_norm_of_mem_xRen ht
    rw [isubst_diag_apply] at hc
    exact hnorm υ t₀ htmem i (mem_subterms_ren hinv.left hc)
  have hxsfresh' : ∀ p ∈ xs.map (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)),
      p ∉ xIntro (xRen ρ Γ) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact not_mem_xIntro_ren hinv (hxsfresh q hq)
  have hμimg' : ∀ p ∈ xs.map (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)),
      ∀ q ∈ (rcRen ρ σ μ p.1 p.2).varFinset,
      q ∉ xs.map (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) ∧
        q ∉ xSolved (xRen ρ Γ) := by
    intro p hp q hq
    obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
    obtain ⟨r, hr, rfl⟩ := himgvars p₀ q hq
    obtain ⟨hrxs, hrsolved⟩ := hμimg p₀ hp₀ r hr
    refine ⟨fun hc => hrxs ?_, not_mem_xSolved_ren hinv hrsolved⟩
    obtain ⟨r', hr', hre'⟩ := List.mem_map.mp hc
    obtain rfl : r' = r := hinj hre'
    exact hr'
  have hvfo' : ∀ p ∈ ((Term.app e.head rfl e.args).subst ρ.toSubst).varFinset
      ∪ (l.subst ρ.toSubst).varFinset, p ∉ xSolved (xRen ρ Γ) := by
    intro p hp
    rw [hunion, Finset.mem_image] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact not_mem_xSolved_ren hinv (hvfo q hq)
  have hlfresh' : ∀ p ∈ (l.subst ρ.toSubst).varFinset, p ∉ xVars (xRen ρ Γ) := by
    intro p hp
    rw [Term.varFinset_ren', Finset.mem_image] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact not_mem_xVars_ren hinv (hlfresh q hq)
  have ht₀vars' : ∀ p ∈ ((Term.app e.head rfl e.args).subst ρ.toSubst).varFinset,
      p ∈ xPhiVars (xRen ρ Γ) := by
    intro p hp
    rw [Term.varFinset_ren', Finset.mem_image] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rw [xPhiVars_xRen]
    exact Set.mem_image_of_mem _ (ht₀vars q hq)
  have hμvars' : ∀ p ∈ xs.map (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)),
      ∀ q ∈ (rcRen ρ σ μ p.1 p.2).varFinset,
      q ∈ ((Term.app e.head rfl e.args).subst ρ.toSubst).varFinset
        ∪ (l.subst ρ.toSubst).varFinset := by
    intro p hp q hq
    obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
    obtain ⟨r, hr, rfl⟩ := himgvars p₀ q hq
    rw [hunion]
    exact Finset.mem_image_of_mem _ (hμvars p₀ hp₀ r hr)
  simp only [xRen_append]
  rw [xRecordsFo_ren hinv, ← xSubstFo_ren hinv.left]
  simp only [xRen_append, xNorms_ren]
  have heapp : Term.app (e.ren ρ).head rfl (e.ren ρ).args =
      (Term.app e.head rfl e.args).subst ρ.toSubst :=
    (Term.subst_app ρ.toSubst e.head rfl e.args).symm
  exact XMainStep.narrowing (ρ := e.ren ρ) (l := l.subst ρ.toSubst) hR'
    (fun y => Term.subst_ne_var_of_ne_var hl y) hrvars'
    (by rw [heapp]; exact hunif')
    (xRen_narrows hinv.left hnar) hμ'
    hsupp' (by rw [heapp]; exact hxs') (by rw [heapp]; exact hnorm') (hxsnd.map hinj)
    hxsfresh' hμimg' (by rw [heapp]; exact hvfo') hlfresh' (by rw [heapp]; exact ht₀vars')
    (by rw [heapp]; exact hμvars')
    (by
      have h := Mgu.ren (ρ := ρ) (σ := σ) hinv hmgu
      simp only [List.map_cons, List.map_nil, substEqn, Rule.sort, Rule.lhs, Rule.rhs,
        Term.subst_app] at h
      exact h)
    (by
      obtain ⟨i, hi⟩ := ht₀st
      refine ⟨i, ?_⟩
      rw [xSt_xRen]
      exact ⟨_, hi, by simp [ElemRepl.ren, Term.subst_app]⟩)

/-- **`Context-1` replays.** Twenty-eight premises: eleven are the shared ones above, four are the
unifier's, and the four remaining are about the second recipe `M'` — that it agrees with `M` away
from the `z_j`, that it puts public closed terms at those, and that `zc` is the substitution
realising it. The block it inserts renames by `Decomp.block₁_ren`, and the rule it uses comes from
`R`, so, as on `Narrowing`, `R` must be closed under renaming. -/
theorem xMainStep_context₁_ren (hinv : RenInv ρ σ) {R : Rules S α}
    {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀}
    (hR' : (⟨τ₀, l.subst ρ.toSubst, r.subst ρ.toSubst⟩ : Rule S α) ∈ R)
    (d : Decomp l) (hproper : d.Proper)
    (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : (υ : S.Srt) × Term S α υ) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : (υ : S.Srt) × Term S α υ) ≠ ⟨q.1, q.2⟩))
    (rcp rcp' : Subst S (Hole S α) α) (zc : Subst S α α)
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (Ys : (q : Sigma (Hole S α)) → α q.1)
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = Term.var (Ys q))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hzpub : ∀ q ∈ d.zs, PubTerm (rcp' q.1 q.2) ∧ rcp' q.1 q.2 = cstTerm S α q.1)
    (hzc : ∀ q ∈ d.zs, (q.2).subst zc = rcp' q.1 q.2)
    (hzfix : ∀ q ∈ d.ls ++ d.ys, (q.2).subst zc = q.2)
    {μ : Subst S α α} {xs : List (Sigma α)}
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hμ : FoOk μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hleg : ∀ q ∈ d.ls, XRecipeOpen Γ₁ (rcp q.1 q.2))
    (hcovls : ∀ q ∈ d.ls, Val.vars (tv q.1 q.2) ⊆ xCovered Γ₁)
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
      xVars (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs} ∪ ⋃ q' ∈ d.pars, ↑(q'.2).varFinset)
    (hYinj : ∀ q ∈ d.ys ++ d.zs, ∀ q' ∈ d.ys ++ d.zs,
      (⟨q.1, Ys q⟩ : Sigma α) = ⟨q'.1, Ys q'⟩ → q = q')
    (hxsnd : xs.Nodup) (hxsfresh : ∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ Γ₂))
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧ q ∉ xSolved (Γ₁ ++ Γ₂))
    (hqfo : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xSolved (Γ₁ ++ Γ₂))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hμvars : ∀ p ∈ xs, ∀ w ∈ (μ p.1 p.2).varFinset,
      ∃ q ∈ d.ls, w ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hmgu : ∀ i : ι, Mgu μ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α)))
    (hμfix : ∀ i : ι, (∃ ν : Subst S α α, ∀ q ∈ d.ls, (q.2).subst ν = tv q.1 q.2 i) →
      ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2) :
    XMainStep R (xRen ρ (Γ₁ ++ Γ₂))
      (xRen ρ (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)) := by
  have hr' : (∃ q ∈ (d.ren hinv).ls,
        (⟨τ₀, r.subst ρ.toSubst⟩ : (υ : S.Srt) × Term S α υ) ∈ (q.2).subterms ∧
        (⟨τ₀, r.subst ρ.toSubst⟩ : (υ : S.Srt) × Term S α υ) ≠ ⟨q.1, q.2⟩) := by
    obtain ⟨q₀, hq₀, hsub, hne⟩ := hr
    refine ⟨⟨q₀.1, holeRen ρ q₀.1 q₀.2⟩, ?_, ?_, ?_⟩
    · rw [Decomp.ren_ls]
      exact List.mem_map_of_mem hq₀
    · exact mem_subterms_subst_of_mem ρ.toSubst hsub
    · intro hc
      simp only [Sigma.mk.injEq] at hc
      obtain ⟨rfl, hh⟩ := hc
      refine hne ?_
      rw [Sigma.mk.injEq]
      exact ⟨rfl, heq_of_eq (Term.subst_ren_injective hinv.left (eq_of_heq hh))⟩
  have hsame' : ∀ q ∈ (d.ren hinv).ls ++ (d.ren hinv).ys,
      rcpRen ρ σ rcp' q.1 q.2 = rcpRen ρ σ rcp q.1 q.2 := by
    intro q hq
    rw [Decomp.ren_ls, Decomp.ren_ys, ← List.map_append] at hq
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    rw [rcpRen_ren hinv, rcpRen_ren hinv, hsame q₀ hq₀]
  have hzpub' : ∀ q ∈ (d.ren hinv).zs, PubTerm (rcpRen ρ σ rcp' q.1 q.2) ∧
      rcpRen ρ σ rcp' q.1 q.2 = cstTerm S α q.1 := by
    intro q hq
    rw [Decomp.ren_zs] at hq
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    obtain ⟨hpub, hcst⟩ := hzpub q₀ hq₀
    rw [hcst] at hpub
    rw [rcpRen_ren hinv, hcst, cstTerm_subst]
    exact ⟨hpub, rfl⟩
  have hzc' : ∀ q ∈ (d.ren hinv).zs,
      (q.2).subst (rcRen ρ σ zc) = rcpRen ρ σ rcp' q.1 q.2 := by
    intro q hq
    rw [Decomp.ren_zs] at hq
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    rw [rcpRen_ren hinv]
    change ((q₀.2).subst ρ.toSubst).subst (rcRen ρ σ zc) = _
    rw [subst_rcRen hinv.left, hzc q₀ hq₀]
  have hzfix' : ∀ q ∈ (d.ren hinv).ls ++ (d.ren hinv).ys,
      (q.2).subst (rcRen ρ σ zc) = q.2 := by
    intro q hq
    rw [Decomp.ren_ls, Decomp.ren_ys, ← List.map_append] at hq
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    change ((q₀.2).subst ρ.toSubst).subst (rcRen ρ σ zc) = _
    rw [subst_rcRen hinv.left, hzfix q₀ hq₀]
    rfl
  have hμ' := foOk_ren hinv.left hμ
  simp only [xRen_append, d.block₁_ren hinv] at hμ'
  simp only [xRen_append]
  rw [xRecordsFo_ren hinv, ← xSubstFo_ren hinv.left]
  simp only [xRen_append, d.block₁_ren hinv]
  exact XMainStep.context₁ hR' (d.ren hinv) (Decomp.proper_ren hinv hproper) hr'
    (rcpRen ρ σ rcp) (rcpRen ρ σ rcp') (rcRen ρ σ zc) (ysRen ρ σ Ys)
    (xCtxRules_ren hinv hrules) (xCtxFresh_ren hinv hfresh) hsame' hzpub' hzc' hzfix'
    (xCtxUnif_ren hinv hunif) hμ' (rcRen_eq_var_of_not_mem_map hinv hsupp)
    (xCtxXs_ren hinv hxs) (xCtxLeg_ren hinv hleg) (xCtxCovls_ren hinv hcovls)
    (xCtxYnew_ren hinv hYnew) (xCtxYinj_ren hinv hYinj)
    (hxsnd.map (Ren.sigma_injective hinv.injective)) (xCtxXsfresh_ren hinv hxsfresh)
    (xCtxMuimg_ren hinv hμimg) (xCtxQfo_ren hinv hqfo) (xCtxQfresh_ren hinv hqfresh)
    (xCtxMuvars_ren hinv hμvars)
    (fun i => by rw [eqs_ren_of_decomp hinv d tv i]; exact Mgu.ren hinv (hmgu i))
    (xCtxMufix_ren hinv hμfix)

/-- **`Context-2` replays.** The same eleven shared premises, and in place of `Context-1`'s second
recipe the second context `D'`: public, instantiating to `r`, and over holes the first
decomposition already has. All three rename — the last by `Decomp.ren_pars`, since a hole of `D'ρ`
is a renamed hole of `D'`. -/
theorem xMainStep_context₂_ren (hinv : RenInv ρ σ) {R : Rules S α}
    {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀}
    (hR' : (⟨τ₀, l.subst ρ.toSubst, r.subst ρ.toSubst⟩ : Rule S α) ∈ R)
    (d : Decomp l) (hproper : d.Proper)
    (ctx' : Term S (Hole S α) τ₀) (hpub' : PubTerm ctx')
    (hinst' : ctx'.subst (fun _ m => m) = r)
    (hvars' : ∀ q : Sigma (Hole S α), HoleIn q ctx' → q ∈ d.pars)
    (rcp : Subst S (Hole S α) α) {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (Ys : (q : Sigma (Hole S α)) → α q.1)
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = Term.var (Ys q))
    {μ : Subst S α α} {xs : List (Sigma α)}
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hμ : FoOk μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hleg : ∀ q ∈ d.ls, XRecipeOpen Γ₁ (rcp q.1 q.2))
    (hcovls : ∀ q ∈ d.ls, Val.vars (tv q.1 q.2) ⊆ xCovered Γ₁)
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
      xVars (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs} ∪ ⋃ q' ∈ d.pars, ↑(q'.2).varFinset)
    (hYinj : ∀ q ∈ d.ys ++ d.zs, ∀ q' ∈ d.ys ++ d.zs,
      (⟨q.1, Ys q⟩ : Sigma α) = ⟨q'.1, Ys q'⟩ → q = q')
    (hxsnd : xs.Nodup) (hxsfresh : ∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ Γ₂))
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧ q ∉ xSolved (Γ₁ ++ Γ₂))
    (hqfo : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xSolved (Γ₁ ++ Γ₂))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hμvars : ∀ p ∈ xs, ∀ w ∈ (μ p.1 p.2).varFinset,
      ∃ q ∈ d.ls, w ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hmgu : ∀ i : ι, Mgu μ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α)))
    (hμfix : ∀ i : ι, (∃ ν : Subst S α α, ∀ q ∈ d.ls, (q.2).subst ν = tv q.1 q.2 i) →
      ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2) :
    XMainStep R (xRen ρ (Γ₁ ++ Γ₂))
      (xRen ρ (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ)) := by
  have hinst'' : (ctx'.subst (holeRen ρ).toSubst).subst (fun _ m => m)
      = r.subst ρ.toSubst := by
    rw [subst_holes_ren, hinst']
  have hvars'' : ∀ q : Sigma (Hole S α), HoleIn q (ctx'.subst (holeRen ρ).toSubst) →
      q ∈ (d.ren hinv).pars := by
    intro q hq
    rw [holeIn_subst_ren_iff] at hq
    obtain ⟨q₀, hq₀, rfl⟩ := hq
    rw [Decomp.ren_pars]
    exact List.mem_map_of_mem (hvars' q₀ hq₀)
  have hμ' := foOk_ren hinv.left hμ
  simp only [xRen_append, d.block₂_ren hinv] at hμ'
  simp only [xRen_append]
  rw [xRecordsFo_ren hinv, ← xSubstFo_ren hinv.left]
  simp only [xRen_append, d.block₂_ren hinv]
  exact XMainStep.context₂ hR' (d.ren hinv) (Decomp.proper_ren hinv hproper)
    (ctx'.subst (holeRen ρ).toSubst) (pubTerm_ren _ hpub') hinst'' hvars''
    (rcpRen ρ σ rcp) (ysRen ρ σ Ys) (xCtxRules_ren hinv hrules) (xCtxFresh_ren hinv hfresh)
    (xCtxUnif_ren hinv hunif) hμ' (rcRen_eq_var_of_not_mem_map hinv hsupp)
    (xCtxXs_ren hinv hxs) (xCtxLeg_ren hinv hleg) (xCtxCovls_ren hinv hcovls)
    (xCtxYnew_ren hinv hYnew) (xCtxYinj_ren hinv hYinj)
    (hxsnd.map (Ren.sigma_injective hinv.injective)) (xCtxXsfresh_ren hinv hxsfresh)
    (xCtxMuimg_ren hinv hμimg) (xCtxQfo_ren hinv hqfo) (xCtxQfresh_ren hinv hqfresh)
    (xCtxMuvars_ren hinv hμvars)
    (fun i => by rw [eqs_ren_of_decomp hinv d tv i]; exact Mgu.ren hinv (hmgu i))
    (xCtxMufix_ren hinv hμfix)

/-- **`Constrain` replays**, by the same blocks as `Project` — its premises are the unifier's, over
the two values it unifies rather than a rule and a constraint. -/
theorem xMainStep_constrain_ren (hinv : RenInv ρ σ) {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt}
    {u v : Val S α ι τ} {μ : Subst S α α} {xs : List (Sigma α)}
    (hunif : Val.isubst (diag μ) u = Val.isubst (diag μ) v)
    (hμ : FoOk μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ Val.vars u ∪ Val.vars v) (hxsnd : xs.Nodup)
    (hxsfresh : ∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ XItem.eq u v :: Γ₂))
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧
      q ∉ xSolved (Γ₁ ++ XItem.eq u v :: Γ₂))
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ Val.vars u ∪ Val.vars v)
    (hmgu : ∀ i : ι, Mgu μ [(⟨τ, u i, v i⟩ : Rule S α)]) :
    XMainStep R (xRen ρ (Γ₁ ++ XItem.eq u v :: Γ₂))
      (xRen ρ (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ)) := by
  set img : Sigma α → Sigma α := fun p => (⟨p.1, ρ p.1 p.2⟩ : Sigma α) with himg
  have hinj : Function.Injective img := Ren.sigma_injective hinv.injective
  have himgvars : ∀ (p : Sigma α) (q : Sigma α),
      q ∈ (rcRen ρ σ μ (img p).1 (img p).2).varFinset →
      ∃ r : Sigma α, r ∈ (μ p.1 p.2).varFinset ∧ q = img r := by
    intro p q hq
    rw [himg, rcRen_ren hinv.left, ← Finset.mem_coe, Term.varFinset_ren] at hq
    obtain ⟨r, hr, hre⟩ := hq
    exact ⟨r, Finset.mem_coe.mp hr, hre.symm⟩
  have hsupp' : ∀ p : Sigma α, p ∉ xs.map img → rcRen ρ σ μ p.1 p.2 = Term.var p.2 := by
    intro p hp
    have hq : (⟨p.1, σ p.1 p.2⟩ : Sigma α) ∉ xs := fun hc =>
      hp (List.mem_map.mpr ⟨⟨p.1, σ p.1 p.2⟩, hc, by simp only [himg, hinv.right]⟩)
    rw [rcRen, hsupp _ hq, Term.subst_var, Ren.toSubst_apply, hinv.right]
  have hμ' := foOk_ren hinv.left hμ
  simp only [xRen_append, xRen_cons, xRen_nil, XItem.ren] at hμ' ⊢
  rw [xRecordsFo_ren hinv, ← xSubstFo_ren hinv.left]
  simp only [xRen_append, xRen_cons, xRen_nil, XItem.ren]
  refine XMainStep.constrain ?_ hμ' hsupp' ?_ (hxsnd.map hinj) ?_ ?_ ?_ (fun i => ?_)
  case refine_6 =>
    have h := Mgu.ren (ρ := ρ) (σ := σ) hinv (hmgu i)
    simp only [List.map_cons, List.map_nil, substEqn, Rule.sort, Rule.lhs, Rule.rhs] at h
    rw [isubst_diag_apply, isubst_diag_apply]
    exact h
  · rw [isubst_lvRen_fo hinv.left, isubst_lvRen_fo hinv.left, hunif]
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    rw [Val.vars_ren, Val.vars_ren, ← Set.image_union]
    exact Set.mem_image_of_mem _ (hxs q hq)
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hfr := not_mem_xIntro_ren hinv (hxsfresh q hq)
    simp only [xRen_append, xRen_cons, XItem.ren] at hfr
    exact hfr
  · intro p hp q hq
    obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
    obtain ⟨r, hr, rfl⟩ := himgvars p₀ q hq
    obtain ⟨hrxs, hrsolved⟩ := hμimg p₀ hp₀ r hr
    refine ⟨fun hc => hrxs ?_, ?_⟩
    · obtain ⟨r', hr', hre'⟩ := List.mem_map.mp hc
      obtain rfl : r' = r := hinj hre'
      exact hr'
    · have hso := not_mem_xSolved_ren hinv hrsolved
      simp only [xRen_append, xRen_cons, XItem.ren] at hso
      exact hso
  · intro p hp q hq
    obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
    obtain ⟨r, hr, rfl⟩ := himgvars p₀ q hq
    rw [Val.vars_ren, Val.vars_ren, ← Set.image_union]
    exact Set.mem_image_of_mem _ (hμvars p₀ hp₀ r hr)

/-- **`Relate` replays.** Its only premises are a rule of the frame and one fresh variable. -/
theorem xMainStep_relate_ren (hinv : RenInv ρ σ) {Γ : XSystem S α ι} {τ : S.Srt} (X₀ : α τ)
    {M₀ : Term S α τ} {t₀ : Val S α ι τ} (hrule : XRule Γ M₀ t₀)
    (hX₀ : (⟨τ, X₀⟩ : Sigma α) ∉ xVars Γ) :
    XMainStep R (xRen ρ Γ)
      (xRen ρ (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀])) := by
  have hX₀' := not_mem_xVars_ren hinv hX₀
  simp only [xRen_append, xRen_cons, xRen_nil, XItem.ren, Term.subst_var, Ren.toSubst_apply,
    List.map_nil]
  exact XMainStep.relate (ρ τ X₀) (xRule_ren ρ hrule) hX₀'

/-- **`Discard` replays.** The derivation that replaces the rule renames by `xDedSyn_ren`, its
legality by `xRecipeOpen_ren`, and the thesis' `N ⪯ M` by the two arity readings. -/
theorem xMainStep_discard_ren (hinv : RenInv ρ σ) {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt}
    {M N : Term S α τ} {t : Val S α ι τ}
    (hded : XDed (xFactsSyn (Γ₁ ++ Γ₂)) N t) (hN : XRecipeOpen Γ₁ N)
    (hprec : XPrec (Γ₁ ++ XItem.know M t :: Γ₂) N M) :
    XMainStep R (xRen ρ (Γ₁ ++ XItem.know M t :: Γ₂))
      (xRen ρ (Γ₁ ++ XItem.eqn [] N M :: Γ₂)) := by
  have hded' := xDedSyn_ren hinv hded
  have hprec' := xPrec_ren hinv.injective hprec
  simp only [xRen_append, xRen_cons, XItem.ren, List.map_nil] at hded' hprec' ⊢
  exact XMainStep.discard hded' (xRecipeOpen_ren hN) hprec'

/-- **And `Discard` replays as a phase step**, which is the same statement read at `XDiscardStep` —
the relation the phase shape of a standard derivation uses. -/
theorem xDiscardStep_ren (hinv : RenInv ρ σ) {Γ Δ : XSystem S α ι} (h : XDiscardStep Γ Δ) :
    XDiscardStep (xRen ρ Γ) (xRen ρ Δ) := by
  obtain ⟨hded, hN, hprec⟩ := h
  have hded' := xDedSyn_ren hinv hded
  have hprec' := xPrec_ren hinv.injective hprec
  simp only [xRen_append, xRen_cons, XItem.ren, List.map_nil] at hded' hprec' ⊢
  exact XDiscardStep.mk hded' (xRecipeOpen_ren hN) hprec'

/-- **So a renaming creates no discardable rule**: a `Discard` available at the renamed system is
the renaming of one available at the system, read back through the inverse. This is the step the
`Discard` phase that follows a `Context` step needs — the rules of `Φρ` that the phase could remove
are the rules of `Φ` that `Σ`'s own saturation has already ruled out. -/
theorem exists_xDiscardStep_of_ren (hinv : RenInv ρ σ) {Γ Δ : XSystem S α ι}
    (h : XDiscardStep (xRen ρ Γ) Δ) : ∃ Δ₀ : XSystem S α ι, XDiscardStep Γ Δ₀ := by
  refine ⟨xRen σ Δ, ?_⟩
  have h1 := xDiscardStep_ren hinv.symm h
  rwa [xRen_xRen hinv.left] at h1

/-! ### Every rule replays -/

/-- **The six rules of `tab:proc_rules2` replay under a renaming**, over a rule set closed under
renaming its rules. -/
theorem xMainStep_ren (hinv : RenInv ρ σ) {R : Rules S α}
    (hRren : ∀ (υ : S.Srt) (a b : Term S α υ), (⟨υ, a, b⟩ : Rule S α) ∈ R →
      (⟨υ, a.subst ρ.toSubst, b.subst ρ.toSubst⟩ : Rule S α) ∈ R)
    {Γ Δ : XSystem S α ι} (hstep : XMainStep R Γ Δ) :
    XMainStep R (xRen ρ Γ) (xRen ρ Δ) := by
  cases hstep with
  | narrowing hR hl hrvars hunif hnar hμ hsupp hxs hnorm hxsnd hxsfresh hμimg hvfo hlfresh
      ht₀vars hμvars hmgu ht₀st =>
    exact xMainStep_narrowing_ren hinv (hRren _ _ _ hR)
      hl hrvars hunif hnar hμ hsupp hxs hnorm hxsnd
      hxsfresh hμimg hvfo hlfresh ht₀vars hμvars hmgu ht₀st
  | constrain hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars hmgu =>
    exact xMainStep_constrain_ren hinv hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars hmgu
  | context₁ hR d hproper hr rcp rcp' zc Ys hrules hfresh hsame hzpub hzc hzfix hunif hμ hsupp
      hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars hmgu hμfix =>
    exact xMainStep_context₁_ren hinv (hRren _ _ _ hR)
      d hproper hr rcp rcp' zc Ys hrules hfresh hsame
      hzpub hzc hzfix hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo
      hqfresh hμvars hmgu hμfix
  | context₂ hR d hproper ctx' hpub' hinst' hvars' rcp Ys hrules hfresh hunif hμ hsupp hxs hleg
      hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars hmgu hμfix =>
    exact xMainStep_context₂_ren hinv (hRren _ _ _ hR)
      d hproper ctx' hpub' hinst' hvars' rcp Ys hrules
      hfresh hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh
      hμvars hmgu hμfix
  | relate X₀ hrule hX₀ => exact xMainStep_relate_ren hinv X₀ hrule hX₀
  | discard hded hN hprec => exact xMainStep_discard_ren hinv hded hN hprec

/-- **So the six rules replay under a renaming that fixes the rewrite rules' variables**, which is
the form `prop:terminaison`'s first clause needs: there `R` is finite and the renaming respects
§4.1's reservations. -/
theorem xMainStep_ren_resvd (hinv : RenInv ρ σ) {R : Rules S α}
    (hfix : ∀ rule ∈ R, ∀ p ∈ rule.lhs.varFinset ∪ rule.rhs.varFinset, ρ p.1 p.2 = p.2)
    {Γ Δ : XSystem S α ι} (hstep : XMainStep R Γ Δ) :
    XMainStep R (xRen ρ Γ) (xRen ρ Δ) := by
  cases hstep with
  | narrowing hR hl hrvars hunif hnar hμ hsupp hxs hnorm hxsnd hxsfresh hμimg hvfo hlfresh
      ht₀vars hμvars hmgu ht₀st =>
    exact xMainStep_narrowing_ren hinv (mem_of_rule_fix hfix hR)
      hl hrvars hunif hnar hμ hsupp hxs hnorm hxsnd
      hxsfresh hμimg hvfo hlfresh ht₀vars hμvars hmgu ht₀st
  | constrain hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars hmgu =>
    exact xMainStep_constrain_ren hinv hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars hmgu
  | context₁ hR d hproper hr rcp rcp' zc Ys hrules hfresh hsame hzpub hzc hzfix hunif hμ hsupp
      hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars hmgu hμfix =>
    exact xMainStep_context₁_ren hinv (mem_of_rule_fix hfix hR)
      d hproper hr rcp rcp' zc Ys hrules hfresh hsame
      hzpub hzc hzfix hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo
      hqfresh hμvars hmgu hμfix
  | context₂ hR d hproper ctx' hpub' hinst' hvars' rcp Ys hrules hfresh hunif hμ hsupp hxs hleg
      hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars hmgu hμfix =>
    exact xMainStep_context₂_ren hinv (mem_of_rule_fix hfix hR)
      d hproper ctx' hpub' hinst' hvars' rcp Ys hrules
      hfresh hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh
      hμvars hmgu hμfix
  | relate X₀ hrule hX₀ => exact xMainStep_relate_ren hinv X₀ hrule hX₀
  | discard hded hN hprec => exact xMainStep_discard_ren hinv hded hN hprec

/-- **So a step of the procedure replays**, pre-resolution rules and main rules together: the
renaming half of `prop:syst_equiv_sub` (6). -/
theorem xTrans_ren (hinv : RenInv ρ σ) {R : Rules S α} (hRren : RulesRenClosed R)
    {Γ Δ : XSystem S α ι} (hstep : XTrans R Γ Δ) :
    XTrans R (xRen ρ Γ) (xRen ρ Δ) := by
  cases hstep with
  | pre h => exact XTrans.pre (xStep_ren hinv h)
  | main h => exact XTrans.main (xMainStep_ren hinv
      (fun υ a b hq => hRren υ a b hq ρ.toSubst (Ren.isRen_toSubst ρ)) h)

end Rules

/-! ## The subsumption order -/

section Subsume

/-- **`Σ ≥ Σ'`** (procedure.tex:1652–1660): there is an invertible renaming `ρ` carrying `Φ, Ψ, 𝒞`
and `σ` onto `Φ', Ψ', 𝒞', σ'` and `𝒩` into `𝒩'`.

Read on the list, "the components agree" is that the two systems agree once their equations,
normality conditions and records are dropped — and *in order*, which is how this
encoding says what the thesis says with its separate `ar`: a `pub` item is neither of those, so the
order of the parameters is part of the agreement and the levels come out equal on both sides
(`parLevel_subsumes`, `dedLevel_subsumes`). That is the thesis' "renommage **bien formé**", and it
is a theorem here rather than a clause.

The records are in the slack because the thesis' own prose puts them there — `σ'` is `σρ` "augmentée
d'une substitution portant sur des variables n'apparaissant pas dans `var*(Σ)`"
(procedure.tex:1663–1667), where the display two lines above asks `σρ = σ'`. Without the slack the
endgame's `Context` case could not build the subsumption it closes with: the system it reaches
carries the unifier's first-order records at the rule's own fresh variables, and the second-order
records the pre-resolution phase writes for the step's fresh `Yⱼ` — which in the thesis are part of
the **record `ρ`** itself, exactly where `ρ` is not a renaming, and so are nothing a renaming of `Σ`
could produce. -/
def XSubsumes (Γ Γ' : XSystem S α ι) : Prop :=
  ∃ ρ σ : Ren S α, RenInv ρ σ ∧ xDropSlack (xRen ρ Γ) = xDropSlack Γ' ∧
    ∀ it ∈ xRen ρ Γ, XItem.isSlack it → it ∈ Γ'

/-- **It is reflexive**, the identity renaming doing nothing — so a derivation satisfying the
stopping condition has no two equal systems either. -/
theorem XSubsumes.refl (Γ : XSystem S α ι) : XSubsumes Γ Γ :=
  ⟨fun _ x => x, fun _ x => x, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, by rw [xRen_id],
    fun it hit _ => by rwa [xRen_id] at hit⟩

/-- **And it is built, in the endgame, with no renaming at all**: where the record of the phase that
follows the step fixes every variable the step's own system has, the comparison `Σ ≥ Σ₂'` is the
plain equality of the two non-slack lists, plus the slack items of `Σ` reappearing in `Σ₂'`. The
thesis' invertible renaming is then the identity, whose `RenInv` is `rfl`. -/
theorem xSubsumes_of_dropSlack [DecidableEq (Sigma α)] {Γ₀ Δ : XSystem S α ι}
    {ρ : Subst S α α} (heq : xDropSlack Δ = xSubstSo ρ (xDropSlack Γ₀))
    (hfix : ∀ p ∈ xVars Γ₀, ρ p.1 p.2 = Term.var p.2)
    (hslack : ∀ it ∈ Γ₀, XItem.isSlack it = true → it ∈ Δ) : XSubsumes Γ₀ Δ := by
  refine ⟨fun _ x => x, fun _ x => x, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, ?_, ?_⟩
  · rw [xRen_id, heq, xSubstSo_eq_self_of_fix (Γ := xDropSlack Γ₀) fun p hp =>
      hfix p (xVars_mono xDropSlack_subset hp)]
  · intro it hit hs
    rw [xRen_id] at hit
    exact hslack it hit hs

/-- **A renaming does not turn a normality condition into anything else**, so it commutes with
dropping them. -/
@[simp] theorem XItem.isSlack_ren (ρ : Ren S α) (it : XItem S α ι) :
    XItem.isSlack (XItem.ren ρ it) = XItem.isSlack it := by
  cases it <;> rfl

theorem xDropSlack_xRen (ρ : Ren S α) (Γ : XSystem S α ι) :
    xDropSlack (xRen ρ Γ) = xRen ρ (xDropSlack Γ) := by
  rw [xDropSlack, xDropSlack, xRen, xRen, List.filter_map]
  congr 1
  exact List.filter_congr fun it _ => by rw [Function.comp_apply, XItem.isSlack_ren]

/-- **And neither does it turn a frame item into anything else.** -/
theorem xFrameList_xRen (ρ : Ren S α) (Γ : XSystem S α ι) :
    xFrameList (xRen ρ Γ) = xRen ρ (xFrameList Γ) := by
  rw [xFrameList, xFrameList, xRen, xRen, List.filter_map]
  congr 1
  exact List.filter_congr fun it _ => by cases it <;> rfl

/-- A normality condition asks for nothing. -/
theorem XItem.varRhs_of_isSlack {it : XItem S α ι} (h : XItem.isSlack it = true) :
    XItem.VarRhs it := by
  cases it <;> simp_all [XItem.isSlack, XItem.VarRhs]

/-- **Adding the slack items back cannot break a pairwise condition** that holds of them
anyway — and neither a normality condition nor a record covers anything, so disjointness holds. -/
theorem pairwise_of_pairwise_xDropSlack {P : XItem S α ι → XItem S α ι → Prop}
    (hn : ∀ it jt : XItem S α ι, XItem.isSlack it = true ∨ XItem.isSlack jt = true → P it jt) :
    ∀ Γ : XSystem S α ι, (xDropSlack Γ).Pairwise P → Γ.Pairwise P := by
  intro Γ
  induction Γ with
  | nil => exact fun _ => List.Pairwise.nil
  | cons it rest ih =>
    intro hpw
    by_cases hit : XItem.isSlack it = true
    · rw [xDropSlack_cons_slack hit] at hpw
      exact List.Pairwise.cons (fun jt _ => hn it jt (Or.inl hit)) (ih hpw)
    · rw [xDropSlack_cons_not_slack (by simpa using hit), List.pairwise_cons] at hpw
      refine List.Pairwise.cons (fun jt hjt => ?_) (ih hpw.2)
      by_cases hjn : XItem.isSlack jt = true
      · exact hn it jt (Or.inr hjn)
      · exact hpw.1 jt (List.mem_filter.mpr ⟨hjt, by simpa using hjn⟩)

/-- **A non-normality item of `Σ` has its renaming in `Σ'`** — the four components the order asks
to agree exactly. -/
theorem mem_of_not_isSlack {Γ Γ' : XSystem S α ι} {ρ : Ren S α}
    (heq : xDropSlack (xRen ρ Γ) = xDropSlack Γ') {it : XItem S α ι} (hit : it ∈ Γ)
    (hn : XItem.isSlack it = false) : XItem.ren ρ it ∈ Γ' := by
  have hmem : XItem.ren ρ it ∈ xDropSlack (xRen ρ Γ) :=
    List.mem_filter.mpr ⟨mem_xRen_of_mem hit, by simp [hn]⟩
  rw [heq] at hmem
  exact (List.mem_filter.mp hmem).1

/-- **A non-slack item of the richer system is the renaming of one of the poorer**: the two agree
on their non-slack items. -/
theorem mem_xRen_of_not_isSlack {Γ Γ' : XSystem S α ι} {ρ : Ren S α}
    (heq : xDropSlack (xRen ρ Γ) = xDropSlack Γ') {it : XItem S α ι} (hit : it ∈ Γ')
    (hn : XItem.isSlack it = false) : ∃ it' ∈ Γ, XItem.ren ρ it' = it := by
  have hmem : it ∈ xDropSlack Γ' := List.mem_filter.mpr ⟨hit, by simp [hn]⟩
  rw [← heq] at hmem
  exact List.mem_map.mp (List.mem_filter.mp hmem).1

/-- **Normality reflects along a substitution**: a step at `t` is a step at `tσ`. -/
theorem normal_of_normal_subst {R : Rules S α} {τ : S.Srt} {t : Term S α τ} {σ : Subst S α α}
    (h : Normal R (t.subst σ)) : Normal R t := fun _u hu => h _ (hu.subst σ)

/-- **And so does a disequality**, `=ᴱ` being a congruence. -/
theorem neqv_of_neqv_ren {E : Rules S α} {ρ : Ren S α} {τ : S.Srt} {u v : Val S α ι τ}
    (h : Val.Neqv E (Val.isubst (diag ρ.toSubst) u) (Val.isubst (diag ρ.toSubst) v)) :
    Val.Neqv E u v := fun i hc => h i (by
  rw [Val.isubst, Val.isubst]
  exact conv_subst hc _)

variable [DecidableEq (Sigma α)]

/-- And it covers nothing. -/
theorem XItem.covered_eq_empty_of_isSlack {it : XItem S α ι} (h : XItem.isSlack it = true) :
    XItem.covered it = (∅ : Set (Sigma α)) := by
  cases it <;> first | rfl | simp_all [XItem.isSlack]

/-- **`prop:syst_equiv_sub` (1), the pre-resolved clause**: a system subsuming a pre-resolved one is
pre-resolved. Read through `xPreResolved_iff_pairwise`, the two halves are the two readings a
renaming transports — whether a constraint asks for a variable, and which variables it covers — and
the items the order carries slack at are harmless, covering nothing. -/
theorem XSubsumes.preResolved {Γ Γ' : XSystem S α ι} (h : XSubsumes Γ Γ')
    (hpre : XPreResolved Γ') : XPreResolved Γ := by
  obtain ⟨ρ, σ, hinv, heq, -⟩ := h
  have hρ := hinv.injective
  obtain ⟨hvar', hpw'⟩ := xPreResolved_iff_pairwise.mp hpre
  refine xPreResolved_iff_pairwise.mpr ⟨fun it hit => ?_, ?_⟩
  · by_cases hn : XItem.isSlack it = true
    · exact XItem.varRhs_of_isSlack hn
    · refine (XItem.varRhs_ren hρ it).mp (hvar' _ ?_)
      have hmem : XItem.ren ρ it ∈ xDropSlack (xRen ρ Γ) :=
        List.mem_filter.mpr ⟨mem_xRen_of_mem hit, by simpa using hn⟩
      rw [heq] at hmem
      exact (List.mem_filter.mp hmem).1
  · have hdrop : (xDropSlack Γ').Pairwise
        fun it it' => Disjoint (XItem.covered it) (XItem.covered it') :=
      hpw'.sublist List.filter_sublist
    rw [← heq, xDropSlack_xRen, xRen, List.pairwise_map] at hdrop
    refine pairwise_of_pairwise_xDropSlack (fun it jt hor => ?_) Γ ?_
    · rcases hor with hor | hor
      · rw [XItem.covered_eq_empty_of_isSlack hor]
        exact disjoint_bot_left
      · rw [XItem.covered_eq_empty_of_isSlack hor]
        exact disjoint_bot_right
    · refine hdrop.imp fun {it jt} hd => ?_
      rw [XItem.covered_ren, XItem.covered_ren,
        Set.disjoint_image_iff (Ren.sigma_injective hρ)] at hd
      exact hd

/-- **`prop:syst_equiv_sub` (4)**: if `Σ'` is resolved and `Σ ≥ Σ'`, then `Σ` is resolved. The four
components agree, so the equality constraints and the disequalities transport; the normality
conditions are the one place the order carries slack, and it carries it the right way — `Σ`'s are
among `Σ'`'s, so `Σ` has fewer conditions to meet. -/
theorem XSubsumes.resolved {E R : Rules S α} {Γ Γ' : XSystem S α ι} (h : XSubsumes Γ Γ')
    (hres : XResolved E R Γ') : XResolved E R Γ := by
  obtain ⟨ρ, σ, hinv, heq, hnorm⟩ := h
  refine ⟨XSubsumes.preResolved ⟨ρ, σ, hinv, heq, hnorm⟩ hres.pre, fun it hit hiseq => ?_,
    fun {τ u v} hmem => ?_, fun {τ t} hmem i => ?_⟩
  · refine hres.noEq _ (mem_of_not_isSlack heq hit ?_) ((XItem.isEq_ren ρ it).mpr hiseq)
    cases it <;> simp_all [XItem.isSlack, XItem.IsEq]
  · exact neqv_of_neqv_ren (hres.neq (mem_of_not_isSlack heq hmem rfl))
  · exact normal_of_normal_subst (hres.norm (hnorm _ (mem_xRen_of_mem hmem) rfl) i)

/-- **And a resolved poorer system makes the richer one resolved**, when the richer is pre-resolved
and its normality conditions hold: the two agree on their equality and disequality constraints up to
the renaming, which is all that is left of `def:syst_particuliers`. -/
theorem XSubsumes.resolved_rev {E R : Rules S α} {Γ Γ' : XSystem S α ι} (h : XSubsumes Γ Γ')
    (hpre : XPreResolved Γ')
    (hnorm : ∀ {τ : S.Srt} {t : Val S α ι τ}, XItem.norm t ∈ Γ' → ∀ i, Normal R (t i))
    (hres : XResolved E R Γ) : XResolved E R Γ' := by
  obtain ⟨ρ, σ, hinv, heq, -⟩ := h
  refine ⟨hpre, fun it hit hiseq => ?_, fun {τ u v} hmem => ?_, fun {τ t} hmem i => hnorm hmem i⟩
  · obtain ⟨it', hit', rfl⟩ := mem_xRen_of_not_isSlack heq hit
      (by cases it <;> simp_all [XItem.isSlack, XItem.IsEq])
    exact hres.noEq it' hit' ((XItem.isEq_ren ρ it').mp hiseq)
  · obtain ⟨it', hit', hren⟩ := mem_xRen_of_not_isSlack heq hmem rfl
    cases it' <;> simp only [XItem.ren, reduceCtorEq, XItem.neq.injEq] at hren
    obtain ⟨rfl, hu, hv⟩ := hren
    obtain rfl := eq_of_heq hu
    obtain rfl := eq_of_heq hv
    refine neqv_of_neqv_ren (ρ := σ) ?_
    rw [Val.isubst_ren_ren hinv.left, Val.isubst_ren_ren hinv.left]
    exact hres.neq hit'

/-- **`prop:syst_equiv_sub` (5)**: "toute solution de `Σ'` est solution de `Σ`"
(procedure.tex:1692). Two steps. The extra normality conditions and records the order allows are
dropped first — a solution does not read them, beyond having to meet them, and `Σ` has fewer to meet
(`xRunsFrom_dropSlack`). What is left is a solution of `Σρ`, and renaming it by `ρ⁻¹` is a solution
of `Σ`, since `Σρρ⁻¹ = Σ`. -/
theorem XSubsumes.satBy [Kinds S] {E R : Rules S α} {weak : Bool} {Γ Γ' : XSystem S α ι}
    (h : XSubsumes Γ Γ') {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (hsat : XSatBy E R weak rc lv Γ') :
    ∃ (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XSatBy E R weak rc' lv' Γ := by
  obtain ⟨ρ, σ, hinv, hdrop, hnorm⟩ := h
  have hfacts : xFacts rc lv (xRen ρ Γ) = xFacts rc lv Γ' := by
    rw [← xFacts_xDropSlack rc lv (xRen ρ Γ), ← xFacts_xDropSlack rc lv Γ', hdrop]
  have hsat₁ : XSatBy E R weak rc lv (xRen ρ Γ) := by
    refine xRunsFrom_dropSlack hfacts (xRen ρ Γ) Γ' [] [] hdrop rfl ?_ hsat
    intro it hit hin
    obtain ⟨pre', -, hok⟩ := XRunsFrom.exists_ok_of_mem hsat it (hnorm it hit hin)
    exact xItemOk_slack_congr_pre hin (xItemOk_congr_facts hfacts.symm hok)
  refine ⟨rcRen σ ρ rc, lvRen σ ρ lv, ?_⟩
  have hsat₂ := xSatBy_ren hinv.right hsat₁
  rwa [xRen_xRen hinv.left] at hsat₂

/-- **A phase due at the richer system is due at the poorer**: the poorer is pre-resolved and its
normality conditions are among the richer's, and were it resolved the richer would be too. -/
theorem XOpen.of_subsumes [Kinds S] {E R : Rules S α} {Γ Γ' : XSystem S α ι} (h : XSubsumes Γ Γ')
    (ho : XOpen E R Γ') : XOpen E R Γ :=
  ⟨h.preResolved ho.pre, fun hmem => by
      obtain ⟨ρ, σ, hinv, heq, -⟩ := h
      exact neqv_of_neqv_ren (ho.neq (mem_of_not_isSlack heq hmem rfl)),
    fun hmem i => by
      obtain ⟨ρ, σ, hinv, heq, hnorm⟩ := h
      exact normal_of_normal_subst (ho.norm (hnorm _ (mem_xRen_of_mem hmem) rfl) i),
    by
      obtain ⟨ρ, σ, hinv, heq, -⟩ := h
      obtain ⟨lv, hlveq, hlvneq⟩ := ho.eqSat
      refine ⟨compFo ρ.toSubst lv, fun hmem => ?_, fun hmem => ?_⟩
      · have hmem' : XItem.eq (Val.isubst (diag ρ.toSubst) _)
            (Val.isubst (diag ρ.toSubst) _) ∈ Γ' :=
          mem_of_not_isSlack heq hmem rfl
        have := hlveq hmem'
        rwa [isubst_diag, isubst_diag] at this
      · have hmem' : XItem.neq (Val.isubst (diag ρ.toSubst) _)
            (Val.isubst (diag ρ.toSubst) _) ∈ Γ' :=
          mem_of_not_isSlack heq hmem rfl
        have := hlvneq hmem'
        rwa [isubst_diag, isubst_diag] at this,
    by
      obtain ⟨ρ, σ, hinv, hdrop, hnorm⟩ := h
      obtain ⟨rc, lv, hrc, hsat⟩ := ho.sat
      have hfacts : xFacts rc lv (xRen ρ Γ) = xFacts rc lv Γ' := by
        rw [← xFacts_xDropSlack rc lv (xRen ρ Γ), ← xFacts_xDropSlack rc lv Γ', hdrop]
      have hsat₁ : XSatBy E R false rc lv (xRen ρ Γ) := by
        refine xRunsFrom_dropSlack hfacts (xRen ρ Γ) Γ' [] [] hdrop rfl ?_ hsat
        intro it hit hin
        obtain ⟨pre', -, hok⟩ := XRunsFrom.exists_ok_of_mem hsat it (hnorm it hit hin)
        exact xItemOk_slack_congr_pre hin (xItemOk_congr_facts hfacts.symm hok)
      have hsat₂ := xSatBy_ren hinv.right hsat₁
      rw [xRen_xRen hinv.left] at hsat₂
      refine ⟨rcRen σ ρ rc, lvRen σ ρ lv, fun p hp => ?_, hsat₂⟩
      have hpar' : (⟨p.1, ρ p.1 p.2⟩ : Sigma α) ∈ xPars Γ' := by
        rw [← xPars_xDropSlack Γ', ← hdrop, xPars_xDropSlack, xPars_xRen]
        exact ⟨p, hp, rfl⟩
      simp only [rcRen, hrc ⟨p.1, ρ p.1 p.2⟩ hpar', Term.subst_var, Ren.toSubst_apply, hinv.left],
    fun hres => ho.notRes (h.resolved_rev ho.pre ho.norm hres)⟩

/-- **What `lem:comp_std` asks of the order, discharged**: (4) and (5) together are its `hsub` —
that whatever the conclusion claims of the end of a derivation travels backwards along `≥`. With
this, the stopping condition at the concrete order needs only (6), the per-rule replays. -/
theorem XSubsumes.good [Kinds S] {E R : Rules S α} {weak : Bool} {Γ Γ' : XSystem S α ι}
    (h : XSubsumes Γ Γ')
    (hgood : XResolved E R Γ' ∧ ∃ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XSatBy E R weak rc lv Γ') :
    XResolved E R Γ ∧ ∃ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XSatBy E R weak rc lv Γ := by
  obtain ⟨hres, rc, lv, hsat⟩ := hgood
  exact ⟨h.resolved hres, h.satBy hsat⟩

/-- **And the arity readings agree across it**, which is what `lem:term_princ` reads of it. -/
theorem parLevel_subsumes {Γ Γ' : XSystem S α ι} (h : XSubsumes Γ Γ') :
    ∃ ρ : Ren S α, ρ.Injective ∧
      ∀ p : Sigma α, parLevel Γ' ⟨p.1, ρ p.1 p.2⟩ = parLevel Γ p := by
  obtain ⟨ρ, σ, hinv, heq, -⟩ := h
  refine ⟨ρ, hinv.injective, fun p => ?_⟩
  rw [← parLevel_xDropSlack Γ', ← heq, parLevel_xDropSlack, parLevel_xRen hinv.injective]

theorem dedLevel_subsumes {Γ Γ' : XSystem S α ι} (h : XSubsumes Γ Γ') :
    ∃ ρ : Ren S α, ρ.Injective ∧
      ∀ p : Sigma α, dedLevel Γ' ⟨p.1, ρ p.1 p.2⟩ = dedLevel Γ p := by
  obtain ⟨ρ, σ, hinv, heq, -⟩ := h
  refine ⟨ρ, hinv.injective, fun p => ?_⟩
  rw [← dedLevel_xDropSlack Γ', ← heq, dedLevel_xDropSlack, dedLevel_xRen hinv.injective]


end Subsume

/-! ## Being a renaming of one another

The thesis counts a system's successors **modulo renaming** — "le nombre de successeurs d'un système
(modulo renommage) par les règles est fini" — and that is the right reading, because a phase chooses
fresh variables and so a system has infinitely many successors on the nose. `XSubsumes` is not the
relation to count by: it is one-directional and carries the slack on the first-order records. What
the counting asks for is the equivalence below.

It carries a set of **reserved** variables that the renaming must fix, and that is not decoration:
§4.1's conventions along a phase (`XPhaseConv`) say that the witnesses `Z` a block's offered recipe
is read at, and the rewrite rules' own variables, are *not* the system's — and an arbitrary
invertible renaming can carry one of the system's variables onto a reserved name, so the conventions
are **not** equivariant for it. They are for a renaming that fixes the reservations, and the
successors the counting compares differ only in fresh choices, which avoid the reserved names on
both sides.
-/

section RenEq

/-- **Two systems are renamings of one another, reserving `V`**: an *invertible* renaming of the
whole system, binders included, fixing every variable of `V`, carries one to the other. -/
def XRenEq (V : Set (Sigma α)) (Γ Δ : XSystem S α ι) : Prop :=
  ∃ ρ σ : Ren S α, RenInv ρ σ ∧ (∀ p ∈ V, ρ p.1 p.2 = p.2) ∧ Δ = xRen ρ Γ

theorem XRenEq.refl (V : Set (Sigma α)) (Γ : XSystem S α ι) : XRenEq V Γ Γ :=
  ⟨fun _ x => x, fun _ x => x, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl,
    (xRen_id Γ).symm⟩

theorem XRenEq.symm {V : Set (Sigma α)} {Γ Δ : XSystem S α ι} (h : XRenEq V Γ Δ) :
    XRenEq V Δ Γ := by
  obtain ⟨ρ, σ, hinv, hV, rfl⟩ := h
  refine ⟨σ, ρ, hinv.symm, fun p hp => ?_, (xRen_xRen hinv.left Γ).symm⟩
  conv_lhs => rw [← hV p hp]
  rw [hinv.left]

/-- **A renaming that fixes more fixes less**: the reservation is a condition on the renaming, so
asking it of fewer variables is weaker. -/
theorem XRenEq.mono {V V' : Set (Sigma α)} (hV : V' ⊆ V) {Γ Δ : XSystem S α ι}
    (h : XRenEq V Γ Δ) : XRenEq V' Γ Δ := by
  obtain ⟨ρ, σ, hinv, hfix, rfl⟩ := h
  exact ⟨ρ, σ, hinv, fun p hp => hfix p (hV hp), rfl⟩

theorem XRenEq.trans {V : Set (Sigma α)} {Γ Δ Θ : XSystem S α ι} (h : XRenEq V Γ Δ)
    (h' : XRenEq V Δ Θ) : XRenEq V Γ Θ := by
  obtain ⟨ρ, σ, hinv, hV, rfl⟩ := h
  obtain ⟨ρ', σ', hinv', hV', rfl⟩ := h'
  refine ⟨fun τ x => ρ' τ (ρ τ x), fun τ x => σ τ (σ' τ x), ⟨fun τ x => ?_, fun τ x => ?_⟩,
    fun p hp => ?_, xRen_comp ρ ρ' Γ⟩
  · rw [hinv'.left, hinv.left]
  · rw [hinv.right, hinv'.right]
  · change ρ' p.1 (ρ p.1 p.2) = p.2
    rw [hV p hp, hV' p hp]

end RenEq

/-! ## The runs replay too

Every relation the phase is built from is a reflexive-transitive closure of a step that replays
(`xStep_ren`, `xDiscardStep_ren`), so the run replays by the obvious induction. None of these needs
`R` closed under renaming, the relations not mentioning `R`.
-/

section RunsRen

variable [Kinds S] [DecidableEq (Sigma α)] {ρ σ : Ren S α}

/-- **A pre-resolution run replays.** -/
theorem xPreStar_ren (hinv : RenInv ρ σ) {Γ Δ : XSystem S α ι} (h : XPreStar Γ Δ) :
    XPreStar (xRen ρ Γ) (xRen ρ Δ) := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact ih.tail (xStep_ren hinv hstep)

/-- **A priority step replays**, whichever of the two kinds it is. -/
theorem xPrioStep_ren (hinv : RenInv ρ σ) {Γ Δ : XSystem S α ι} (h : XPrioStep Γ Δ) :
    XPrioStep (xRen ρ Γ) (xRen ρ Δ) := by
  cases h with
  | pre hstep => exact .pre (xStep_ren hinv hstep)
  | @discard Γ₁ Γ₂ τ M N t hded hN hprec =>
    exact (xDiscardStep_ren hinv (XDiscardStep.mk hded hN hprec)).toPrioStep

/-- **And so does a priority run, and a `Discard` phase.** -/
theorem xPrioStar_ren (hinv : RenInv ρ σ) {Γ Δ : XSystem S α ι} (h : XPrioStar Γ Δ) :
    XPrioStar (xRen ρ Γ) (xRen ρ Δ) := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact ih.tail (xPrioStep_ren hinv hstep)

theorem xDiscardStar_ren (hinv : RenInv ρ σ) {Γ Δ : XSystem S α ι} (h : XDiscardStar Γ Δ) :
    XDiscardStar (xRen ρ Γ) (xRen ρ Δ) := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact ih.tail (xDiscardStep_ren hinv hstep)

/-- **`Discard`'s premises at a position replay**, position and recipe renamed along. -/
theorem xDiscardable_ren (hinv : RenInv ρ σ) {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt}
    {M N : Term S α τ} {t : Val S α ι τ} (h : XDiscardable Γ₁ M t Γ₂ N) :
    XDiscardable (xRen ρ Γ₁) (M.subst ρ.toSubst) (Val.isubst (diag ρ.toSubst) t) (xRen ρ Γ₂)
      (N.subst ρ.toSubst) := by
  have hded := xDedSyn_ren hinv h.1
  have hprec := xPrec_ren hinv.injective h.2.2
  simp only [xRen_append, xRen_cons, XItem.ren] at hded hprec
  exact ⟨hded, xRecipeOpen_ren h.2.1, hprec⟩

/-- **And so does a `Discard` run respecting clause (3) at a cut**: the cut is read back through
the inverse renaming, where the clause gives the first step, and both are renamed forward. -/
theorem xPolicyRun_ren (hinv : RenInv ρ σ) {k : ℕ} {Δ Δ' : XSystem S α ι}
    (h : XPolicyRun k Δ Δ') : XPolicyRun k (xRen ρ Δ) (xRen ρ Δ') := by
  refine ⟨xDiscardStar_ren hinv h.1, fun Λ₁ Λ₂ τ M t hΔ hlen hnv hdis => ?_⟩
  -- the cut, read back at the system itself
  have hΔ₀ : Δ = xRen σ Λ₁ ++
      XItem.know (M.subst σ.toSubst) (Val.isubst (diag σ.toSubst) t) :: xRen σ Λ₂ := by
    have h₀ := congrArg (xRen σ) hΔ
    rw [xRen_xRen hinv.left] at h₀
    simpa only [xRen_append, xRen_cons, XItem.ren] using h₀
  have hlen₀ : (xFrameList (xRen σ Λ₁)).length = k := by
    rw [xFrameList_xRen, xRen, List.length_map]
    exact hlen
  have hnv₀ : ∀ y : α τ, M.subst σ.toSubst ≠ Term.var y := by
    intro y hy
    refine hnv (ρ τ y) ?_
    rw [← Term.subst_ren_ren hinv.right M, hy, Term.subst_var, Ren.toSubst_apply]
  have hdis₀ : ∃ N : Term S α τ, XDiscardable (xRen σ Λ₁) (M.subst σ.toSubst)
      (Val.isubst (diag σ.toSubst) t) (xRen σ Λ₂) N := by
    obtain ⟨N, hN⟩ := hdis
    exact ⟨_, xDiscardable_ren hinv.symm hN⟩
  obtain ⟨N₀, hN₀, hrun₀⟩ := h.2 _ _ τ _ _ hΔ₀ hlen₀ hnv₀ hdis₀
  -- and renamed forward again
  have hN := xDiscardable_ren hinv hN₀
  rw [xRen_xRen hinv.right, xRen_xRen hinv.right, Term.subst_ren_ren hinv.right,
    Val.isubst_ren_ren hinv.right] at hN
  have hrun := xDiscardStar_ren hinv hrun₀
  simp only [xRen_append, xRen_cons, XItem.ren, List.map_nil, xRen_xRen hinv.right,
    Term.subst_ren_ren hinv.right] at hrun
  exact ⟨N₀.subst ρ.toSubst, hN, hrun⟩

end RunsRen

/-! ## The conditions replay too

`XTermPhase` is a run of the relations above between systems meeting a handful of conditions, so
replaying a whole phase needs each condition read under a renaming. The cheapest are here: the
order itself is equivariant — from which the phase's **stopping condition** replays, a renaming of
a subsuming system subsuming the renaming — and a pre-resolved system stays pre-resolved.
-/

section CondRen

variable {ν ν' : Ren S α}

/-- **The order is equivariant**: renaming both sides of `Σ ≥ Σ'` by the same invertible `ν` keeps
it. The witness is `ν` conjugating the old one — `ν ∘ ρ ∘ ν⁻¹` — so that `(Σν)ρᵛ = (Σρ)ν`, and then
both clauses are the old ones read through `ν`, dropping the slack items commuting with a renaming
and a renaming not turning a normality condition into anything else. -/
theorem xSubsumes_ren (hinv : RenInv ν ν') {Γ Γ' : XSystem S α ι} (h : XSubsumes Γ Γ') :
    XSubsumes (xRen ν Γ) (xRen ν Γ') := by
  obtain ⟨ρ, σ, hinvρ, heq, hnorm⟩ := h
  have hkey : ∀ Δ : XSystem S α ι,
      xRen (fun τ x => ν τ (ρ τ (ν' τ x))) (xRen ν Δ) = xRen ν (xRen ρ Δ) := by
    have hcomp : (fun τ (x : α τ) => ν τ (ρ τ (ν' τ (ν τ x))))
        = (fun τ (x : α τ) => ν τ (ρ τ x)) := by
      funext τ x
      rw [hinv.left]
    intro Δ
    rw [xRen_comp, xRen_comp, hcomp]
  refine ⟨fun τ x => ν τ (ρ τ (ν' τ x)), fun τ x => ν τ (σ τ (ν' τ x)),
    ⟨fun τ x => ?_, fun τ x => ?_⟩, ?_, fun it hit hslack => ?_⟩
  · rw [hinv.left, hinvρ.left, hinv.right]
  · rw [hinv.left, hinvρ.right, hinv.right]
  · rw [hkey, xDropSlack_xRen ν (xRen ρ Γ), heq, xDropSlack_xRen ν Γ']
  · rw [hkey] at hit
    obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
    rw [XItem.isSlack_ren] at hslack
    exact mem_xRen_of_mem (hnorm jt hjt hslack)

variable [DecidableEq (Sigma α)]

/-- **A renaming of a pre-resolved system is pre-resolved.** Both halves are the readings
`XSubsumes.preResolved` already transports, taken forwards: a renamed constraint asks for a
variable because the original did, and the covered sets are the images of disjoint sets under an
injection. -/
theorem xPreResolved_ren {ρ : Ren S α} (hρ : ρ.Injective) {Γ : XSystem S α ι}
    (h : XPreResolved Γ) : XPreResolved (xRen ρ Γ) := by
  obtain ⟨hvar, hpw⟩ := xPreResolved_iff_pairwise.mp h
  refine xPreResolved_iff_pairwise.mpr ⟨fun it hit => ?_, ?_⟩
  · obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
    exact (XItem.varRhs_ren hρ jt).mpr (hvar _ hjt)
  · rw [xRen, List.pairwise_map]
    refine hpw.imp fun {it jt} hd => ?_
    rw [XItem.covered_ren, XItem.covered_ren, Set.disjoint_image_iff (Ren.sigma_injective hρ)]
    exact hd

/-- **And the stopping condition replays.** It is the one clause of a phase that quantifies over
*all* the systems a priority run reaches, so it needs the order equivariant in both directions at
once: a run out of `Θν` is a renaming of a run out of `Θ`, and a system subsuming `Γν` renames back
to one subsuming `Γ`. -/
theorem xStop_ren [Kinds S] (hinv : RenInv ν ν') {Γ Θ : XSystem S α ι}
    (h : ∀ Λ : XSystem S α ι, XPrioStar Θ Λ → ¬ XSubsumes Γ Λ) :
    ∀ Λ : XSystem S α ι, XPrioStar (xRen ν Θ) Λ → ¬ XSubsumes (xRen ν Γ) Λ := by
  intro Λ hrun hsub
  refine h (xRen ν' Λ) (by rw [← xRen_xRen hinv.left Θ]; exact xPrioStar_ren hinv.symm hrun) ?_
  have hback := xSubsumes_ren hinv.symm hsub
  rwa [xRen_xRen hinv.left] at hback

end CondRen

/-! ## And so do the invariants

`XSysOk` is four conditions, and each is a reading a renaming carries. §4.3.1's invariant
(`XNpsOk`) is the first: it says a value the system does not have pre-resolved is a *subterm* of
one it normalises, and applying a renaming to both sides keeps that — `ValsIn.subst`, read at the
substitution a renaming is.
-/

section NpsRen

variable {ρ σ : Ren S α}

/-- **A constraint of a renamed system is a renamed constraint.** -/
theorem exists_ded_of_mem_xRen {Γ : XSystem S α ι} {υ : S.Srt} {X : α υ} {t : Val S α ι υ}
    (hmem : XItem.ded X t ∈ xRen ρ Γ) :
    ∃ (X₀ : α υ) (t₀ : Val S α ι υ), XItem.ded X₀ t₀ ∈ Γ ∧ X = ρ υ X₀ ∧
      t = Val.isubst (diag ρ.toSubst) t₀ := by
  obtain ⟨it, hit, hite⟩ := List.mem_map.mp hmem
  cases it <;> simp only [XItem.ren, XItem.ded.injEq, reduceCtorEq] at hite
  obtain ⟨rfl, hX, ht⟩ := hite
  exact ⟨_, _, hit, (eq_of_heq hX).symm, (eq_of_heq ht).symm⟩

/-- **And a record of a renamed system a renamed record.** -/
theorem exists_solFo_of_mem_xRen {Γ : XSystem S α ι} {υ : S.Srt} {x : α υ} {t : Val S α ι υ}
    (hmem : XItem.solFo x t ∈ xRen ρ Γ) :
    ∃ (x₀ : α υ) (t₀ : Val S α ι υ), XItem.solFo x₀ t₀ ∈ Γ ∧ x = ρ υ x₀ ∧
      t = Val.isubst (diag ρ.toSubst) t₀ := by
  obtain ⟨it, hit, hite⟩ := List.mem_map.mp hmem
  cases it <;> simp only [XItem.ren, XItem.solFo.injEq, reduceCtorEq] at hite
  obtain ⟨rfl, hx, ht⟩ := hite
  exact ⟨_, _, hit, (eq_of_heq hx).symm, (eq_of_heq ht).symm⟩

/-- **A renaming carries a variable-valued constraint to a variable-valued one**, which is why the
renamed system has no more non-pre-resolved values than the renamed ones. -/
theorem Val.isubst_ren_var {υ : S.Srt} (x : α υ) :
    Val.isubst (diag ρ.toSubst) (fun _ : ι => Term.var x) = fun _ => Term.var (ρ υ x) := rfl

/-- **The values a renamed system does not have pre-resolved are the renamings of the old ones.**
Both readings of `nps` invert: a value asked for by two distinct variables is asked for by two
distinct variables before the renaming, which is where invertibility enters — the renaming of a
value determines the value. -/
theorem xNps_xRen_subset (hinv : RenInv ρ σ) (Γ : XSystem S α ι) :
    xNps (xRen ρ Γ) ⊆ valImg ρ.toSubst (xNps Γ) := by
  rintro p (⟨X, hmem, hvar⟩ | ⟨X, Y, hX, hY, hne⟩)
  · obtain ⟨X₀, t₀, hit, -, ht⟩ := exists_ded_of_mem_xRen hmem
    refine ⟨⟨p.1, t₀⟩, Or.inl ⟨X₀, hit, fun x hc => hvar (ρ p.1 x) ?_⟩, by rw [← ht]⟩
    dsimp only at hc
    rw [ht, hc, Val.isubst_ren_var]
  · obtain ⟨X₀, t₀, hitX, hXe, htX⟩ := exists_ded_of_mem_xRen hX
    obtain ⟨Y₀, t₁, hitY, hYe, htY⟩ := exists_ded_of_mem_xRen hY
    have hteq : t₁ = t₀ := by
      have h := htY.symm.trans htX
      rw [← Val.isubst_ren_ren (ρ := ρ) (σ := σ) hinv.left t₁, h,
        Val.isubst_ren_ren hinv.left]
    rw [hteq] at hitY
    exact ⟨⟨p.1, t₀⟩, Or.inr ⟨X₀, Y₀, hitX, hitY, fun hc => hne (by rw [hXe, hYe, hc])⟩,
      by rw [← htX]⟩

/-- **And the values it normalises are exactly the renamings of the old ones.** -/
theorem xNormVals_xRen (ρ : Ren S α) (Γ : XSystem S α ι) :
    xNormVals (xRen ρ Γ) = valImg ρ.toSubst (xNormVals Γ) := by
  ext p
  constructor
  · intro hp
    obtain ⟨t₀, hit, ht⟩ := exists_norm_of_mem_xRen (mem_xNormVals.mp hp)
    exact ⟨⟨p.1, t₀⟩, hit, by rw [← ht]⟩
  · rintro ⟨q, hq, rfl⟩
    exact mem_xNormVals.mpr (mem_xRen_of_mem (ρ := ρ) hq)

/-- **And the values its records bind are among the renamings of the old ones.** -/
theorem xSolVals_xRen_subset (ρ : Ren S α) (Γ : XSystem S α ι) :
    xSolVals (xRen ρ Γ) ⊆ valImg ρ.toSubst (xSolVals Γ) := by
  rintro p ⟨x, hx⟩
  obtain ⟨x₀, t₀, hit, -, ht⟩ := exists_solFo_of_mem_xRen hx
  exact ⟨⟨p.1, t₀⟩, ⟨x₀, hit⟩, by rw [← ht]⟩

/-- **So §4.3.1's invariant replays**: the subterm readings it asserts are the old ones with the
renaming applied to both sides. -/
theorem xNpsOk_ren (hinv : RenInv ρ σ) {Γ : XSystem S α ι} (h : XNpsOk Γ) :
    XNpsOk (xRen ρ Γ) := by
  refine ⟨?_, ?_⟩
  · rw [xNormVals_xRen]
    exact (h.nps.subst ρ.toSubst).mono_left (xNps_xRen_subset hinv Γ)
  · rw [xNormVals_xRen]
    exact (h.sol.subst ρ.toSubst).mono_left (xSolVals_xRen_subset ρ Γ)

end NpsRen

/-! ### Well-formedness, stratification and the separation of the kinds

The other three conditions of `XSysOk` are positional or pointwise, and the renaming carries each
reading: `xIntro`, `xCovered`, `xPars`, `xDed`, `dedLevel` and `maxpar` all commute with it (those
are the lemmas above), and injectivity is what turns the two negative clauses — a variable the
system does not introduce, two distinct constraint variables — around.
-/

section WFRen

variable [DecidableEq (Sigma α)] {ρ σ : Ren S α}

/-- **A renamed item's rule variables are the renamed ones.** -/
theorem XItem.ruleVars_ren (ρ : Ren S α) (it : XItem S α ι) :
    XItem.ruleVars (XItem.ren ρ it)
      = (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) '' XItem.ruleVars it := by
  cases it <;> simp [XItem.ren, XItem.ruleVars, Val.vars_ren]

/-- **A covering survives the renaming**, both the covered variable and the constraint's own. -/
theorem xCovers_ren (ρ : Ren S α) {Γ : XSystem S α ι} {p x : Sigma α} (h : XCovers Γ p x) :
    XCovers (xRen ρ Γ) ⟨p.1, ρ p.1 p.2⟩ ⟨x.1, ρ x.1 x.2⟩ := by
  obtain ⟨it, hit, hd, hx⟩ := h
  refine ⟨XItem.ren ρ it, mem_xRen_of_mem hit, ?_, ?_⟩
  · rw [XItem.dedVar_ren, hd]
    rfl
  · rw [XItem.covered_ren]
    exact ⟨x, hx, rfl⟩

/-- **And so does `prop:inv_strat`'s condition on an environment rule.** Its first clause needs that
a renaming does not turn a non-variable into a variable; its second is the covering above, plus
`dedLevel` and `maxpar` being unchanged. -/
theorem xRuleOk_ren (hρ : ρ.Injective) {Γ : XSystem S α ι} {τ : S.Srt} {M : Term S α τ}
    {t : Val S α ι τ} (h : XRuleOk Γ M t) :
    XRuleOk (xRen ρ Γ) (M.subst ρ.toSubst) (Val.isubst (diag ρ.toSubst) t) := by
  refine ⟨fun y hy => ?_, fun x hx => ?_⟩
  · obtain ⟨y₀, rfl⟩ : ∃ y₀ : α τ, M = Term.var y₀ := by
      cases M with
      | var x => exact ⟨x, rfl⟩
      | app f hf ts => rw [Term.subst_app] at hy; exact absurd hy (by simp)
    obtain rfl : y = ρ τ y₀ := by
      rw [Term.subst_var, Ren.toSubst_apply, Term.var.injEq] at hy
      exact hy.symm
    rw [xPars_xRen]
    exact ⟨⟨τ, y₀⟩, h.1 y₀ rfl, rfl⟩
  · rw [Val.vars_ren] at hx
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    obtain ⟨p, hcov, hdisj⟩ := h.2 x₀ hx₀
    refine ⟨⟨p.1, ρ p.1 p.2⟩, xCovers_ren ρ hcov, ?_⟩
    rcases hdisj with hc | hc
    · exact Or.inl (by rw [Term.varFinset_ren']; exact Finset.mem_image_of_mem _ hc)
    · exact Or.inr (by rw [dedLevel_xRen hρ, maxpar_ren hρ]; exact hc)

/-- **Read at an item**, the environment rules being the `know` items. -/
theorem XItem.stratOk_ren (hρ : ρ.Injective) {Γ : XSystem S α ι} {it : XItem S α ι}
    (h : XItem.StratOk Γ it) : XItem.StratOk (xRen ρ Γ) (XItem.ren ρ it) := by
  cases it
  case know M t => exact xRuleOk_ren hρ h
  all_goals exact trivial

/-- **And at the whole system**, which is `prop:inv_strat`'s invariant renamed. -/
theorem xStrat_ren (hρ : ρ.Injective) {Γ : XSystem S α ι} (h : XStrat Γ) :
    XStrat (xRen ρ Γ) := by
  intro it hit
  obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
  exact XItem.stratOk_ren hρ (h jt hjt)

/-- **§4.1's kinds stay separated**: a first-order variable of a value is the renaming of one, and
the variables the renamed system introduces are the renamings of the ones it introduced. -/
theorem xSep_ren (hinv : RenInv ρ σ) {Γ : XSystem S α ι}
    (h : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ) :
    ∀ p ∈ xValVars (xRen ρ Γ), p ∉ xIntro (xRen ρ Γ) := by
  intro p hp
  rw [xValVars_xRen] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact not_mem_xIntro_ren hinv (h q hq)

variable [Kinds S]

/-- **And its recipes stay legal at the renamed system.** For an equation this is where the
binders matter: they are renamed too, so the set a recipe is read in is the renamed one. -/
theorem XItem.recipesOk_ren (ρ : Ren S α) {Γ : XSystem S α ι} {it : XItem S α ι}
    (h : XItem.RecipesOk Γ it) : XItem.RecipesOk (xRen ρ Γ) (XItem.ren ρ it) := by
  cases it
  case know M t => exact xRecipeOpen_ren h
  case solSo X M => exact xRecipeOpen_ren h
  case eqn Zs υ M N =>
    have himg : ∀ {υ' : S.Srt} {A : Term S α υ'},
        RecipeIn (xPars Γ ∪ xDed Γ ∪ {q | q ∈ Zs}) A →
        RecipeIn (xPars (xRen ρ Γ) ∪ xDed (xRen ρ Γ) ∪
            {q | q ∈ Zs.map fun r : Sigma α => (⟨r.1, ρ r.1 r.2⟩ : Sigma α)})
          (A.subst ρ.toSubst) := by
      intro υ' A hA
      refine ⟨pubTerm_ren ρ hA.1, ?_⟩
      have hz : (fun r : Sigma α => (⟨r.1, ρ r.1 r.2⟩ : Sigma α)) '' {q | q ∈ Zs}
          = {q | q ∈ Zs.map fun r : Sigma α => (⟨r.1, ρ r.1 r.2⟩ : Sigma α)} := by
        ext q
        simp [Set.mem_image, List.mem_map, eq_comm]
      rw [Term.varFinset_ren]
      refine (Set.image_mono hA.2).trans ?_
      rw [Set.image_union, Set.image_union, hz, xPars_xRen, xDed_xRen]
    exact ⟨himg h.1, himg h.2⟩
  all_goals exact trivial

/-- **So a well-formed system has a well-formed renaming.** The induction is the one
well-formedness is built by, each `snoc` clause read through the image. -/
theorem xSysWF_ren (hinv : RenInv ρ σ) {Γ : XSystem S α ι} (h : XSysWF Γ) :
    XSysWF (xRen ρ Γ) := by
  induction h with
  | nil => exact .nil
  | @snoc Δ it h hb hv hr ih =>
    simp only [xRen_append, xRen_cons, xRen_nil]
    refine XSysWF.snoc ih (fun p hp => ?_) ?_ (XItem.recipesOk_ren ρ hr)
    · rw [XItem.intro_ren] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact not_mem_xIntro_ren hinv (hb q hq)
    · rw [XItem.ruleVars_ren, xCovered_xRen]
      exact Set.image_mono hv

end WFRen



/-! ## Two fresh copies of a rule

§4.1 asks the rules that read a rewrite rule — `Narrowing`, `Project` and the two `Context`
rules — to read a *fresh instance* of one, a "fresh rule drawn from `R`". A
derivation picks one copy and an enumerator mints another, so their steps are the same step only up
to the renaming **between the two copies** — and that renaming has to leave the system alone, or the
rest of the derivation would not replay under it.

It does, and for the reason the convention is stated: both copies are injective on the rule's
variables and both land outside the system, so the map taking one to the other is injective on a
finite set of variables the system does not contain, and `exists_renInv_of_injOn_fix` extends it to
an invertible renaming that fixes everything else — the system included.
-/

section Match

/-- **Two injective families of fresh names differ by an invertible renaming that fixes what they
avoid.** This is the one argument §4.1's conventions are spent on, and the three rules that read a
fresh copy of a rewrite rule spend it twice: once between the two copies of the rule, and once
between the two families of names the `Context` rules' block binds. -/
theorem exists_renInv_match {β : Type} (W : Finset β) (srt : β → S.Srt)
    (u v : (b : β) → α (srt b)) (V : Set (Sigma α))
    (huinj : ∀ b ∈ W, ∀ c ∈ W, (⟨srt b, u b⟩ : Sigma α) = ⟨srt c, u c⟩ → b = c)
    (hvinj : ∀ b ∈ W, ∀ c ∈ W, (⟨srt b, v b⟩ : Sigma α) = ⟨srt c, v c⟩ → b = c)
    (huV : ∀ b ∈ W, (⟨srt b, u b⟩ : Sigma α) ∉ V)
    (hvV : ∀ b ∈ W, (⟨srt b, v b⟩ : Sigma α) ∉ V) :
    ∃ ρ σ : Ren S α, RenInv ρ σ ∧ (∀ p ∈ V, ρ p.1 p.2 = p.2) ∧
      ∀ b ∈ W, ρ (srt b) (u b) = v b := by
  classical
  set U : Finset (Sigma α) := W.image fun b => (⟨srt b, u b⟩ : Sigma α) with hU
  have hmemU : ∀ p : Sigma α, p ∈ U ↔ ∃ b ∈ W, p = (⟨srt b, u b⟩ : Sigma α) := by
    intro p
    rw [hU, Finset.mem_image]
    exact ⟨fun ⟨b, hb, hbe⟩ => ⟨b, hb, hbe.symm⟩, fun ⟨b, hb, hbe⟩ => ⟨b, hb, hbe.symm⟩⟩
  have hex : ∀ p : Sigma α, ∃ y : α p.1, ∀ b ∈ W, p = (⟨srt b, u b⟩ : Sigma α) →
      (⟨p.1, y⟩ : Sigma α) = ⟨srt b, v b⟩ := by
    intro p
    by_cases hp : ∃ b ∈ W, p = (⟨srt b, u b⟩ : Sigma α)
    · obtain ⟨b, hb, rfl⟩ := hp
      refine ⟨v b, fun c hc hce => ?_⟩
      obtain rfl : b = c := huinj b hb c hc hce
      rfl
    · exact ⟨p.2, fun b hb hbe => absurd ⟨b, hb, hbe⟩ hp⟩
  choose f hf using hex
  obtain ⟨ρ, σ, hinv, hagree, hfix⟩ :=
    exists_renInv_of_injOn_fix U f (by
      intro p hp q hq _ hpq
      obtain ⟨b, hb, rfl⟩ := (hmemU p).mp hp
      obtain ⟨c, hc, rfl⟩ := (hmemU q).mp hq
      rw [hf _ b hb rfl, hf _ c hc rfl] at hpq
      obtain rfl : b = c := hvinj b hb c hc hpq
      rfl)
  refine ⟨ρ, σ, hinv, fun p hp => hfix p (fun hc => ?_) (fun q hq hqe => ?_), fun b hb => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := (hmemU p).mp hc
    exact huV b hb hp
  · obtain ⟨c, hc, rfl⟩ := (hmemU q).mp hq
    rw [hf _ c hc rfl] at hqe
    exact hvV c hc (hqe ▸ hp)
  · have h1 := hagree _ ((hmemU _).mpr ⟨b, hb, rfl⟩)
    have h2 := hf (⟨srt b, u b⟩ : Sigma α) b hb rfl
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h2
    rw [h1, h2]

end Match

section Copies

variable [DecidableEq (Sigma α)]

/-- **Two injective copies of a rule's left side, both fresh for the system, differ by an invertible
renaming that fixes the system** — `exists_renInv_match` read at the copies' own variables. -/
theorem exists_renInv_copies {Γ : XSystem S α ι} {τ₀ : S.Srt} {l₀ : Term S α τ₀}
    {κ ν : Subst S α α} (hκ : IsRen κ) (hκinj : InjOnVars κ l₀)
    (hκfresh : ∀ p ∈ (l₀.subst κ).varFinset, p ∉ xVars Γ)
    (hν : IsRen ν) (hνinj : InjOnVars ν l₀)
    (hνfresh : ∀ p ∈ (l₀.subst ν).varFinset, p ∉ xVars Γ) :
    ∃ ρ σ : Ren S α, RenInv ρ σ ∧ (∀ p ∈ xVars Γ, ρ p.1 p.2 = p.2) ∧
      ∀ (υ : S.Srt) (x : α υ), (⟨υ, x⟩ : Sigma α) ∈ l₀.varFinset →
        (κ υ x).subst ρ.toSubst = ν υ x := by
  classical
  choose k hk using hκ
  choose m hm using hν
  -- a copy's variables are the ones its images use
  have hvars : ∀ (θ : Subst S α α) (g : ∀ τ : S.Srt, α τ → α τ),
      (∀ (τ : S.Srt) (x : α τ), θ τ x = Term.var (g τ x)) →
      ∀ p ∈ l₀.varFinset, (⟨p.1, g p.1 p.2⟩ : Sigma α) ∈ (l₀.subst θ).varFinset := by
    intro θ g hg p hp
    rw [Term.varFinset_subst]
    exact Finset.mem_biUnion.mpr ⟨p, hp, by rw [hg]; simp⟩
  -- the two families are injective on them, each copy being
  have hinjof : ∀ (g : ∀ τ : S.Srt, α τ → α τ) (θ : Subst S α α),
      (∀ (τ : S.Srt) (x : α τ), θ τ x = Term.var (g τ x)) → InjOnVars θ l₀ →
      ∀ b ∈ l₀.varFinset, ∀ c ∈ l₀.varFinset,
      (⟨b.1, g b.1 b.2⟩ : Sigma α) = ⟨c.1, g c.1 c.2⟩ → b = c := by
    intro g θ hg hθ b hb c hc hbc
    obtain ⟨τ₁, x⟩ := b
    obtain ⟨τ₂, y⟩ := c
    simp only [Sigma.mk.injEq] at hbc ⊢
    obtain ⟨rfl, hbc⟩ := hbc
    exact ⟨rfl, heq_of_eq (hθ τ₁ x y hb hc (by rw [hg, hg, eq_of_heq hbc]))⟩
  obtain ⟨ρ, σ, hinv, hfixΓ, hmatch⟩ :=
    exists_renInv_match l₀.varFinset (fun p => p.1) (fun p => k p.1 p.2) (fun p => m p.1 p.2)
      (xVars Γ) (hinjof k κ hk hκinj) (hinjof m ν hm hνinj)
      (fun b hb => hκfresh _ (hvars κ k hk b hb)) (fun b hb => hνfresh _ (hvars ν m hm b hb))
  refine ⟨ρ, σ, hinv, hfixΓ, fun υ x hx => ?_⟩
  rw [hk, Term.subst_var, Ren.toSubst_apply, hmatch (⟨υ, x⟩ : Sigma α) hx, hm]

end Copies

end Procedure
