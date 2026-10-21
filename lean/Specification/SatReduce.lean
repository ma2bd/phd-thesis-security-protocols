import Specification.Access
import Specification.Replay

/-!
# `prop:sat_reduc_access`: satisfiability reduces to reachability

`prop:sat_reduc_access` is the converse of `th:dec_access`: an intruder constraint system `Σ` can be
read as a *process* `P(Σ)` which reaches the private channel `bad` exactly when `Σ` is satisfiable.
The process runs through the items of `Σ` in order: a deducibility constraint becomes an input
`c(x)` on a public channel, a frame entry `w ▷ t` an output `c̄⟨t⟩`, an equation a test, a
disequality a test taken the other way, and the whole ends with `bad⟨⟩`.

A run of `P(Σ)` in the symbolic semantics rebuilds `Σ` — but not on the nose. The rules (recv) and
(send) of `tab:sem_symb` choose their own variables for the message the attacker sends and for the
*channel* it uses, so the system the run builds is `Σ` renamed (`lem:renom_sem_symb`, in
`Specification/SymbRename.lean`) and interleaved with a constraint `Z ▷? z`, `z =ᴱ? c` per input and
per output. This file therefore starts with what that interleaving costs: inserting, in the middle
of a system, a deducibility constraint on a fresh variable together with the demand that its recipe
be a fixed closed public term leaves satisfiability alone (`satisfiable_insert_chanPair`) — the
recipe is the term itself, and nothing else can see the variable.
-/

namespace Specification

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## Inserting the constraint on a channel -/

section Insert

/-- What the rules (recv) and (send) ask of the channel: a recipe for it. -/
def chanPair {τ : S.Srt} (z : α τ) (u : Val S α ι τ) : CSystem S α ι :=
  [Item.ded z, Item.eq (fun _ => Term.var z) u]

@[simp] theorem csPars_chanPair {τ : S.Srt} (z : α τ) (u : Val S α ι τ) :
    csPars (chanPair z u) = ∅ := by
  simp [chanPair, csPars, Item.par]

@[simp] theorem csBound_chanPair {τ : S.Srt} (z : α τ) (u : Val S α ι τ) :
    csBound (chanPair z u) = {p | p = ⟨τ, z⟩} := by
  ext p
  simp [chanPair, csBound, Item.bound, eq_comm]

section Fo

variable [DecidableEq (Sigma α)]

/-- The first-order solution does not see the inserted constraint, at any variable other than
the one it binds: the constraint publishes nothing, and no later item mentions that variable. -/
theorem fo_insert_chanPair {Γ : CSystem S α ι} {τ : S.Srt} {z : α τ} {u : Val S α ι τ} :
    ∀ {Δ : CSystem S α ι} {θ : Subst S α α}, (⟨τ, z⟩ : Sigma α) ∉ csBound Δ →
      (∀ it ∈ Δ, (⟨τ, z⟩ : Sigma α) ∉ Item.varSet it) →
      (∀ (υ : S.Srt) (v : α υ), (⟨υ, v⟩ : Sigma α) ∈ csDed Δ →
        (⟨τ, z⟩ : Sigma α) ∉ (θ υ v).varFinset) →
      ∀ (υ : S.Srt) (v : α υ), (⟨υ, v⟩ : Sigma α) ≠ ⟨τ, z⟩ →
        fo θ ((Γ ++ chanPair z u) ++ Δ) υ v = fo θ (Γ ++ Δ) υ v := by
  intro Δ
  induction Δ using List.reverseRecOn with
  | nil =>
    intro θ _ _ _ υ v hv
    have hchan : Γ ++ chanPair z u = (Γ ++ [Item.ded z]) ++
        [Item.eq (fun _ => Term.var z) u] := by simp [chanPair]
    simp only [List.append_nil, hchan, fo_append_eq, fo_append_ded]
    rw [updSubst_of_ne _ _ _ _ hv]
  | append_singleton Δ it ih =>
    intro θ hzb hzv hzθ υ v hv
    have hzbΔ : (⟨τ, z⟩ : Sigma α) ∉ csBound Δ := fun hc => hzb (by simp [hc])
    have hzvΔ : ∀ it' ∈ Δ, (⟨τ, z⟩ : Sigma α) ∉ Item.varSet it' :=
      fun it' hit' => hzv it' (by simp [hit'])
    have hzθΔ : ∀ (υ' : S.Srt) (v' : α υ'), (⟨υ', v'⟩ : Sigma α) ∈ csDed Δ →
        (⟨τ, z⟩ : Sigma α) ∉ (θ υ' v').varFinset := fun υ' v' hv' => hzθ υ' v' (by simp [hv'])
    have hih := ih (θ := θ) hzbΔ hzvΔ hzθΔ
    have hassoc : (Γ ++ chanPair z u) ++ (Δ ++ [it]) = ((Γ ++ chanPair z u) ++ Δ) ++ [it] := by
      simp
    have hassoc' : Γ ++ (Δ ++ [it]) = (Γ ++ Δ) ++ [it] := by simp
    rw [hassoc, hassoc']
    cases it with
    | pub w t =>
      have hvals : Val.isubst (fo θ ((Γ ++ chanPair z u) ++ Δ)) t
          = Val.isubst (fo θ (Γ ++ Δ)) t := by
        refine Val.isubst_congr fun q hq => hih q.1 q.2 fun hc => ?_
        exact hzv (Item.pub w t) (by simp) (hc ▸ hq)
      rw [fo_append_pub, fo_append_pub, hvals]
      by_cases hw : (⟨υ, v⟩ : Sigma α) = ⟨_, w⟩
      · obtain ⟨rfl, hq⟩ := Sigma.ext_iff.mp hw
        obtain rfl := eq_of_heq hq
        rw [updSubst_self, updSubst_self]
      · rw [updSubst_of_ne _ _ _ _ hw, updSubst_of_ne _ _ _ _ hw]
        exact hih υ v hv
    | ded x =>
      have hrec : dsubst (fo θ ((Γ ++ chanPair z u) ++ Δ)) (θ _ x)
          = dsubst (fo θ (Γ ++ Δ)) (θ _ x) := by
        refine dsubst_congr fun υ' y hy => hih υ' y fun hc => ?_
        exact hzθ _ x (by simp [csDed_ded]) (hc ▸ hy)
      rw [fo_append_ded, fo_append_ded, hrec]
      by_cases hw : (⟨υ, v⟩ : Sigma α) = ⟨_, x⟩
      · obtain ⟨rfl, hq⟩ := Sigma.ext_iff.mp hw
        obtain rfl := eq_of_heq hq
        rw [updSubst_self, updSubst_self]
      · rw [updSubst_of_ne _ _ _ _ hw, updSubst_of_ne _ _ _ _ hw]
        exact hih υ v hv
    | eq a b => rw [fo_append_eq, fo_append_eq]; exact hih υ v hv
    | neq a b => rw [fo_append_neq, fo_append_neq]; exact hih υ v hv

end Fo

section Sol

variable [Kinds S] [DecidableEq (Sigma α)] {E : Rules S α} {θ : Subst S α α}

/-- The recipes of a solution are written over the parameters of the system. -/
theorem Sol.recipe_varFinset : ∀ {Γ : CSystem S α ι}, Sol E Γ θ →
    ∀ {τ : S.Srt} {x : α τ}, (⟨τ, x⟩ : Sigma α) ∈ csDed Γ →
      ↑(θ τ x).varFinset ⊆ csPars Γ := by
  intro Γ
  induction Γ using List.reverseRecOn with
  | nil => intro _ _ _ hx; simp at hx
  | append_singleton Γ it ih =>
    intro h τ x hx
    obtain ⟨hΓ, hit⟩ := Sol_snoc.mp h
    have hmono : csPars Γ ⊆ csPars (Γ ++ [it]) := by
      simp only [csPars_append]
      exact Set.subset_union_left
    rw [csDed, List.map_append, Set.mem_ofPred_eq, List.mem_append] at hx
    rcases hx with hc | hc
    · exact (ih hΓ hc).trans hmono
    · obtain ⟨it', hit', hd⟩ := List.mem_map.mp hc
      rw [List.mem_singleton.mp hit'] at hd
      cases it with
      | pub w t => simp [Item.dedVar] at hd
      | ded x' =>
        simp only [Item.dedVar, Option.some.injEq] at hd
        obtain ⟨rfl, hq⟩ := Sigma.ext_iff.mp hd
        obtain rfl := eq_of_heq hq
        rw [ItemOk] at hit
        exact hit.2.trans hmono
      | eq a b => simp [Item.dedVar] at hd
      | neq a b => simp [Item.dedVar] at hd

/-- **Inserting a channel constraint**: the system with the constraint asks exactly what the
system without it asks, together with a recipe for the channel. -/
theorem Sol_insert_chanPair_iff {Γ : CSystem S α ι} {τ : S.Srt} {z : α τ}
    {cU : Val S α ι τ} (hcl : Val.Closed cU) :
    ∀ {Δ : CSystem S α ι} {θ : Subst S α α}, (⟨τ, z⟩ : Sigma α) ∉ csBound Δ →
      (∀ it ∈ Δ, (⟨τ, z⟩ : Sigma α) ∉ Item.varSet it) →
      (∀ (υ : S.Srt) (v : α υ), (⟨υ, v⟩ : Sigma α) ∈ csDed Δ →
        (⟨τ, z⟩ : Sigma α) ∉ (θ υ v).varFinset) →
      (Sol E ((Γ ++ chanPair z cU) ++ Δ) θ ↔
        Sol E (Γ ++ Δ) θ ∧ Recipe Γ (θ τ z) ∧
          Val.Eqv E (dsubst (fo θ Γ) (θ τ z)) cU) := by
  intro Δ
  induction Δ using List.reverseRecOn with
  | nil =>
    intro θ _ _ _
    have hchan : Γ ++ chanPair z cU = (Γ ++ [Item.ded z]) ++
        [Item.eq (fun _ => Term.var z) cU] := by simp [chanPair]
    rw [List.append_nil, hchan, Sol_snoc, Sol_snoc, ItemOk, ItemOk, isubst_var,
      Val.isubst_closed hcl, fo_append_ded, updSubst_self, List.append_nil]
    exact and_assoc
  | append_singleton Δ it ih =>
    intro θ hzb hzv hzθ
    have hzbΔ : (⟨τ, z⟩ : Sigma α) ∉ csBound Δ := fun hc => hzb (by simp [hc])
    have hzvΔ : ∀ it' ∈ Δ, (⟨τ, z⟩ : Sigma α) ∉ Item.varSet it' :=
      fun it' hit' => hzv it' (by simp [hit'])
    have hzθΔ : ∀ (υ' : S.Srt) (v' : α υ'), (⟨υ', v'⟩ : Sigma α) ∈ csDed Δ →
        (⟨τ, z⟩ : Sigma α) ∉ (θ υ' v').varFinset := fun υ' v' hv' => hzθ υ' v' (by simp [hv'])
    have hfo := fo_insert_chanPair (Γ := Γ) (u := cU) hzbΔ hzvΔ hzθΔ
    have hassoc : (Γ ++ chanPair z cU) ++ (Δ ++ [it])
        = ((Γ ++ chanPair z cU) ++ Δ) ++ [it] := by simp
    have hassoc' : Γ ++ (Δ ++ [it]) = (Γ ++ Δ) ++ [it] := by simp
    have hitem : ItemOk E θ ((Γ ++ chanPair z cU) ++ Δ) it ↔
        ItemOk E θ (Γ ++ Δ) it := by
      have hpars : csPars ((Γ ++ chanPair z cU) ++ Δ) = csPars (Γ ++ Δ) := by
        simp [csPars_append]
      cases it with
      | pub w t => exact Iff.rfl
      | ded x =>
        rw [ItemOk, ItemOk, Recipe, Recipe, hpars]
      | eq a b =>
        have ha : Val.isubst (fo θ ((Γ ++ chanPair z cU) ++ Δ)) a
            = Val.isubst (fo θ (Γ ++ Δ)) a :=
          Val.isubst_congr fun q hq => hfo q.1 q.2 fun hc =>
            hzv (Item.eq a b) (by simp) (hc ▸ Or.inl hq)
        have hb : Val.isubst (fo θ ((Γ ++ chanPair z cU) ++ Δ)) b
            = Val.isubst (fo θ (Γ ++ Δ)) b :=
          Val.isubst_congr fun q hq => hfo q.1 q.2 fun hc =>
            hzv (Item.eq a b) (by simp) (hc ▸ Or.inr hq)
        rw [ItemOk, ItemOk, ha, hb]
      | neq a b =>
        have ha : Val.isubst (fo θ ((Γ ++ chanPair z cU) ++ Δ)) a
            = Val.isubst (fo θ (Γ ++ Δ)) a :=
          Val.isubst_congr fun q hq => hfo q.1 q.2 fun hc =>
            hzv (Item.neq a b) (by simp) (hc ▸ Or.inl hq)
        have hb : Val.isubst (fo θ ((Γ ++ chanPair z cU) ++ Δ)) b
            = Val.isubst (fo θ (Γ ++ Δ)) b :=
          Val.isubst_congr fun q hq => hfo q.1 q.2 fun hc =>
            hzv (Item.neq a b) (by simp) (hc ▸ Or.inr hq)
        rw [ItemOk, ItemOk, ha, hb]
    rw [hassoc, hassoc', Sol_snoc, Sol_snoc, ih hzbΔ hzvΔ hzθΔ, hitem]
    tauto

/-- **Inserting a channel constraint leaves satisfiability alone**: the attacker's recipe for
the channel is the channel itself, and no other item can see the variable it uses. -/
theorem satisfiable_insert_chanPair {Γ Δ : CSystem S α Unit} {τ : S.Srt} {z : α τ}
    {cU : Val S α Unit τ} (hpub : Val.Pub cU) (hcl : Val.Closed cU)
    (hzΓ : (⟨τ, z⟩ : Sigma α) ∉ csBound Γ) (hzb : (⟨τ, z⟩ : Sigma α) ∉ csBound Δ)
    (hzv : ∀ it ∈ Δ, (⟨τ, z⟩ : Sigma α) ∉ Item.varSet it) :
    Satisfiable E ((Γ ++ chanPair z cU) ++ Δ) ↔ Satisfiable E (Γ ++ Δ) := by
  classical
  have hpars : csPars ((Γ ++ chanPair z cU) ++ Δ) = csPars (Γ ++ Δ) := by
    simp [csPars_append]
  have hzpars : (⟨τ, z⟩ : Sigma α) ∉ csPars (Γ ++ Δ) := by
    simp only [csPars_append, Set.mem_union, not_or]
    exact ⟨fun hc => hzΓ (csPars_subset_csBound _ hc),
      fun hc => hzb (csPars_subset_csBound _ hc)⟩
  have hzded : (⟨τ, z⟩ : Sigma α) ∉ csDed (Γ ++ Δ) := by
    simp only [csDed_append, Set.mem_union, not_or]
    exact ⟨fun hc => hzΓ (csDed_subset_csBound _ hc),
      fun hc => hzb (csDed_subset_csBound _ hc)⟩
  have hrecM : Recipe Γ (cU ()) := ⟨hpub (), by simp [hcl ()]⟩
  constructor
  · rintro ⟨θ, hθ⟩
    have hzθ : ∀ (υ : S.Srt) (v : α υ), (⟨υ, v⟩ : Sigma α) ∈ csDed Δ →
        (⟨τ, z⟩ : Sigma α) ∉ (θ υ v).varFinset := by
      intro υ v hv hc
      have hsub := hθ.recipe_varFinset (τ := υ) (x := v) (by simp [hv])
      rw [hpars] at hsub
      exact hzpars (hsub hc)
    exact ⟨θ, ((Sol_insert_chanPair_iff hcl hzb hzv hzθ).mp hθ).1⟩
  · rintro ⟨θ, hθ⟩
    refine ⟨updRecipe θ z (cU ()), ?_⟩
    have hagree : ∀ (υ : S.Srt) (v : α υ), (⟨υ, v⟩ : Sigma α) ∈ csDed (Γ ++ Δ) →
        θ υ v = updRecipe θ z (cU ()) υ v := by
      intro υ v hv
      rw [updRecipe_of_ne _ _ _ _ fun hc => hzded (hc ▸ hv)]
    have hθ' : Sol E (Γ ++ Δ) (updRecipe θ z (cU ())) := (Sol_congr hagree).mp hθ
    have hzθ : ∀ (υ : S.Srt) (v : α υ), (⟨υ, v⟩ : Sigma α) ∈ csDed Δ →
        (⟨τ, z⟩ : Sigma α) ∉ (updRecipe θ z (cU ()) υ v).varFinset := by
      intro υ v hv hc
      rw [← hagree υ v (by simp [hv])] at hc
      exact hzpars (hθ.recipe_varFinset (τ := υ) (x := v) (by simp [hv]) hc)
    refine (Sol_insert_chanPair_iff hcl hzb hzv hzθ).mpr ⟨hθ', ?_, ?_⟩
    · rw [updRecipe_self]
      exact hrecM
    · rw [updRecipe_self]
      intro i
      have hval : dsubst (fo (updRecipe θ z (cU ())) Γ) (cU ()) = fun _ => cU () :=
        funext fun _ => subst_eq_self_of_varFinset_empty (hcl ()) _
      rw [hval]
      exact .refl _

end Sol

end Insert

/-! ## Regularity under renaming and insertion -/

theorem VRen.onSig_symm (r : VRen α) (p : Sigma α) : r.onSig ((VRen.symm r).onSig p) = p := by
  obtain ⟨τ, x⟩ := p
  exact congrArg (fun a => (⟨τ, a⟩ : Sigma α)) ((r τ).apply_symm_apply x)

section WF

variable [DecidableEq (Sigma α)]

@[simp] theorem mem_varSet_vren {r : VRen α} {it : Item S α ι} {p : Sigma α} :
    r.onSig p ∈ Item.varSet (Item.vren r it) ↔ p ∈ Item.varSet it := by
  have hval : ∀ {υ : S.Srt} (u : Val S α ι υ),
      r.onSig p ∈ Val.vars (Val.vren r u) ↔ p ∈ Val.vars u := by
    intro υ u
    simp only [Val.vars, Set.mem_iUnion, Finset.mem_coe, Val.vren_apply, varFinset_vren,
      Finset.mem_image]
    constructor
    · rintro ⟨i, q, hq, hqp⟩
      exact ⟨i, by rwa [r.onSig_injective hqp] at hq⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, p, hi, rfl⟩
  cases it with
  | pub w t => exact hval t
  | ded x => exact Iff.rfl
  | eq u v => exact or_congr (hval u) (hval v)
  | neq u v => exact or_congr (hval u) (hval v)

/-- Renaming a system preserves the regularity conditions. -/
theorem SysWF.vren (r : VRen α) : ∀ {Γ : CSystem S α ι}, SysWF Γ → SysWF (csVren r Γ) := by
  intro Γ
  induction Γ using List.reverseRecOn with
  | nil => intro _; exact .nil
  | append_singleton Γ it ih =>
    intro h
    obtain ⟨hwf, hb, hv⟩ := h.snoc_inv
    rw [csVren_append, csVren_singleton]
    refine .snoc (ih hwf) (fun q hq => ?_) fun q hq => ?_
    · rw [Item.bound_vren] at hq
      obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp hq
      intro hc
      exact hb q' hq' (mem_csBound_vren.mp hc)
    · rw [← r.onSig_symm q] at hq ⊢
      rw [mem_varSet_vren] at hq
      exact mem_csDed_vren.mpr (hv hq)

/-- Inserting a channel constraint on a fresh variable preserves the regularity conditions. -/
theorem SysWF.insert_chanPair {Γ : CSystem S α ι} {τ : S.Srt} {z : α τ} {cV : Val S α ι τ}
    (hcV : Val.vars cV ⊆ csDed Γ) :
    ∀ {Δ : CSystem S α ι}, SysWF (Γ ++ Δ) → (⟨τ, z⟩ : Sigma α) ∉ csBound (Γ ++ Δ) →
      SysWF ((Γ ++ chanPair z cV) ++ Δ) := by
  intro Δ
  induction Δ using List.reverseRecOn with
  | nil =>
    intro h hz
    rw [List.append_nil] at h hz ⊢
    have hchan : Γ ++ chanPair z cV = (Γ ++ [Item.ded z]) ++
        [Item.eq (fun _ => Term.var z) cV] := by simp [chanPair]
    rw [hchan]
    refine .snoc (.snoc h (fun q hq => ?_) (by simp [Item.varSet])) (by simp [Item.bound])
      fun q hq => ?_
    · rw [Item.bound, Option.some.injEq] at hq
      exact hq ▸ hz
    · simp only [Item.varSet, Set.mem_union, Val.vars, Set.mem_iUnion, Finset.mem_coe,
        Term.varFinset_var, Finset.mem_singleton] at hq
      rcases hq with ⟨_, rfl⟩ | hq
      · simp [csDed_append, csDed_ded]
      · exact csDed_mono (hcV (by simpa [Val.vars] using hq))
  | append_singleton Δ it ih =>
    intro h hz
    have hassoc : Γ ++ (Δ ++ [it]) = (Γ ++ Δ) ++ [it] := by simp
    rw [hassoc] at h hz
    obtain ⟨hwf, hb, hv⟩ := h.snoc_inv
    have hzΔ : (⟨τ, z⟩ : Sigma α) ∉ csBound (Γ ++ Δ) := fun hc => hz (by
      rw [csBound_append]
      exact Or.inl hc)
    have hassoc' : (Γ ++ chanPair z cV) ++ (Δ ++ [it]) = ((Γ ++ chanPair z cV) ++ Δ) ++ [it] := by
      simp
    rw [hassoc']
    refine .snoc (ih hwf hzΔ) (fun q hq hc => ?_) fun q hq => ?_
    · simp only [csBound_append, Set.mem_union, csBound_chanPair, Set.mem_ofPred_eq] at hc
      rcases hc with (hc | rfl) | hc
      · exact hb q hq (by simp [csBound_append, hc])
      · exact hz (by
          rw [csBound_append]
          exact Or.inr (List.mem_map.mpr ⟨it, by simp, hq⟩))
      · exact hb q hq (by simp [csBound_append, hc])
    · have := hv hq
      simp only [csDed_append, Set.mem_union] at this ⊢
      tauto

end WF


theorem onSig_eq_self {r : VRen α} {p : Sigma α} (hfix : r p.1 p.2 = p.2) : r.onSig p = p := by
  rw [VRen.onSig, hfix]

theorem not_mem_csDed_vren {r : VRen α} {Γ : CSystem S α ι} {p : Sigma α}
    (hfix : r p.1 p.2 = p.2) (hp : p ∉ csDed Γ) : p ∉ csDed (csVren r Γ) := by
  classical
  exact fun hc => hp (mem_csDed_vren.mp (by rwa [onSig_eq_self hfix]))

theorem not_mem_csBound_vren {r : VRen α} {Γ : CSystem S α ι} {p : Sigma α}
    (hfix : r p.1 p.2 = p.2) (hp : p ∉ csBound Γ) : p ∉ csBound (csVren r Γ) := by
  classical
  exact fun hc => hp (mem_csBound_vren.mp (by rwa [onSig_eq_self hfix]))

theorem not_mem_varSet_vren [DecidableEq (Sigma α)] {r : VRen α} {it : Item S α ι}
    {p : Sigma α} (hfix : r p.1 p.2 = p.2) (hp : p ∉ Item.varSet it) :
    p ∉ Item.varSet (Item.vren r it) :=
  fun hc => hp (mem_varSet_vren.mp (by rwa [onSig_eq_self hfix]))

/-! ## The process of a system -/

section AccProc

variable {τc τb : S.Srt} {cV : Val S α Unit τc} {badV : Val S α Unit τb}

/-- `P(Σ)`: the process that runs through the items of `Σ` in order — an input on the public
channel for each deducibility constraint, an output for each entry of the frame, a test for
each equation and each disequality — and emits on `bad` once they are all done. -/
def accProc (cV : Val S α Unit τc) (badV : Val S α Unit τb) :
    CSystem S α Unit → Proc S α Unit
  | [] => .output badV badV .nil
  | Item.ded x :: rest => .input cV x (accProc cV badV rest)
  | Item.pub _ t :: rest => .output cV t (accProc cV badV rest)
  | Item.eq u v :: rest => .ite u v (accProc cV badV rest) .nil
  | Item.neq u v :: rest => .ite u v .nil (accProc cV badV rest)

@[simp] theorem accProc_nil : accProc cV badV [] = .output badV badV .nil := rfl

@[simp] theorem accProc_ded {τ : S.Srt} (x : α τ) (rest : CSystem S α Unit) :
    accProc cV badV (Item.ded x :: rest) = .input cV x (accProc cV badV rest) := rfl

@[simp] theorem accProc_pub {τ : S.Srt} (w : α τ) (t : Val S α Unit τ)
    (rest : CSystem S α Unit) :
    accProc cV badV (Item.pub w t :: rest) = .output cV t (accProc cV badV rest) := rfl

@[simp] theorem accProc_eq {τ : S.Srt} (u v : Val S α Unit τ) (rest : CSystem S α Unit) :
    accProc cV badV (Item.eq u v :: rest) = .ite u v (accProc cV badV rest) .nil := rfl

@[simp] theorem accProc_neq {τ : S.Srt} (u v : Val S α Unit τ) (rest : CSystem S α Unit) :
    accProc cV badV (Item.neq u v :: rest) = .ite u v .nil (accProc cV badV rest) := rfl

theorem accProc_vren (r : VRen α) (hc : Val.vren r cV = cV) (hb : Val.vren r badV = badV) :
    ∀ Γ : CSystem S α Unit, (accProc cV badV Γ).vren r = accProc cV badV (csVren r Γ)
  | [] => by simp [csVren, hb]
  | Item.ded x :: rest => by
    simp only [accProc_ded, Proc.vren_input, hc, accProc_vren r hc hb rest]
    rfl
  | Item.pub w t :: rest => by
    simp only [accProc_pub, Proc.vren_output, hc, accProc_vren r hc hb rest]
    rfl
  | Item.eq u v :: rest => by
    simp only [accProc_eq, Proc.vren_ite, accProc_vren r hc hb rest, Proc.vren_nil]
    rfl
  | Item.neq u v :: rest => by
    simp only [accProc_neq, Proc.vren_ite, accProc_vren r hc hb rest, Proc.vren_nil]
    rfl

/-- The last sentence of the thesis' proof: the process is positive exactly when the system
is — a disequality becomes a test whose *then* branch is the rest of the run. -/
theorem positive_accProc_iff : ∀ Γ : CSystem S α Unit,
    (accProc cV badV Γ).Positive ↔ ∀ it ∈ Γ, ∀ (τ : S.Srt) (u v : Val S α Unit τ),
      it ≠ Item.neq u v
  | [] => by simp [Proc.Positive]
  | Item.ded x :: rest => by
    rw [accProc_ded, Proc.Positive, positive_accProc_iff rest]
    constructor
    · intro h it hit τ u v
      rcases List.mem_cons.mp hit with rfl | hit
      · simp
      · exact h it hit τ u v
    · exact fun h it hit => h it (List.mem_cons_of_mem _ hit)
  | Item.pub w t :: rest => by
    rw [accProc_pub, Proc.Positive, positive_accProc_iff rest]
    constructor
    · intro h it hit τ u v
      rcases List.mem_cons.mp hit with rfl | hit
      · simp
      · exact h it hit τ u v
    · exact fun h it hit => h it (List.mem_cons_of_mem _ hit)
  | Item.eq u v :: rest => by
    rw [accProc_eq, Proc.Positive, positive_accProc_iff rest]
    constructor
    · rintro ⟨h, -⟩ it hit τ u' v'
      rcases List.mem_cons.mp hit with rfl | hit
      · simp
      · exact h it hit τ u' v'
    · exact fun h => ⟨fun it hit => h it (List.mem_cons_of_mem _ hit), rfl⟩
  | Item.neq u v :: rest => by
    rw [accProc_neq, Proc.Positive]
    constructor
    · rintro ⟨-, h⟩
      refine absurd h ?_
      cases rest with
      | nil => simp
      | cons it rest' => cases it <;> simp
    · intro h
      exact absurd rfl (h _ (List.mem_cons_self ..) _ u v)

section Subst

variable [DecidableEq (Sigma α)]

theorem Val.substVar_eq_vren {τ : S.Srt} {x y : α τ} {υ : S.Srt} (u : Val S α ι υ)
    (hy : (⟨τ, y⟩ : Sigma α) ∉ Val.vars u) :
    u.substVar x (fun _ => Term.var y) = Val.vren (VRen.swapVar x y) u := by
  funext i
  refine subst_congr_of_vars fun ν w hw => ?_
  by_cases hwx : (⟨ν, w⟩ : Sigma α) = ⟨τ, x⟩
  · obtain ⟨rfl, hq⟩ := Sigma.ext_iff.mp hwx
    obtain rfl := eq_of_heq hq
    rw [Term.substVar_self]
    simp [VRen.toSubst]
  · rw [Term.substVar_of_ne _ _ _ hwx]
    have hwy : (⟨ν, w⟩ : Sigma α) ≠ ⟨τ, y⟩ := fun hc =>
      hy (hc ▸ Set.mem_iUnion.mpr ⟨i, by simpa using hw⟩)
    simp only [VRen.toSubst, Term.var.injEq]
    exact (VRen.swapVar_of_ne x y w hwx hwy).symm

theorem Val.vars_eq_empty_of_closed {τ : S.Srt} {u : Val S α ι τ} (h : Val.Closed u) :
    Val.vars u = ∅ := by
  ext q
  simp only [Val.vars, Set.mem_iUnion, Finset.mem_coe, Set.mem_empty_iff_false, iff_false,
    not_exists]
  intro i hi
  rw [h i] at hi
  simp at hi

theorem accProc_substVar {τ : S.Srt} {x y : α τ} (hcV : Val.Closed cV)
    (hbadV : Val.Closed badV) :
    ∀ Γ : CSystem S α Unit, (⟨τ, x⟩ : Sigma α) ∉ csDed Γ →
      (⟨τ, y⟩ : Sigma α) ∉ csDed Γ → (∀ it ∈ Γ, (⟨τ, y⟩ : Sigma α) ∉ Item.varSet it) →
      (accProc cV badV Γ).substVar x (fun _ => Term.var y)
        = accProc cV badV (csVren (VRen.swapVar x y) Γ) := by
  have hcVs : cV.substVar x (fun _ => Term.var y) = cV := Val.substVar_eq_self hcV _ _
  intro Γ
  induction Γ with
  | nil =>
    intro _ _ _
    simp only [accProc_nil, Proc.substVar, Val.substVar_eq_self hbadV _ _, csVren_nil]
  | cons it rest ih =>
    intro hx hy hyv
    have hxr : (⟨τ, x⟩ : Sigma α) ∉ csDed rest := fun hc =>
      hx (List.mem_cons_of_mem _ hc)
    have hyr : (⟨τ, y⟩ : Sigma α) ∉ csDed rest := fun hc =>
      hy (List.mem_cons_of_mem _ hc)
    have hyvr : ∀ it' ∈ rest, (⟨τ, y⟩ : Sigma α) ∉ Item.varSet it' :=
      fun it' hit' => hyv it' (List.mem_cons_of_mem _ hit')
    have hih := ih hxr hyr hyvr
    have hval : ∀ {υ : S.Srt} (u : Val S α Unit υ), u.vars ⊆ Item.varSet it →
        u.substVar x (fun _ => Term.var y) = Val.vren (VRen.swapVar x y) u :=
      fun u hu => Val.substVar_eq_vren u fun hc => hyv it (List.mem_cons_self ..) (hu hc)
    cases it with
    | pub w t =>
      simp only [accProc_pub, Proc.substVar, hcVs, hih, csVren, List.map_cons, Item.vren,
        hval t (by simp [Item.varSet])]
    | ded v =>
      have hvx : (⟨_, v⟩ : Sigma α) ≠ ⟨τ, x⟩ := fun hc => hx (by
        rw [← hc]
        exact List.mem_cons_self ..)
      have hvy : (⟨_, v⟩ : Sigma α) ≠ ⟨τ, y⟩ := fun hc => hy (by
        rw [← hc]
        exact List.mem_cons_self ..)
      have hv : VRen.swapVar x y _ v = v := VRen.swapVar_of_ne x y v hvx hvy
      simp only [accProc_ded, Proc.substVar, hcVs, ite_eq_right hvx, hih, csVren,
        List.map_cons, Item.vren, hv]
    | eq u v =>
      simp only [accProc_eq, Proc.substVar, hih, csVren, List.map_cons, Item.vren,
        hval u (by simp [Item.varSet]), hval v (by simp [Item.varSet])]
    | neq u v =>
      simp only [accProc_neq, Proc.substVar, hih, csVren, List.map_cons, Item.vren,
        hval u (by simp [Item.varSet]), hval v (by simp [Item.varSet])]

end Subst

/-- The variables the process binds are exactly those the system asks a recipe for. -/
theorem boundVars_accProc : ∀ Γ : CSystem S α Unit,
    Proc.boundVars (accProc cV badV Γ) = csDed Γ
  | [] => by
    ext q
    simp [accProc_nil, Proc.boundVars, csDed]
  | Item.ded x :: rest => by
    ext q
    rw [accProc_ded, Proc.boundVars, boundVars_accProc rest]
    simp only [Set.mem_insert_iff, csDed, List.map_cons, List.mem_cons, Item.dedVar,
      Set.mem_ofPred_eq, Option.some.injEq]
  | Item.pub w t :: rest => by
    ext q
    rw [accProc_pub, Proc.boundVars, boundVars_accProc rest]
    simp [csDed, Item.dedVar]
  | Item.eq u v :: rest => by
    ext q
    rw [accProc_eq, Proc.boundVars, boundVars_accProc rest]
    simp [csDed, Item.dedVar, Proc.boundVars]
  | Item.neq u v :: rest => by
    ext q
    rw [accProc_neq, Proc.boundVars, boundVars_accProc rest]
    simp [csDed, Item.dedVar, Proc.boundVars]


end AccProc


section WFAux

variable [DecidableEq (Sigma α)]

theorem SysWF.prefix : ∀ {Γ Δ : CSystem S α ι}, SysWF (Γ ++ Δ) → SysWF Γ := by
  intro Γ Δ
  induction Δ using List.reverseRecOn with
  | nil =>
    intro h
    rwa [List.append_nil] at h
  | append_singleton Δ it ih =>
    intro h
    rw [← List.append_assoc] at h
    exact ih h.snoc_inv.1

theorem SysWF.bound_disjoint : ∀ {Γ Δ : CSystem S α ι}, SysWF (Γ ++ Δ) →
    ∀ p ∈ csBound Γ, p ∉ csBound Δ := by
  intro Γ Δ
  induction Δ using List.reverseRecOn with
  | nil =>
    intro _ p _ hc
    simp [csBound] at hc
  | append_singleton Δ it ih =>
    intro h p hp hc
    rw [← List.append_assoc] at h
    obtain ⟨hwf, hb, -⟩ := h.snoc_inv
    rw [csBound_append] at hc
    rcases hc with hc | hc
    · exact ih hwf p hp hc
    · obtain ⟨it', hit', hbd⟩ := List.mem_map.mp hc
      rw [List.mem_singleton.mp hit'] at hbd
      exact hb p hbd (by rw [csBound_append]; exact Or.inl hp)

end WFAux

/-- The variables the configuration of a process binds. -/
theorem boundVars_single {τ₀ : S.Srt} {cV badV : Val S α Unit τ₀} {N : Unit → Finset S.Op}
    {Γ : CSystem S α Unit} :
    PreConfig.boundVars (⟨N, accProc cV badV Γ ::ₘ 0, 0⟩ : PreConfig S α Unit) = csDed Γ := by
  ext q
  rw [PreConfig.mem_boundVars_iff]
  constructor
  · rintro (⟨R, hR, hq⟩ | ⟨R, hR, hq⟩)
    · have hR' : R ∈ accProc cV badV Γ ::ₘ (0 : Multiset (Proc S α Unit)) := hR
      rcases Multiset.mem_cons.mp hR' with rfl | hR'
      · rwa [boundVars_accProc] at hq
      · simp at hR'
    · have hR' : R ∈ (0 : Multiset (Proc S α Unit)) := hR
      simp at hR'
  · intro hq
    refine Or.inl ⟨accProc cV badV Γ, ?_, by rwa [boundVars_accProc]⟩
    change accProc cV badV Γ ∈ accProc cV badV Γ ::ₘ (0 : Multiset (Proc S α Unit))
    exact Multiset.mem_cons_self _ _

/-! ## Reaching the private channel -/

section Reach

/-- Reading a singleton multiset written as a cons. -/
theorem cons_eq_singleton {P Q : Proc S α ι} {s : Multiset (Proc S α ι)}
    (h : Q ::ₘ s = ({P} : Multiset (Proc S α ι))) : Q = P ∧ s = 0 := by
  have hQ : Q ∈ ({P} : Multiset (Proc S α ι)) := by
    rw [← h]
    exact Multiset.mem_cons_self _ _
  have hQP : Q = P := Multiset.mem_singleton.mp hQ
  subst hQP
  refine ⟨rfl, ?_⟩
  have : Q ::ₘ s = Q ::ₘ 0 := h
  exact (Multiset.cons_inj_right _).mp this

/-- A singleton is not a multiset of two processes or more. -/
theorem cons_cons_ne_singleton {P Q R : Proc S α ι} {s : Multiset (Proc S α ι)} :
    Q ::ₘ R ::ₘ s ≠ ({P} : Multiset (Proc S α ι)) := by
  intro h
  have := congrArg Multiset.card h
  simp at this

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op] {E : Rules S α}
variable {τb : S.Srt} {badV : Val S α Unit τb}

/-- A configuration about to emit on `bad`. -/
def EmitsOn (badV : Val S α Unit τb) (J : SymbConfig S α Unit) : Prop :=
  ∃ (υ : S.Srt) (t : Val S α Unit υ) (Q : Proc S α Unit),
    Proc.output badV t Q ∈ J.config.running

/-- `↓bad`: a symbolic run to a configuration about to emit on `bad`, whose constraints the
attacker can meet. -/
def ReachesBad (E : Rules S α) (badV : Val S α Unit τb) (J : SymbConfig S α Unit) : Prop :=
  ∃ J', SymbTransitions J J' ∧ EmitsOn badV J' ∧ Satisfiable E J'.sys

/-- A run only appends to the system. -/
theorem SymbTransition.sys_eq_append {J J' : SymbConfig S α ι} (h : SymbTransition J J') :
    ∃ D, J'.sys = J.sys ++ D := by
  cases h with
  | nil => exact ⟨[], by simp⟩
  | par => exact ⟨[], by simp⟩
  | repl => exact ⟨[], by simp⟩
  | comm => exact ⟨_, rfl⟩
  | test_true => exact ⟨_, rfl⟩
  | test_false => exact ⟨_, rfl⟩
  | new => exact ⟨[], by simp⟩
  | wait => exact ⟨[], by simp⟩
  | next => exact ⟨[], by simp⟩
  | recv => exact ⟨_, rfl⟩
  | send => exact ⟨_, rfl⟩

theorem SymbTransitions.sys_eq_append {J J' : SymbConfig S α ι} (h : SymbTransitions J J') :
    ∃ D, J'.sys = J.sys ++ D := by
  induction h with
  | refl => exact ⟨[], by simp⟩
  | tail _ hstep ih =>
    obtain ⟨D, hD⟩ := ih
    obtain ⟨D', hD'⟩ := hstep.sys_eq_append
    exact ⟨D ++ D', by rw [hD', hD, List.append_assoc]⟩

/-- Nothing moves once every process is gone. -/
theorem symbTransition_zero_inv {N : Unit → Finset S.Op} {Θ : CSystem S α Unit}
    {J' : SymbConfig S α Unit} (h : SymbTransition ⟨⟨N, 0, 0⟩, Θ⟩ J') : False := by
  generalize hJ : (⟨⟨N, 0, 0⟩, Θ⟩ : SymbConfig S α Unit) = J₀ at h
  have hrun : ∀ {Pe : Multiset (Proc S α Unit)} {Q : Proc S α Unit} {N' : Unit → Finset S.Op}
      {Pa : Multiset (Proc S α Unit)} {Γ : CSystem S α Unit},
      (⟨⟨N', Q ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α Unit) = J₀ → False := by
    intro Pe Q N' Pa Γ he
    have := congrArg (fun J => J.config.running) (he.trans hJ.symm)
    simp at this
  cases h with
  | @nil N' Pe Pa Γ => exact hrun rfl
  | @par N' Pe Pa P₁ Q₁ Γ => exact hrun rfl
  | @repl N' Pe Pa P₁ Γ => exact hrun rfl
  | @comm N' Pe Pa τ' υ' u' v' x' t' P₁ Q₁ Γ => exact hrun rfl
  | @test_true N' Pe Pa τ' u' v' P₁ Q₁ Γ => exact hrun rfl
  | @test_false N' Pe Pa τ' u' v' P₁ Q₁ Γ => exact hrun rfl
  | @new N' Pe Pa τ' x' P₁ Γ n hn hτ hfresh => exact hrun rfl
  | @wait N' Pe Pa P₁ Γ => exact hrun rfl
  | @next N' Pe Pa Γ hPa => exact hPa (by simpa using congrArg (fun J => J.config.waiting) hJ.symm)
  | @recv N' Pe Pa τ' υ' u' x' y' z' P₁ Γ hy hz hyz hyb hzb => exact hrun rfl
  | @send N' Pe Pa τ' υ' u' t' z' w' Q₁ Γ hz hw hzw hzb hwb => exact hrun rfl

theorem symbTransitions_zero_inv {N : Unit → Finset S.Op} {Θ : CSystem S α Unit}
    {J' : SymbConfig S α Unit} (h : SymbTransitions ⟨⟨N, 0, 0⟩, Θ⟩ J') :
    J' = ⟨⟨N, 0, 0⟩, Θ⟩ := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    rw [ih] at hstep
    exact absurd hstep (fun hc => symbTransition_zero_inv hc)

theorem not_reachesBad_zero {N : Unit → Finset S.Op} {Θ : CSystem S α Unit} :
    ¬ ReachesBad E badV (⟨⟨N, 0, 0⟩, Θ⟩ : SymbConfig S α Unit) := by
  rintro ⟨J', hrun, ⟨υ, t, Q, hQ⟩, -⟩
  rw [symbTransitions_zero_inv hrun] at hQ
  simp at hQ

/-- The step a single running process makes: the case of an input. -/
theorem input_step_inv {N : Unit → Finset S.Op} {Θ : CSystem S α Unit} {τ υ : S.Srt}
    {u : Val S α Unit τ} {x : α υ} {P : Proc S α Unit} {J' : SymbConfig S α Unit}
    (h : SymbTransition ⟨⟨N, Proc.input u x P ::ₘ 0, 0⟩, Θ⟩ J') :
    ∃ (y : α υ) (z : α τ), (⟨υ, y⟩ : Sigma α) ∉ csBound Θ ∧ (⟨τ, z⟩ : Sigma α) ∉ csBound Θ ∧
      (⟨υ, y⟩ : Sigma α) ≠ ⟨τ, z⟩ ∧
      (⟨υ, y⟩ : Sigma α) ∉ PreConfig.boundVars
        (⟨N, Proc.input u x P ::ₘ 0, 0⟩ : PreConfig S α Unit) ∧
      (⟨τ, z⟩ : Sigma α) ∉ PreConfig.boundVars
        (⟨N, Proc.input u x P ::ₘ 0, 0⟩ : PreConfig S α Unit) ∧
      J' = ⟨⟨N, P.substVar x (fun _ => Term.var y) ::ₘ 0, 0⟩,
        Θ ++ [Item.ded y, Item.ded z, Item.eq (fun _ => Term.var z) u]⟩ := by
  generalize hJ : (⟨⟨N, Proc.input u x P ::ₘ 0, 0⟩, Θ⟩ : SymbConfig S α Unit) = J₀ at h
  have hrun : ∀ {Pe : Multiset (Proc S α Unit)} {Q : Proc S α Unit} {N' : Unit → Finset S.Op}
      {Pa : Multiset (Proc S α Unit)} {Γ : CSystem S α Unit},
      (⟨⟨N', Q ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α Unit) = J₀ →
      Q ::ₘ Pe = ({Proc.input u x P} : Multiset (Proc S α Unit)) := by
    intro Pe Q N' Pa Γ he
    simpa using congrArg (fun J => J.config.running) (he.trans hJ.symm)
  cases h with
  | @nil N' Pe Pa Γ => exact absurd (cons_eq_singleton (hrun rfl)).1 (by simp)
  | @par N' Pe Pa P₁ Q₁ Γ => exact absurd (cons_eq_singleton (hrun rfl)).1 (by simp)
  | @repl N' Pe Pa P₁ Γ => exact absurd (cons_eq_singleton (hrun rfl)).1 (by simp)
  | @comm N' Pe Pa τ' υ' u' v' x' t' P₁ Q₁ Γ => exact absurd (hrun rfl) cons_cons_ne_singleton
  | @test_true N' Pe Pa τ' u' v' P₁ Q₁ Γ => exact absurd (cons_eq_singleton (hrun rfl)).1 (by simp)
  | @test_false N' Pe Pa τ' u' v' P₁ Q₁ Γ =>
    exact absurd (cons_eq_singleton (hrun rfl)).1 (by simp)
  | @new N' Pe Pa τ' x' P₁ Γ n hn hτ hfresh =>
    exact absurd (cons_eq_singleton (hrun rfl)).1 (by simp)
  | @wait N' Pe Pa P₁ Γ => exact absurd (cons_eq_singleton (hrun rfl)).1 (by simp)
  | @next N' Pe Pa Γ hPa =>
    exact (hPa (by simpa using congrArg (fun J => J.config.waiting) hJ.symm)).elim
  | @send N' Pe Pa τ' υ' u' t' z' w' Q₁ Γ hz hw hzw hzb hwb =>
    exact absurd (cons_eq_singleton (hrun rfl)).1 (by simp)
  | @recv N' Pe Pa τ' υ' u' x' y' z' P₁ Γ hy hz hyz hyb hzb =>
    obtain ⟨heq, rfl⟩ := cons_eq_singleton (hrun rfl)
    have hN : N' = N := by simpa using congrArg (fun J => J.config.names) hJ.symm
    have hΓ : Γ = Θ := by simpa using congrArg (fun J => J.sys) hJ.symm
    have hPa : Pa = 0 := by simpa using congrArg (fun J => J.config.waiting) hJ.symm
    subst hN
    subst hΓ
    subst hPa
    injection heq with hτ' hυ' hu' hx' hP'
    subst hτ'
    subst hυ'
    obtain rfl := eq_of_heq hu'
    obtain rfl := eq_of_heq hx'
    subst hP'
    exact ⟨y', z', hy, hz, hyz, hyb, hzb, rfl⟩

/-- The step a single running process makes: the case of an output. -/
theorem output_step_inv {N : Unit → Finset S.Op} {Θ : CSystem S α Unit} {τ υ : S.Srt}
    {u : Val S α Unit τ} {t : Val S α Unit υ} {Q : Proc S α Unit} {J' : SymbConfig S α Unit}
    (h : SymbTransition ⟨⟨N, Proc.output u t Q ::ₘ 0, 0⟩, Θ⟩ J') :
    ∃ (z : α τ) (w : α υ), (⟨τ, z⟩ : Sigma α) ∉ csBound Θ ∧ (⟨υ, w⟩ : Sigma α) ∉ csBound Θ ∧
      (⟨τ, z⟩ : Sigma α) ≠ ⟨υ, w⟩ ∧
      (⟨τ, z⟩ : Sigma α) ∉ PreConfig.boundVars
        (⟨N, Proc.output u t Q ::ₘ 0, 0⟩ : PreConfig S α Unit) ∧
      (⟨υ, w⟩ : Sigma α) ∉ PreConfig.boundVars
        (⟨N, Proc.output u t Q ::ₘ 0, 0⟩ : PreConfig S α Unit) ∧
      J' = ⟨⟨N, Q ::ₘ 0, 0⟩,
        Θ ++ [Item.ded z, Item.eq (fun _ => Term.var z) u, Item.pub w t]⟩ := by
  generalize hJ : (⟨⟨N, Proc.output u t Q ::ₘ 0, 0⟩, Θ⟩ : SymbConfig S α Unit) = J₀ at h
  have hrun : ∀ {Pe : Multiset (Proc S α Unit)} {R : Proc S α Unit} {N' : Unit → Finset S.Op}
      {Pa : Multiset (Proc S α Unit)} {Γ : CSystem S α Unit},
      (⟨⟨N', R ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α Unit) = J₀ →
      R ::ₘ Pe = ({Proc.output u t Q} : Multiset (Proc S α Unit)) := by
    intro Pe R N' Pa Γ he
    simpa using congrArg (fun J => J.config.running) (he.trans hJ.symm)
  cases h with
  | @nil N' Pe Pa Γ => exact absurd (cons_eq_singleton (hrun rfl)).1 (by simp)
  | @par N' Pe Pa P₁ Q₁ Γ => exact absurd (cons_eq_singleton (hrun rfl)).1 (by simp)
  | @repl N' Pe Pa P₁ Γ => exact absurd (cons_eq_singleton (hrun rfl)).1 (by simp)
  | @comm N' Pe Pa τ' υ' u' v' x' t' P₁ Q₁ Γ => exact absurd (hrun rfl) cons_cons_ne_singleton
  | @test_true N' Pe Pa τ' u' v' P₁ Q₁ Γ => exact absurd (cons_eq_singleton (hrun rfl)).1 (by simp)
  | @test_false N' Pe Pa τ' u' v' P₁ Q₁ Γ =>
    exact absurd (cons_eq_singleton (hrun rfl)).1 (by simp)
  | @new N' Pe Pa τ' x' P₁ Γ n hn hτ hfresh =>
    exact absurd (cons_eq_singleton (hrun rfl)).1 (by simp)
  | @wait N' Pe Pa P₁ Γ => exact absurd (cons_eq_singleton (hrun rfl)).1 (by simp)
  | @next N' Pe Pa Γ hPa =>
    exact (hPa (by simpa using congrArg (fun J => J.config.waiting) hJ.symm)).elim
  | @recv N' Pe Pa τ' υ' u' x' y' z' P₁ Γ hy hz hyz hyb hzb =>
    exact absurd (cons_eq_singleton (hrun rfl)).1 (by simp)
  | @send N' Pe Pa τ' υ' u' t' z' w' Q₁ Γ hz hw hzw hzb hwb =>
    obtain ⟨heq, rfl⟩ := cons_eq_singleton (hrun rfl)
    have hN : N' = N := by simpa using congrArg (fun J => J.config.names) hJ.symm
    have hΓ : Γ = Θ := by simpa using congrArg (fun J => J.sys) hJ.symm
    have hPa : Pa = 0 := by simpa using congrArg (fun J => J.config.waiting) hJ.symm
    subst hN
    subst hΓ
    subst hPa
    injection heq with hτ' hυ' hu' ht' hQ'
    subst hτ'
    subst hυ'
    obtain rfl := eq_of_heq hu'
    obtain rfl := eq_of_heq ht'
    subst hQ'
    exact ⟨z', w', hz, hw, hzw, hzb, hwb, rfl⟩

/-- The step a single running process makes: the case of a test. -/
theorem ite_step_inv {N : Unit → Finset S.Op} {Θ : CSystem S α Unit} {τ : S.Srt}
    {u v : Val S α Unit τ} {P Q : Proc S α Unit} {J' : SymbConfig S α Unit}
    (h : SymbTransition ⟨⟨N, Proc.ite u v P Q ::ₘ 0, 0⟩, Θ⟩ J') :
    J' = ⟨⟨N, P ::ₘ 0, 0⟩, Θ ++ [Item.eq u v]⟩ ∨
      J' = ⟨⟨N, Q ::ₘ 0, 0⟩, Θ ++ [Item.neq u v]⟩ := by
  generalize hJ : (⟨⟨N, Proc.ite u v P Q ::ₘ 0, 0⟩, Θ⟩ : SymbConfig S α Unit) = J₀ at h
  have hrun : ∀ {Pe : Multiset (Proc S α Unit)} {R : Proc S α Unit} {N' : Unit → Finset S.Op}
      {Pa : Multiset (Proc S α Unit)} {Γ : CSystem S α Unit},
      (⟨⟨N', R ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α Unit) = J₀ →
      R ::ₘ Pe = ({Proc.ite u v P Q} : Multiset (Proc S α Unit)) := by
    intro Pe R N' Pa Γ he
    simpa using congrArg (fun J => J.config.running) (he.trans hJ.symm)
  cases h with
  | @nil N' Pe Pa Γ => exact absurd (cons_eq_singleton (hrun rfl)).1 (by simp)
  | @par N' Pe Pa P₁ Q₁ Γ => exact absurd (cons_eq_singleton (hrun rfl)).1 (by simp)
  | @repl N' Pe Pa P₁ Γ => exact absurd (cons_eq_singleton (hrun rfl)).1 (by simp)
  | @comm N' Pe Pa τ' υ' u' v' x' t' P₁ Q₁ Γ => exact absurd (hrun rfl) cons_cons_ne_singleton
  | @new N' Pe Pa τ' x' P₁ Γ n hn hτ hfresh =>
    exact absurd (cons_eq_singleton (hrun rfl)).1 (by simp)
  | @wait N' Pe Pa P₁ Γ => exact absurd (cons_eq_singleton (hrun rfl)).1 (by simp)
  | @next N' Pe Pa Γ hPa =>
    exact (hPa (by simpa using congrArg (fun J => J.config.waiting) hJ.symm)).elim
  | @recv N' Pe Pa τ' υ' u' x' y' z' P₁ Γ hy hz hyz hyb hzb =>
    exact absurd (cons_eq_singleton (hrun rfl)).1 (by simp)
  | @send N' Pe Pa τ' υ' u' t' z' w' Q₁ Γ hz hw hzw hzb hwb =>
    exact absurd (cons_eq_singleton (hrun rfl)).1 (by simp)
  | @test_true N' Pe Pa τ' u' v' P₁ Q₁ Γ =>
    obtain ⟨heq, rfl⟩ := cons_eq_singleton (hrun rfl)
    have hN : N' = N := by simpa using congrArg (fun J => J.config.names) hJ.symm
    have hΓ : Γ = Θ := by simpa using congrArg (fun J => J.sys) hJ.symm
    have hPa : Pa = 0 := by simpa using congrArg (fun J => J.config.waiting) hJ.symm
    subst hN
    subst hΓ
    subst hPa
    injection heq with hτ' hu' hv' hP' hQ'
    subst hτ'
    obtain rfl := eq_of_heq hu'
    obtain rfl := eq_of_heq hv'
    subst hP'
    subst hQ'
    exact Or.inl rfl
  | @test_false N' Pe Pa τ' u' v' P₁ Q₁ Γ =>
    obtain ⟨heq, rfl⟩ := cons_eq_singleton (hrun rfl)
    have hN : N' = N := by simpa using congrArg (fun J => J.config.names) hJ.symm
    have hΓ : Γ = Θ := by simpa using congrArg (fun J => J.sys) hJ.symm
    have hPa : Pa = 0 := by simpa using congrArg (fun J => J.config.waiting) hJ.symm
    subst hN
    subst hΓ
    subst hPa
    injection heq with hτ' hu' hv' hP' hQ'
    subst hτ'
    obtain rfl := eq_of_heq hu'
    obtain rfl := eq_of_heq hv'
    subst hP'
    subst hQ'
    exact Or.inr rfl

/-- The step a single running process makes: the case of `0`. -/
theorem nil_step_inv {N : Unit → Finset S.Op} {Θ : CSystem S α Unit}
    {J' : SymbConfig S α Unit} (h : SymbTransition ⟨⟨N, Proc.nil ::ₘ 0, 0⟩, Θ⟩ J') :
    J' = ⟨⟨N, 0, 0⟩, Θ⟩ := by
  generalize hJ : (⟨⟨N, Proc.nil ::ₘ 0, 0⟩, Θ⟩ : SymbConfig S α Unit) = J₀ at h
  have hrun : ∀ {Pe : Multiset (Proc S α Unit)} {R : Proc S α Unit} {N' : Unit → Finset S.Op}
      {Pa : Multiset (Proc S α Unit)} {Γ : CSystem S α Unit},
      (⟨⟨N', R ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α Unit) = J₀ →
      R ::ₘ Pe = ({Proc.nil} : Multiset (Proc S α Unit)) := by
    intro Pe R N' Pa Γ he
    simpa using congrArg (fun J => J.config.running) (he.trans hJ.symm)
  cases h with
  | @par N' Pe Pa P₁ Q₁ Γ => exact absurd (cons_eq_singleton (hrun rfl)).1 (by simp)
  | @repl N' Pe Pa P₁ Γ => exact absurd (cons_eq_singleton (hrun rfl)).1 (by simp)
  | @comm N' Pe Pa τ' υ' u' v' x' t' P₁ Q₁ Γ => exact absurd (hrun rfl) cons_cons_ne_singleton
  | @test_true N' Pe Pa τ' u' v' P₁ Q₁ Γ => exact absurd (cons_eq_singleton (hrun rfl)).1 (by simp)
  | @test_false N' Pe Pa τ' u' v' P₁ Q₁ Γ =>
    exact absurd (cons_eq_singleton (hrun rfl)).1 (by simp)
  | @new N' Pe Pa τ' x' P₁ Γ n hn hτ hfresh =>
    exact absurd (cons_eq_singleton (hrun rfl)).1 (by simp)
  | @wait N' Pe Pa P₁ Γ => exact absurd (cons_eq_singleton (hrun rfl)).1 (by simp)
  | @next N' Pe Pa Γ hPa =>
    exact (hPa (by simpa using congrArg (fun J => J.config.waiting) hJ.symm)).elim
  | @recv N' Pe Pa τ' υ' u' x' y' z' P₁ Γ hy hz hyz hyb hzb =>
    exact absurd (cons_eq_singleton (hrun rfl)).1 (by simp)
  | @send N' Pe Pa τ' υ' u' t' z' w' Q₁ Γ hz hw hzw hzb hwb =>
    exact absurd (cons_eq_singleton (hrun rfl)).1 (by simp)
  | @nil N' Pe Pa Γ =>
    obtain ⟨-, rfl⟩ := cons_eq_singleton (hrun rfl)
    have hN : N' = N := by simpa using congrArg (fun J => J.config.names) hJ.symm
    have hΓ : Γ = Θ := by simpa using congrArg (fun J => J.sys) hJ.symm
    have hPa : Pa = 0 := by simpa using congrArg (fun J => J.config.waiting) hJ.symm
    subst hN
    subst hΓ
    subst hPa
    rfl

theorem not_reachesBad_nil {N : Unit → Finset S.Op} {Θ : CSystem S α Unit} :
    ¬ ReachesBad E badV (⟨⟨N, Proc.nil ::ₘ 0, 0⟩, Θ⟩ : SymbConfig S α Unit) := by
  rintro ⟨J', hrun, hemit, hsat⟩
  rcases Relation.ReflTransGen.cases_head hrun with rfl | ⟨K, hstep, hrest⟩
  · obtain ⟨υ, t, Q, hQ⟩ := hemit
    simp at hQ
  · rw [nil_step_inv hstep] at hrest
    exact not_reachesBad_zero ⟨J', hrest, hemit, hsat⟩

end Reach

/-! ## The reduction -/

section Reduction

variable {τ₀ : S.Srt} {cV : Val S α Unit τ₀}

/-- The process does not read the parameters of the system, so a renaming that moves only
those leaves it alone. -/
theorem accProc_congr_vren [DecidableEq (Sigma α)] {badV : Val S α Unit τ₀} {r : VRen α} :
    ∀ {Γ : CSystem S α Unit}, (∀ p ∈ csDed Γ, r p.1 p.2 = p.2) →
      (∀ it ∈ Γ, ∀ p ∈ Item.varSet it, r p.1 p.2 = p.2) →
      accProc cV badV (csVren r Γ) = accProc cV badV Γ
  | [], _, _ => by simp [csVren]
  | Item.ded x :: rest, hd, hv => by
    have hx : r _ x = x := hd ⟨_, x⟩ (List.mem_cons_self ..)
    have hrest := accProc_congr_vren (badV := badV) (Γ := rest)
      (fun p hp => hd p (List.mem_cons_of_mem _ hp))
      fun it hit p hp => hv it (List.mem_cons_of_mem _ hit) p hp
    simp only [csVren, List.map_cons, Item.vren, accProc_ded, hx]
    rw [show (List.map (Item.vren r) rest) = csVren r rest from rfl, hrest]
  | Item.pub w t :: rest, hd, hv => by
    have ht : Val.vren r t = t := Val.vren_eq_self fun p hp =>
      hv _ (List.mem_cons_self ..) p (by simpa [Item.varSet] using hp)
    have hrest := accProc_congr_vren (badV := badV) (Γ := rest)
      (fun p hp => hd p (List.mem_cons_of_mem _ hp))
      fun it hit p hp => hv it (List.mem_cons_of_mem _ hit) p hp
    simp only [csVren, List.map_cons, Item.vren, accProc_pub, ht]
    rw [show (List.map (Item.vren r) rest) = csVren r rest from rfl, hrest]
  | Item.eq u v :: rest, hd, hv => by
    have hu : Val.vren r u = u := Val.vren_eq_self fun p hp =>
      hv _ (List.mem_cons_self ..) p (Or.inl hp)
    have hv' : Val.vren r v = v := Val.vren_eq_self fun p hp =>
      hv _ (List.mem_cons_self ..) p (Or.inr hp)
    have hrest := accProc_congr_vren (badV := badV) (Γ := rest)
      (fun p hp => hd p (List.mem_cons_of_mem _ hp))
      fun it hit p hp => hv it (List.mem_cons_of_mem _ hit) p hp
    simp only [csVren, List.map_cons, Item.vren, accProc_eq, hu, hv']
    rw [show (List.map (Item.vren r) rest) = csVren r rest from rfl, hrest]
  | Item.neq u v :: rest, hd, hv => by
    have hu : Val.vren r u = u := Val.vren_eq_self fun p hp =>
      hv _ (List.mem_cons_self ..) p (Or.inl hp)
    have hv' : Val.vren r v = v := Val.vren_eq_self fun p hp =>
      hv _ (List.mem_cons_self ..) p (Or.inr hp)
    have hrest := accProc_congr_vren (badV := badV) (Γ := rest)
      (fun p hp => hd p (List.mem_cons_of_mem _ hp))
      fun it hit p hp => hv it (List.mem_cons_of_mem _ hit) p hp
    simp only [csVren, List.map_cons, Item.vren, accProc_neq, hu, hv']
    rw [show (List.map (Item.vren r) rest) = csVren r rest from rfl, hrest]

section Main

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op] [∀ τ : S.Srt, Infinite (α τ)]
variable {E : Rules S α} {badV : Val S α Unit τ₀}

/-- **`prop:sat_reduc_access`**: the process of a constraint system reaches the private channel
`bad` exactly when the system is satisfiable. The two channels are taken of the same sort, which
costs nothing and lets the barb be stated as one equation. -/
theorem reachesBad_accProc_iff (hcVcl : Val.Closed cV) (hcVpub : Val.Pub cV)
    (hbadVcl : Val.Closed badV) (hne : cV ≠ badV) :
    ∀ (n : Nat) (Γ : CSystem S α Unit), Γ.length = n → ∀ (Θ : CSystem S α Unit)
      (N : Unit → Finset S.Op), SysWF (Θ ++ Γ) →
      (ReachesBad E badV ⟨⟨N, accProc cV badV Γ ::ₘ 0, 0⟩, Θ⟩ ↔ Satisfiable E (Θ ++ Γ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Γ hlen Θ N hwf
    match Γ with
    | [] =>
      rw [List.append_nil]
      constructor
      · rintro ⟨J', hrun, -, hsat⟩
        obtain ⟨D, hD⟩ := hrun.sys_eq_append
        rw [hD] at hsat
        obtain ⟨θ, hθ⟩ := hsat
        exact ⟨θ, Sol_of_append hθ⟩
      · intro hsat
        exact ⟨_, .refl, ⟨τ₀, badV, .nil, by simp⟩, hsat⟩
    | Item.eq u v :: rest =>
      have hlen' : rest.length < n := by
        rw [← hlen]
        simp
      have hassoc : Θ ++ (Item.eq u v :: rest) = (Θ ++ [Item.eq u v]) ++ rest := by simp
      have hIH := ih rest.length hlen' rest rfl (Θ ++ [Item.eq u v]) N (by rwa [← hassoc])
      rw [hassoc, ← hIH]
      constructor
      · rintro ⟨J', hrun, hemit, hsat⟩
        rcases Relation.ReflTransGen.cases_head hrun with rfl | ⟨K, hstep, hrest⟩
        · obtain ⟨υ, t, Q, hQ⟩ := hemit
          simp at hQ
        · rcases ite_step_inv hstep with rfl | rfl
          · exact ⟨J', hrest, hemit, hsat⟩
          · exact absurd ⟨J', hrest, hemit, hsat⟩ not_reachesBad_nil
      · rintro ⟨J', hrun, hemit, hsat⟩
        exact ⟨J', .head .test_true hrun, hemit, hsat⟩
    | Item.neq u v :: rest =>
      have hlen' : rest.length < n := by
        rw [← hlen]
        simp
      have hassoc : Θ ++ (Item.neq u v :: rest) = (Θ ++ [Item.neq u v]) ++ rest := by simp
      have hIH := ih rest.length hlen' rest rfl (Θ ++ [Item.neq u v]) N (by rwa [← hassoc])
      rw [hassoc, ← hIH]
      constructor
      · rintro ⟨J', hrun, hemit, hsat⟩
        rcases Relation.ReflTransGen.cases_head hrun with rfl | ⟨K, hstep, hrest⟩
        · obtain ⟨υ, t, Q, hQ⟩ := hemit
          simp at hQ
        · rcases ite_step_inv hstep with rfl | rfl
          · exact absurd ⟨J', hrest, hemit, hsat⟩ not_reachesBad_nil
          · exact ⟨J', hrest, hemit, hsat⟩
      · rintro ⟨J', hrun, hemit, hsat⟩
        exact ⟨J', .head .test_false hrun, hemit, hsat⟩
    | Item.ded x :: rest =>
      classical
      have hlenr : rest.length < n := by
        rw [← hlen]
        simp
      have hassoc : Θ ++ (Item.ded x :: rest) = (Θ ++ [Item.ded x]) ++ rest := by simp
      have hwfx : SysWF (Θ ++ [Item.ded x]) := SysWF.prefix (by rwa [← hassoc])
      have hxΘ : (⟨_, x⟩ : Sigma α) ∉ csBound Θ := hwfx.snoc_inv.2.1 _ rfl
      have hxrest : (⟨_, x⟩ : Sigma α) ∉ csBound rest :=
        SysWF.bound_disjoint (by rwa [← hassoc]) _ (by
          rw [csBound_append]
          exact Or.inr (List.mem_map.mpr ⟨Item.ded x, by simp, rfl⟩))
      have hvars : ∀ it ∈ Θ ++ (Item.ded x :: rest), Item.varSet it ⊆
          csDed (Θ ++ (Item.ded x :: rest)) := hwf.varSet_subset
      -- the equivalence for one choice of the two fresh variables
      have key : ∀ (y : α _) (z : α τ₀), (⟨_, y⟩ : Sigma α) ∉ csBound Θ →
          (⟨τ₀, z⟩ : Sigma α) ∉ csBound Θ →
          (⟨_, y⟩ : Sigma α) ∉ csDed (Item.ded x :: rest) →
          (⟨τ₀, z⟩ : Sigma α) ∉ csDed (Item.ded x :: rest) →
          (⟨_, y⟩ : Sigma α) ≠ ⟨τ₀, z⟩ →
          (ReachesBad E badV ⟨⟨N,
              (accProc cV badV rest).substVar x (fun _ => Term.var y) ::ₘ 0, 0⟩,
              Θ ++ [Item.ded y, Item.ded z, Item.eq (fun _ => Term.var z) cV]⟩
            ↔ Satisfiable E (Θ ++ (Item.ded x :: rest))) := by
        intro y z hyΘ hzΘ hyΓ hzΓ hyz
        -- a variable fresh for everything, to move the channel out of the way
        obtain ⟨z'', hz''1, hz''2, hz''3⟩ := exists_fresh_config (α := α) τ₀
          (Θ ++ (Item.ded x :: rest)) ⟨N, accProc cV badV (Item.ded x :: rest) ::ₘ 0, 0⟩
          {⟨τ₀, z⟩, ⟨_, x⟩, ⟨_, y⟩}
        rw [boundVars_single] at hz''2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz''3
        obtain ⟨hz''z, hz''x, hz''y⟩ := hz''3
        have hzx : (⟨τ₀, z⟩ : Sigma α) ≠ ⟨_, x⟩ := fun hc => hzΓ (by
          rw [hc]
          exact List.mem_cons_self ..)
        have hyx : (⟨_, y⟩ : Sigma α) ≠ ⟨_, x⟩ := fun hc => hyΓ (by
          rw [hc]
          exact List.mem_cons_self ..)
        have hzr : (⟨τ₀, z⟩ : Sigma α) ∉ csDed rest := fun hc =>
          hzΓ (List.mem_cons_of_mem _ hc)
        have hyr : (⟨_, y⟩ : Sigma α) ∉ csDed rest := fun hc =>
          hyΓ (List.mem_cons_of_mem _ hc)
        have hz''r : (⟨τ₀, z''⟩ : Sigma α) ∉ csDed rest := fun hc =>
          hz''2 (List.mem_cons_of_mem _ hc)
        -- the renaming that turns the item `x` into the variable the rule chose
        set ρ : VRen α := (VRen.swapVar z z'').comp (VRen.swapVar x y) with hρdef
        have hρx : ρ _ x = y := by
          rw [hρdef, VRen.comp_apply,
            VRen.swapVar_of_ne z z'' x (fun hc => hzx hc.symm) (fun hc => hz''x hc.symm),
            VRen.swapVar_left]
        have hρz'' : ρ τ₀ z'' = z := by
          rw [hρdef, VRen.comp_apply, VRen.swapVar_right,
            VRen.swapVar_of_ne x y z (fun hc => hzx hc) fun hc => hyz hc.symm]
        have hρfix : ∀ (υ : S.Srt) (v : α υ), (⟨υ, v⟩ : Sigma α) ≠ ⟨_, x⟩ →
            (⟨υ, v⟩ : Sigma α) ≠ ⟨_, y⟩ → (⟨υ, v⟩ : Sigma α) ≠ ⟨τ₀, z⟩ →
            (⟨υ, v⟩ : Sigma α) ≠ ⟨τ₀, z''⟩ → ρ υ v = v := by
          intro υ v h1 h2 h3 h4
          rw [hρdef, VRen.comp_apply, VRen.swapVar_of_ne z z'' v h3 h4,
            VRen.swapVar_of_ne x y v h1 h2]
        -- the four variables are outside `Θ`, so the renaming leaves it alone
        have hz''Θ : (⟨τ₀, z''⟩ : Sigma α) ∉ csBound Θ := fun hc =>
          hz''1 (by rw [csBound_append]; exact Or.inl hc)
        have hΘfix : ∀ p : Sigma α, p ∈ csBound Θ → ρ p.1 p.2 = p.2 := by
          intro p hp
          exact hρfix p.1 p.2 (fun hc => hxΘ (hc ▸ hp)) (fun hc => hyΘ (hc ▸ hp))
            (fun hc => hzΘ (hc ▸ hp)) fun hc => hz''Θ (hc ▸ hp)
        have hwfΘ : SysWF Θ := SysWF.prefix hwf
        have hΘ : csVren ρ Θ = Θ :=
          csVren_eq_self
            (fun it hit p hp => hΘfix p (csDed_subset_csBound _ (hwfΘ.varSet_subset it hit hp)))
            fun it hit p hp => hΘfix p (List.mem_map.mpr ⟨it, hit, hp⟩)
        -- what the run's step did to the process
        have hvarsF : ∀ it ∈ rest, ∀ p ∈ Item.varSet it, p ∈ csDed (Θ ++ (Item.ded x :: rest)) :=
          fun it hit p hp => hvars it (by simp [hit]) hp
        have hyded : (⟨_, y⟩ : Sigma α) ∉ csDed (Θ ++ (Item.ded x :: rest)) := by
          rw [csDed_append]
          rintro (hc | hc)
          · exact hyΘ (csDed_subset_csBound _ hc)
          · exact hyΓ hc
        have hzded : (⟨τ₀, z⟩ : Sigma α) ∉ csDed (Θ ++ (Item.ded x :: rest)) := by
          rw [csDed_append]
          rintro (hc | hc)
          · exact hzΘ (csDed_subset_csBound _ hc)
          · exact hzΓ hc
        have hz''ded : (⟨τ₀, z''⟩ : Sigma α) ∉ csDed (Θ ++ (Item.ded x :: rest)) := by
          rw [csDed_append]
          rintro (hc | hc)
          · exact hz''Θ (csDed_subset_csBound _ hc)
          · exact hz''2 hc
        have hswap1 : accProc cV badV (csVren (VRen.swapVar z z'') rest) = accProc cV badV rest :=
          accProc_congr_vren (badV := badV)
            (fun p hp => VRen.swapVar_of_ne z z'' p.2
              (fun hc => hzr (hc ▸ hp)) fun hc => hz''r (hc ▸ hp))
            fun it hit p hp => VRen.swapVar_of_ne z z'' p.2
              (fun hc => hzded (hc ▸ hvarsF it hit p hp))
              fun hc => hz''ded (hc ▸ hvarsF it hit p hp)
        have hswap2 := accProc_substVar (cV := cV) hcVcl hbadVcl
          (csVren (VRen.swapVar z z'') rest)
          (not_mem_csDed_vren (VRen.swapVar_of_ne z z'' x (fun hc => hzx hc.symm)
            fun hc => hz''x hc.symm) (fun hc => hxrest (csDed_subset_csBound _ hc)))
          (not_mem_csDed_vren (VRen.swapVar_of_ne z z'' y (fun hc => hyz (hc ▸ rfl))
            fun hc => hz''y hc.symm) hyr)
          (fun it hit hp => by
            obtain ⟨it', hit', rfl⟩ := List.mem_map.mp hit
            exact not_mem_varSet_vren (VRen.swapVar_of_ne z z'' y
              (fun hc => hyz (hc ▸ rfl)) fun hc => hz''y hc.symm)
              (fun hc => hyded (hvarsF it' hit' _ hc)) hp)
        have hproc : accProc cV badV (csVren ρ rest)
            = (accProc cV badV rest).substVar x (fun _ => Term.var y) := by
          rw [hρdef, csVren_comp, ← hswap2, hswap1]
        -- the system the rule appended, read as an insertion
        have hΘ' : Θ ++ [Item.ded y, Item.ded z, Item.eq (fun _ => Term.var z) cV]
            = (Θ ++ [Item.ded y]) ++ chanPair z cV := by simp [chanPair]
        have hzy : (⟨τ₀, z⟩ : Sigma α) ∉ csBound (Θ ++ [Item.ded y]) := by
          rw [csBound_append]
          rintro (hc | hc)
          · exact hzΘ hc
          · obtain ⟨it', hit', hbd⟩ := List.mem_map.mp hc
            rw [List.mem_singleton.mp hit', Item.bound, Option.some.injEq] at hbd
            exact hyz hbd
        have hzrest : (⟨τ₀, z⟩ : Sigma α) ∉ csBound (csVren ρ rest) := by
          intro hc
          rw [← hρz''] at hc
          exact hz''1 (by
            rw [csBound_append]
            exact Or.inr (List.mem_cons_of_mem _
              (mem_csBound_vren (p := (⟨τ₀, z''⟩ : Sigma α)).mp hc)))
        have hzvrest : ∀ it ∈ csVren ρ rest, (⟨τ₀, z⟩ : Sigma α) ∉ Item.varSet it := by
          intro it hit hc
          obtain ⟨it', hit', rfl⟩ := List.mem_map.mp hit
          rw [← hρz''] at hc
          exact hz''ded (hvarsF it' hit' _ (mem_varSet_vren.mp hc))
        have hsysWF : SysWF ((Θ ++ [Item.ded y, Item.ded z, Item.eq (fun _ => Term.var z) cV])
            ++ csVren ρ rest) := by
          have hren : csVren ρ (Θ ++ (Item.ded x :: rest))
              = (Θ ++ [Item.ded y]) ++ csVren ρ rest := by
            rw [csVren_append, hΘ]
            simp only [csVren, List.map_cons, Item.vren, hρx, List.append_assoc,
              List.cons_append, List.nil_append]
          rw [hΘ']
          refine SysWF.insert_chanPair ?_ (by rw [← hren]; exact SysWF.vren ρ hwf) ?_
          · rw [Val.vars_eq_empty_of_closed hcVcl]
            exact Set.empty_subset _
          · rw [csBound_append]
            rintro (hc | hc)
            · exact hzy hc
            · exact hzrest hc
        have hIH := ih rest.length hlenr (csVren ρ rest) (List.length_map ..)
          (Θ ++ [Item.ded y, Item.ded z, Item.eq (fun _ => Term.var z) cV]) N hsysWF
        rw [← hproc, hIH, hΘ', satisfiable_insert_chanPair hcVpub hcVcl hzy hzrest hzvrest]
        rw [show (Θ ++ [Item.ded y]) ++ csVren ρ rest = csVren ρ (Θ ++ (Item.ded x :: rest)) from
          by
            rw [csVren_append, hΘ]
            simp only [csVren, List.map_cons, Item.vren, hρx, List.append_assoc,
              List.cons_append, List.nil_append]]
        exact satisfiable_csVren ρ
      constructor
      · rintro ⟨J', hrun, hemit, hsat⟩
        rcases Relation.ReflTransGen.cases_head hrun with rfl | ⟨K, hstep, hrest⟩
        · obtain ⟨υ, t, Q, hQ⟩ := hemit
          simp at hQ
        · obtain ⟨y, z, hy, hz, hyz, hyb, hzb, rfl⟩ := input_step_inv hstep
          rw [← accProc_ded, boundVars_single] at hyb hzb
          exact (key y z hy hz hyb hzb hyz).mp ⟨J', hrest, hemit, hsat⟩
      · intro hsat
        obtain ⟨y, hy1, hy2, -⟩ := exists_fresh_config (α := α) _ Θ
          ⟨N, accProc cV badV (Item.ded x :: rest) ::ₘ 0, 0⟩ (∅ : Finset (Sigma α))
        obtain ⟨z, hz1, hz2, hz3⟩ := exists_fresh_config (α := α) τ₀ Θ
          ⟨N, accProc cV badV (Item.ded x :: rest) ::ₘ 0, 0⟩ {⟨_, y⟩}
        rw [boundVars_single] at hy2 hz2
        have hyz : (⟨_, y⟩ : Sigma α) ≠ ⟨τ₀, z⟩ := fun hc => hz3 (by simp [← hc])
        obtain ⟨J', hrun, hemit, hsat'⟩ := (key y z hy1 hz1 hy2 hz2 hyz).mpr hsat
        refine ⟨J', .head (SymbTransition.recv hy1 hz1 hyz ?_ ?_) hrun, hemit, hsat'⟩
        · rw [← accProc_ded, boundVars_single]
          exact hy2
        · rw [← accProc_ded, boundVars_single]
          exact hz2
    | Item.pub w t :: rest =>
      classical
      have hlenr : rest.length < n := by
        rw [← hlen]
        simp
      have hassoc : Θ ++ (Item.pub w t :: rest) = (Θ ++ [Item.pub w t]) ++ rest := by simp
      have hwfx : SysWF (Θ ++ [Item.pub w t]) := SysWF.prefix (by rwa [← hassoc])
      have hwΘ : (⟨_, w⟩ : Sigma α) ∉ csBound Θ := hwfx.snoc_inv.2.1 _ rfl
      have hwrest : (⟨_, w⟩ : Sigma α) ∉ csBound rest :=
        SysWF.bound_disjoint (by rwa [← hassoc]) _ (by
          rw [csBound_append]
          exact Or.inr (List.mem_map.mpr ⟨Item.pub w t, by simp, rfl⟩))
      have hvars : ∀ it ∈ Θ ++ (Item.pub w t :: rest), Item.varSet it ⊆
          csDed (Θ ++ (Item.pub w t :: rest)) := hwf.varSet_subset
      have hwded : (⟨_, w⟩ : Sigma α) ∉ csDed (Θ ++ (Item.pub w t :: rest)) := by
        intro hc
        rcases (by rwa [csDed_append] at hc : _ ∨ _) with hc | hc
        · exact hwΘ (csDed_subset_csBound _ hc)
        · rcases List.mem_cons.mp hc with hc' | hc'
          · simp [Item.dedVar] at hc'
          · exact hwrest (csDed_subset_csBound _ hc')
      have key : ∀ (z : α τ₀) (w' : α _), (⟨τ₀, z⟩ : Sigma α) ∉ csBound Θ →
          (⟨_, w'⟩ : Sigma α) ∉ csBound Θ →
          (⟨τ₀, z⟩ : Sigma α) ∉ csDed (Item.pub w t :: rest) →
          (⟨_, w'⟩ : Sigma α) ∉ csDed (Item.pub w t :: rest) →
          (⟨τ₀, z⟩ : Sigma α) ≠ ⟨_, w'⟩ →
          (ReachesBad E badV ⟨⟨N, accProc cV badV rest ::ₘ 0, 0⟩,
              Θ ++ [Item.ded z, Item.eq (fun _ => Term.var z) cV, Item.pub w' t]⟩
            ↔ Satisfiable E (Θ ++ (Item.pub w t :: rest))) := by
        intro z w' hzΘ hw'Θ hzΓ hw'Γ hzw
        obtain ⟨z'', hz''1, hz''2, hz''3⟩ := exists_fresh_config (α := α) τ₀
          (Θ ++ (Item.pub w t :: rest)) ⟨N, accProc cV badV (Item.pub w t :: rest) ::ₘ 0, 0⟩
          {⟨τ₀, z⟩, ⟨_, w⟩, ⟨_, w'⟩}
        rw [boundVars_single] at hz''2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz''3
        obtain ⟨hz''z, hz''w, hz''w'⟩ := hz''3
        have hzr : (⟨τ₀, z⟩ : Sigma α) ∉ csDed rest := fun hc =>
          hzΓ (List.mem_cons_of_mem _ hc)
        have hw'r : (⟨_, w'⟩ : Sigma α) ∉ csDed rest := fun hc =>
          hw'Γ (List.mem_cons_of_mem _ hc)
        have hz''r : (⟨τ₀, z''⟩ : Sigma α) ∉ csDed rest := fun hc =>
          hz''2 (List.mem_cons_of_mem _ hc)
        have hzded : (⟨τ₀, z⟩ : Sigma α) ∉ csDed (Θ ++ (Item.pub w t :: rest)) := by
          rw [csDed_append]
          rintro (hc | hc)
          · exact hzΘ (csDed_subset_csBound _ hc)
          · exact hzΓ hc
        have hw'ded : (⟨_, w'⟩ : Sigma α) ∉ csDed (Θ ++ (Item.pub w t :: rest)) := by
          rw [csDed_append]
          rintro (hc | hc)
          · exact hw'Θ (csDed_subset_csBound _ hc)
          · exact hw'Γ hc
        have hz''ded : (⟨τ₀, z''⟩ : Sigma α) ∉ csDed (Θ ++ (Item.pub w t :: rest)) := by
          rw [csDed_append]
          rintro (hc | hc)
          · exact hz''1 (by rw [csBound_append]; exact Or.inl (csDed_subset_csBound _ hc))
          · exact hz''2 hc
        set ρ : VRen α := (VRen.swapVar w w').comp (VRen.swapVar z z'') with hρdef
        have hρw : ρ _ w = w' := by
          rw [hρdef, VRen.comp_apply, VRen.swapVar_left,
            VRen.swapVar_of_ne z z'' w' (fun hc => hzw hc.symm) fun hc => hz''w' hc.symm]
        have hρz'' : ρ τ₀ z'' = z := by
          rw [hρdef, VRen.comp_apply,
            VRen.swapVar_of_ne w w' z'' (fun hc => hz''w hc) (fun hc => hz''w' hc),
            VRen.swapVar_right]
        have hρfix : ∀ (υ : S.Srt) (v : α υ), (⟨υ, v⟩ : Sigma α) ≠ ⟨_, w⟩ →
            (⟨υ, v⟩ : Sigma α) ≠ ⟨_, w'⟩ → (⟨υ, v⟩ : Sigma α) ≠ ⟨τ₀, z⟩ →
            (⟨υ, v⟩ : Sigma α) ≠ ⟨τ₀, z''⟩ → ρ υ v = v := by
          intro υ v h1 h2 h3 h4
          rw [hρdef, VRen.comp_apply, VRen.swapVar_of_ne w w' v h1 h2,
            VRen.swapVar_of_ne z z'' v h3 h4]
        have hz''Θ : (⟨τ₀, z''⟩ : Sigma α) ∉ csBound Θ := fun hc =>
          hz''1 (by rw [csBound_append]; exact Or.inl hc)
        have hΘfix : ∀ p : Sigma α, p ∈ csBound Θ → ρ p.1 p.2 = p.2 := by
          intro p hp
          exact hρfix p.1 p.2 (fun hc => hwΘ (hc ▸ hp)) (fun hc => hw'Θ (hc ▸ hp))
            (fun hc => hzΘ (hc ▸ hp)) fun hc => hz''Θ (hc ▸ hp)
        have hwfΘ : SysWF Θ := SysWF.prefix hwf
        have hΘ : csVren ρ Θ = Θ :=
          csVren_eq_self
            (fun it hit p hp => hΘfix p (csDed_subset_csBound _ (hwfΘ.varSet_subset it hit hp)))
            fun it hit p hp => hΘfix p (List.mem_map.mpr ⟨it, hit, hp⟩)
        have hvarsF : ∀ it ∈ rest, ∀ p ∈ Item.varSet it,
            p ∈ csDed (Θ ++ (Item.pub w t :: rest)) := fun it hit p hp =>
          hvars it (by simp [hit]) hp
        have hfixded : ∀ p ∈ csDed rest, ρ p.1 p.2 = p.2 := fun p hp =>
          hρfix p.1 p.2 (fun hc => hwrest (hc ▸ csDed_subset_csBound _ hp))
            (fun hc => hw'r (hc ▸ hp)) (fun hc => hzr (hc ▸ hp)) fun hc => hz''r (hc ▸ hp)
        have hfixvals : ∀ it ∈ rest, ∀ p ∈ Item.varSet it, ρ p.1 p.2 = p.2 :=
          fun it hit p hp => hρfix p.1 p.2 (fun hc => hwded (hc ▸ hvarsF it hit p hp))
            (fun hc => hw'ded (hc ▸ hvarsF it hit p hp))
            (fun hc => hzded (hc ▸ hvarsF it hit p hp))
            fun hc => hz''ded (hc ▸ hvarsF it hit p hp)
        have hproc : accProc cV badV (csVren ρ rest) = accProc cV badV rest :=
          accProc_congr_vren (badV := badV) hfixded hfixvals
        have htv : ∀ p ∈ Val.vars t, p ∈ csDed (Θ ++ (Item.pub w t :: rest)) :=
          fun p hp => hvars (Item.pub w t) (by simp) hp
        have ht : Val.vren ρ t = t := Val.vren_eq_self fun p hp =>
          hρfix p.1 p.2 (fun hc => hwded (hc ▸ htv p hp))
            (fun hc => hw'ded (hc ▸ htv p hp)) (fun hc => hzded (hc ▸ htv p hp))
            fun hc => hz''ded (hc ▸ htv p hp)
        have hren : csVren ρ (Θ ++ (Item.pub w t :: rest))
            = (Θ ++ [Item.pub w' t]) ++ csVren ρ rest := by
          rw [csVren_append, hΘ]
          simp only [csVren, List.map_cons, Item.vren, hρw, ht, List.append_assoc,
            List.cons_append, List.nil_append]
        have hΘ' : Θ ++ [Item.ded z, Item.eq (fun _ => Term.var z) cV, Item.pub w' t]
            = (Θ ++ chanPair z cV) ++ [Item.pub w' t] := by simp [chanPair]
        have hzrest : (⟨τ₀, z⟩ : Sigma α) ∉ csBound (csVren ρ rest) := by
          intro hc
          rw [← hρz''] at hc
          exact hz''1 (by
            rw [csBound_append]
            exact Or.inr (List.mem_cons_of_mem _
              (mem_csBound_vren (p := (⟨τ₀, z''⟩ : Sigma α)).mp hc)))
        have hzΔ : (⟨τ₀, z⟩ : Sigma α) ∉ csBound ([Item.pub w' t] ++ csVren ρ rest) := by
          rw [csBound_append]
          rintro (hc | hc)
          · obtain ⟨it', hit', hbd⟩ := List.mem_map.mp hc
            rw [List.mem_singleton.mp hit', Item.bound, Option.some.injEq] at hbd
            exact hzw hbd.symm
          · exact hzrest hc
        have hzvΔ : ∀ it ∈ ([Item.pub w' t] ++ csVren ρ rest),
            (⟨τ₀, z⟩ : Sigma α) ∉ Item.varSet it := by
          intro it hit hc
          rcases List.mem_append.mp hit with hit | hit
          · rw [List.mem_singleton.mp hit] at hc
            exact hzded (htv _ hc)
          · obtain ⟨it', hit', rfl⟩ := List.mem_map.mp hit
            rw [← hρz''] at hc
            exact hz''ded (hvarsF it' hit' _ (mem_varSet_vren.mp hc))
        have hsysWF : SysWF ((Θ ++ [Item.ded z, Item.eq (fun _ => Term.var z) cV,
            Item.pub w' t]) ++ csVren ρ rest) := by
          rw [hΘ', List.append_assoc]
          refine SysWF.insert_chanPair ?_ ?_ ?_
          · rw [Val.vars_eq_empty_of_closed hcVcl]
            exact Set.empty_subset _
          · rw [← List.append_assoc, ← hren]
            exact SysWF.vren ρ hwf
          · rw [csBound_append]
            rintro (hc | hc)
            · exact hzΘ hc
            · exact hzΔ hc
        have hIH := ih rest.length hlenr (csVren ρ rest) (List.length_map ..)
          (Θ ++ [Item.ded z, Item.eq (fun _ => Term.var z) cV, Item.pub w' t]) N hsysWF
        rw [← hproc, hIH, hΘ']
        rw [show ((Θ ++ chanPair z cV) ++ [Item.pub w' t]) ++ csVren ρ rest
            = (Θ ++ chanPair z cV) ++ ([Item.pub w' t] ++ csVren ρ rest) from by simp,
          satisfiable_insert_chanPair hcVpub hcVcl hzΘ hzΔ hzvΔ]
        rw [show Θ ++ ([Item.pub w' t] ++ csVren ρ rest)
            = csVren ρ (Θ ++ (Item.pub w t :: rest)) from by rw [hren]; simp]
        exact satisfiable_csVren ρ
      constructor
      · rintro ⟨J', hrun, hemit, hsat⟩
        rcases Relation.ReflTransGen.cases_head hrun with rfl | ⟨K, hstep, hrest⟩
        · obtain ⟨υ, t', Q, hQ⟩ := hemit
          have heq : Proc.output badV t' Q = Proc.output cV t (accProc cV badV rest) := by
            simpa using hQ
          injection heq with h1 h2 h3 h4 h5
          exact absurd h3.symm hne
        · obtain ⟨z, w', hz, hw', hzw', hzb, hwb, rfl⟩ := output_step_inv hstep
          rw [← accProc_pub, boundVars_single] at hzb hwb
          exact (key z w' hz hw' hzb hwb hzw').mp ⟨J', hrest, hemit, hsat⟩
      · intro hsat
        obtain ⟨z, hz1, hz2, -⟩ := exists_fresh_config (α := α) τ₀ Θ
          ⟨N, accProc cV badV (Item.pub w t :: rest) ::ₘ 0, 0⟩ (∅ : Finset (Sigma α))
        obtain ⟨w'', hw1, hw2, hw3⟩ := exists_fresh_config (α := α) _ Θ
          ⟨N, accProc cV badV (Item.pub w t :: rest) ::ₘ 0, 0⟩ {⟨τ₀, z⟩}
        rw [boundVars_single] at hz2 hw2
        have hzw : (⟨τ₀, z⟩ : Sigma α) ≠ ⟨_, w''⟩ := fun hc => hw3 (by simp [← hc])
        obtain ⟨J', hrun, hemit, hsat'⟩ := (key z w'' hz1 hw1 hz2 hw2 hzw).mpr hsat
        refine ⟨J', .head (SymbTransition.send hz1 hw1 hzw ?_ ?_) hrun, hemit, hsat'⟩
        · rw [← accProc_pub, boundVars_single]
          exact hz2
        · rw [← accProc_pub, boundVars_single]
          exact hw2

/-- **`prop:sat_reduc_access`**, as the reduction: a constraint system is satisfiable exactly when
the process it becomes reaches the private channel `bad`. -/
theorem satisfiable_iff_reachesBad_accProc (hcVcl : Val.Closed cV) (hcVpub : Val.Pub cV)
    (hbadVcl : Val.Closed badV) (hne : cV ≠ badV) {Γ : CSystem S α Unit} (hwf : SysWF Γ)
    (N : Unit → Finset S.Op) :
    Satisfiable E Γ ↔
      ReachesBad E badV ⟨⟨N, accProc cV badV Γ ::ₘ 0, 0⟩, []⟩ :=
  (reachesBad_accProc_iff hcVcl hcVpub hbadVcl hne Γ.length Γ rfl [] N (by simpa using hwf)).symm

end Main

end Reduction

end Specification
