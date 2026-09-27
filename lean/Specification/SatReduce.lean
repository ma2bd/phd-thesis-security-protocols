import Specification.Replay

/-!
# Proposition 3.19: satisfiability reduces to reachability

Proposition 3.19 is the converse of Theorem 3.18: an intruder constraint system `Σ` can be read
as a *process* `P(Σ)` which reaches the private channel `bad` exactly when `Σ` is satisfiable.
The process runs through the items of `Σ` in order: a deducibility constraint becomes an input
`c(x)` on a public channel, a frame entry `w ⊩ t` an output `c̄⟨t⟩`, an equation a test, a
disequality a test taken the other way, and the whole ends with `bad⟨⟩`.

A run of `P(Σ)` in the symbolic semantics rebuilds `Σ` — but not on the nose. The rules (recv)
and (send) of Table 3.9 choose their own variables for the message the attacker sends and for
the *channel* it uses, so the system the run builds is `Σ` renamed (Lemma 3.16, in
`Specification/SymbRename.lean`) and interleaved with a constraint `Z ⊩ z`, `z =ᴱ? c` per input
and per output. This file therefore starts with what that interleaving costs: inserting, in the
middle of a system, a deducibility constraint on a fresh variable together with the demand that
its recipe be a fixed closed public term leaves satisfiability alone
(`satisfiable_insert_chanPair`) — the recipe is the term itself, and nothing else can see the
variable.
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
theorem Sol_insert_chanPair_iff {Γ : CSystem S α ι} {τ : S.Srt} {z : α τ} {M : Term S α τ}
    (hMcl : M.varFinset = ∅) :
    ∀ {Δ : CSystem S α ι} {θ : Subst S α α}, (⟨τ, z⟩ : Sigma α) ∉ csBound Δ →
      (∀ it ∈ Δ, (⟨τ, z⟩ : Sigma α) ∉ Item.varSet it) →
      (∀ (υ : S.Srt) (v : α υ), (⟨υ, v⟩ : Sigma α) ∈ csDed Δ →
        (⟨τ, z⟩ : Sigma α) ∉ (θ υ v).varFinset) →
      (Sol E ((Γ ++ chanPair z (fun _ => M)) ++ Δ) θ ↔
        Sol E (Γ ++ Δ) θ ∧ Recipe Γ (θ τ z) ∧
          Val.Eqv E (dsubst (fo θ Γ) (θ τ z)) (fun _ => M)) := by
  intro Δ
  induction Δ using List.reverseRecOn with
  | nil =>
    intro θ _ _ _
    have hchan : Γ ++ chanPair z (fun _ => M) = (Γ ++ [Item.ded z]) ++
        [Item.eq (fun _ => Term.var z) (fun _ => M)] := by simp [chanPair]
    rw [List.append_nil, hchan, Sol_snoc, Sol_snoc, ItemOk, ItemOk, isubst_var,
      Val.isubst_closed (fun _ => hMcl), fo_append_ded, updSubst_self, List.append_nil]
    exact and_assoc
  | append_singleton Δ it ih =>
    intro θ hzb hzv hzθ
    have hzbΔ : (⟨τ, z⟩ : Sigma α) ∉ csBound Δ := fun hc => hzb (by simp [hc])
    have hzvΔ : ∀ it' ∈ Δ, (⟨τ, z⟩ : Sigma α) ∉ Item.varSet it' :=
      fun it' hit' => hzv it' (by simp [hit'])
    have hzθΔ : ∀ (υ' : S.Srt) (v' : α υ'), (⟨υ', v'⟩ : Sigma α) ∈ csDed Δ →
        (⟨τ, z⟩ : Sigma α) ∉ (θ υ' v').varFinset := fun υ' v' hv' => hzθ υ' v' (by simp [hv'])
    have hfo := fo_insert_chanPair (Γ := Γ) (u := (fun _ => M : Val S α ι τ)) hzbΔ hzvΔ hzθΔ
    have hassoc : (Γ ++ chanPair z (fun _ => M)) ++ (Δ ++ [it])
        = ((Γ ++ chanPair z (fun _ => M)) ++ Δ) ++ [it] := by simp
    have hassoc' : Γ ++ (Δ ++ [it]) = (Γ ++ Δ) ++ [it] := by simp
    have hitem : ItemOk E θ ((Γ ++ chanPair z (fun _ => M)) ++ Δ) it ↔
        ItemOk E θ (Γ ++ Δ) it := by
      have hpars : csPars ((Γ ++ chanPair z (fun _ => M)) ++ Δ) = csPars (Γ ++ Δ) := by
        simp [csPars_append]
      cases it with
      | pub w t => exact Iff.rfl
      | ded x =>
        rw [ItemOk, ItemOk, Recipe, Recipe, hpars]
      | eq a b =>
        have ha : Val.isubst (fo θ ((Γ ++ chanPair z (fun _ => M)) ++ Δ)) a
            = Val.isubst (fo θ (Γ ++ Δ)) a :=
          Val.isubst_congr fun q hq => hfo q.1 q.2 fun hc =>
            hzv (Item.eq a b) (by simp) (hc ▸ Or.inl hq)
        have hb : Val.isubst (fo θ ((Γ ++ chanPair z (fun _ => M)) ++ Δ)) b
            = Val.isubst (fo θ (Γ ++ Δ)) b :=
          Val.isubst_congr fun q hq => hfo q.1 q.2 fun hc =>
            hzv (Item.eq a b) (by simp) (hc ▸ Or.inr hq)
        rw [ItemOk, ItemOk, ha, hb]
      | neq a b =>
        have ha : Val.isubst (fo θ ((Γ ++ chanPair z (fun _ => M)) ++ Δ)) a
            = Val.isubst (fo θ (Γ ++ Δ)) a :=
          Val.isubst_congr fun q hq => hfo q.1 q.2 fun hc =>
            hzv (Item.neq a b) (by simp) (hc ▸ Or.inl hq)
        have hb : Val.isubst (fo θ ((Γ ++ chanPair z (fun _ => M)) ++ Δ)) b
            = Val.isubst (fo θ (Γ ++ Δ)) b :=
          Val.isubst_congr fun q hq => hfo q.1 q.2 fun hc =>
            hzv (Item.neq a b) (by simp) (hc ▸ Or.inr hq)
        rw [ItemOk, ItemOk, ha, hb]
    rw [hassoc, hassoc', Sol_snoc, Sol_snoc, ih hzbΔ hzvΔ hzθΔ, hitem]
    tauto

/-- **Inserting a channel constraint leaves satisfiability alone**: the attacker's recipe for
the channel is the channel itself, and no other item can see the variable it uses. -/
theorem satisfiable_insert_chanPair {Γ Δ : CSystem S α ι} {τ : S.Srt} {z : α τ}
    {M : Term S α τ} (hMpub : PubTerm M) (hMcl : M.varFinset = ∅)
    (hzΓ : (⟨τ, z⟩ : Sigma α) ∉ csBound Γ) (hzb : (⟨τ, z⟩ : Sigma α) ∉ csBound Δ)
    (hzv : ∀ it ∈ Δ, (⟨τ, z⟩ : Sigma α) ∉ Item.varSet it) :
    Satisfiable E ((Γ ++ chanPair z (fun _ => M)) ++ Δ) ↔ Satisfiable E (Γ ++ Δ) := by
  classical
  have hpars : csPars ((Γ ++ chanPair z (fun _ => M)) ++ Δ) = csPars (Γ ++ Δ) := by
    simp [csPars_append]
  have hzpars : (⟨τ, z⟩ : Sigma α) ∉ csPars (Γ ++ Δ) := by
    simp only [csPars_append, Set.mem_union, not_or]
    exact ⟨fun hc => hzΓ (csPars_subset_csBound _ hc),
      fun hc => hzb (csPars_subset_csBound _ hc)⟩
  have hzded : (⟨τ, z⟩ : Sigma α) ∉ csDed (Γ ++ Δ) := by
    simp only [csDed_append, Set.mem_union, not_or]
    exact ⟨fun hc => hzΓ (csDed_subset_csBound _ hc),
      fun hc => hzb (csDed_subset_csBound _ hc)⟩
  have hrecM : Recipe Γ M := ⟨hMpub, by simp [hMcl]⟩
  constructor
  · rintro ⟨θ, hθ⟩
    have hzθ : ∀ (υ : S.Srt) (v : α υ), (⟨υ, v⟩ : Sigma α) ∈ csDed Δ →
        (⟨τ, z⟩ : Sigma α) ∉ (θ υ v).varFinset := by
      intro υ v hv hc
      have hsub := hθ.recipe_varFinset (τ := υ) (x := v) (by simp [hv])
      rw [hpars] at hsub
      exact hzpars (hsub hc)
    exact ⟨θ, ((Sol_insert_chanPair_iff hMcl hzb hzv hzθ).mp hθ).1⟩
  · rintro ⟨θ, hθ⟩
    refine ⟨updRecipe θ z M, ?_⟩
    have hagree : ∀ (υ : S.Srt) (v : α υ), (⟨υ, v⟩ : Sigma α) ∈ csDed (Γ ++ Δ) →
        θ υ v = updRecipe θ z M υ v := by
      intro υ v hv
      rw [updRecipe_of_ne _ _ _ _ fun hc => hzded (hc ▸ hv)]
    have hθ' : Sol E (Γ ++ Δ) (updRecipe θ z M) := (Sol_congr hagree).mp hθ
    have hzθ : ∀ (υ : S.Srt) (v : α υ), (⟨υ, v⟩ : Sigma α) ∈ csDed Δ →
        (⟨τ, z⟩ : Sigma α) ∉ (updRecipe θ z M υ v).varFinset := by
      intro υ v hv hc
      rw [← hagree υ v (by simp [hv])] at hc
      exact hzpars (hθ.recipe_varFinset (τ := υ) (x := v) (by simp [hv]) hc)
    refine (Sol_insert_chanPair_iff hMcl hzb hzv hzθ).mpr ⟨hθ', ?_, ?_⟩
    · rw [updRecipe_self]
      exact hrecM
    · rw [updRecipe_self]
      have : dsubst (fo (updRecipe θ z M) Γ) M = fun _ => M :=
        funext fun _ => subst_eq_self_of_varFinset_empty hMcl _
      rw [this]
      exact fun _ => .refl _

end Sol

end Insert

end Specification
