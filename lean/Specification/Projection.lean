import Specification.Semantics

/-!
# Projecting and lifting transitions (§3.1.4)

`Transition.map` of `Specification.Semantics` says that a transition survives a projection.
This file proves the converse, which is the inspection of the rules in the proof of
Theorem 3.4 (`th:equiv_incl`): a transition of *one component* of a configuration without
divergence is the projection of a transition of the whole configuration
(`Transition.of_map`).

Two hypotheses are needed, and both are in the thesis:

* no divergence at the redex — otherwise a test whose components disagree steps in one
  component only, by (test-1) on one side and (test-2) on the other;
* the components restrict the same names (`PreConfig.SimpleNames`), which is exactly the
  convention of §3.1.4 that a double configuration restricts *simple* names. Without it the
  rule (new) cannot be lifted: a name fresh for one component need not be fresh for another.
-/

namespace Specification

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι ι' : Type}

/-! ## Inverting a reindexing -/

/-- A decomposition of a mapped multiset comes from a decomposition of the multiset. -/
theorem exists_cons_of_map_eq_cons {A B : Type} {g : A → B} {s : Multiset A} {b : B}
    {t : Multiset B} (h : s.map g = b ::ₘ t) :
    ∃ a s', s = a ::ₘ s' ∧ g a = b ∧ s'.map g = t := by
  have hb : b ∈ s.map g := by rw [h]; exact Multiset.mem_cons_self _ _
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
  obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.map_cons, Multiset.cons_inj_right] at h
  exact ⟨a, s', rfl, rfl, h⟩

namespace Proc

/-! ### Inverting a value transformation -/

variable {F : ∀ τ : S.Srt, Val S α ι τ → Val S α ι' τ}

theorem eq_nil_of_vmap {P : Proc S α ι} (h : P.vmap F = .nil) : P = .nil := by
  cases P with
  | nil => rfl
  | _ => simp [vmap] at h

theorem exists_par_of_vmap {P : Proc S α ι} {P' Q' : Proc S α ι'}
    (h : P.vmap F = .par P' Q') :
    ∃ P₀ Q₀, P = .par P₀ Q₀ ∧ P₀.vmap F = P' ∧ Q₀.vmap F = Q' := by
  cases P with
  | par P₀ Q₀ =>
    simp only [vmap, Proc.par.injEq] at h
    exact ⟨P₀, Q₀, rfl, h.1, h.2⟩
  | _ => simp [vmap] at h

theorem exists_repl_of_vmap {P : Proc S α ι} {P' : Proc S α ι'} (h : P.vmap F = .repl P') :
    ∃ P₀, P = .repl P₀ ∧ P₀.vmap F = P' := by
  cases P with
  | repl P₀ =>
    simp only [vmap, Proc.repl.injEq] at h
    exact ⟨P₀, rfl, h⟩
  | _ => simp [vmap] at h

theorem exists_input_of_vmap {P : Proc S α ι} {τ υ : S.Srt} {u' : Val S α ι' τ} {x : α υ}
    {P' : Proc S α ι'} (h : P.vmap F = .input u' x P') :
    ∃ (u : Val S α ι τ) (P₀ : Proc S α ι),
      P = .input u x P₀ ∧ F _ u = u' ∧ P₀.vmap F = P' := by
  cases P with
  | input u y P₀ =>
    simp only [vmap, Proc.input.injEq] at h
    obtain ⟨rfl, rfl, hu, hy, hP⟩ := h
    obtain rfl := eq_of_heq hy
    exact ⟨u, P₀, rfl, eq_of_heq hu, hP⟩
  | _ => simp [vmap] at h

theorem exists_output_of_vmap {P : Proc S α ι} {τ υ : S.Srt} {u' : Val S α ι' τ}
    {v' : Val S α ι' υ} {P' : Proc S α ι'} (h : P.vmap F = .output u' v' P') :
    ∃ (u : Val S α ι τ) (v : Val S α ι υ) (P₀ : Proc S α ι),
      P = .output u v P₀ ∧ F _ u = u' ∧ F _ v = v' ∧ P₀.vmap F = P' := by
  cases P with
  | output u v P₀ =>
    simp only [vmap, Proc.output.injEq] at h
    obtain ⟨rfl, rfl, hu, hv, hP⟩ := h
    exact ⟨u, v, P₀, rfl, eq_of_heq hu, eq_of_heq hv, hP⟩
  | _ => simp [vmap] at h

theorem exists_ite_of_vmap {P : Proc S α ι} {τ : S.Srt} {u' v' : Val S α ι' τ}
    {P' Q' : Proc S α ι'} (h : P.vmap F = .ite u' v' P' Q') :
    ∃ (u v : Val S α ι τ) (P₀ Q₀ : Proc S α ι), P = .ite u v P₀ Q₀ ∧ F _ u = u' ∧
      F _ v = v' ∧ P₀.vmap F = P' ∧ Q₀.vmap F = Q' := by
  cases P with
  | ite u v P₀ Q₀ =>
    simp only [vmap, Proc.ite.injEq] at h
    obtain ⟨rfl, hu, hv, hP, hQ⟩ := h
    exact ⟨u, v, P₀, Q₀, rfl, eq_of_heq hu, eq_of_heq hv, hP, hQ⟩
  | _ => simp [vmap] at h

theorem exists_new_of_vmap {P : Proc S α ι} {τ : S.Srt} {x : α τ} {P' : Proc S α ι'}
    (h : P.vmap F = .new x P') : ∃ P₀ : Proc S α ι, P = .new x P₀ ∧ P₀.vmap F = P' := by
  cases P with
  | new y P₀ =>
    simp only [vmap, Proc.new.injEq] at h
    obtain ⟨rfl, hy, hP⟩ := h
    obtain rfl := eq_of_heq hy
    exact ⟨P₀, rfl, hP⟩
  | _ => simp [vmap] at h

theorem exists_wait_of_vmap {P : Proc S α ι} {P' : Proc S α ι'} (h : P.vmap F = .wait P') :
    ∃ P₀, P = .wait P₀ ∧ P₀.vmap F = P' := by
  cases P with
  | wait P₀ =>
    simp only [vmap, Proc.wait.injEq] at h
    exact ⟨P₀, rfl, h⟩
  | _ => simp [vmap] at h

/-! ### Inverting a reindexing -/

theorem eq_nil_of_map {P : Proc S α ι} {f : ι' → ι} (h : P.map f = .nil) : P = .nil :=
  eq_nil_of_vmap (F := fun _ u => u.map f) (by rwa [map_eq_vmap] at h)

theorem exists_par_of_map {P : Proc S α ι} {f : ι' → ι} {P' Q' : Proc S α ι'}
    (h : P.map f = .par P' Q') :
    ∃ P₀ Q₀, P = .par P₀ Q₀ ∧ P₀.map f = P' ∧ Q₀.map f = Q' := by
  rw [map_eq_vmap] at h
  obtain ⟨P₀, Q₀, rfl, h₁, h₂⟩ := exists_par_of_vmap h
  exact ⟨P₀, Q₀, rfl, by rwa [map_eq_vmap], by rwa [map_eq_vmap]⟩

theorem exists_repl_of_map {P : Proc S α ι} {f : ι' → ι} {P' : Proc S α ι'}
    (h : P.map f = .repl P') : ∃ P₀, P = .repl P₀ ∧ P₀.map f = P' := by
  rw [map_eq_vmap] at h
  obtain ⟨P₀, rfl, h₁⟩ := exists_repl_of_vmap h
  exact ⟨P₀, rfl, by rwa [map_eq_vmap]⟩

theorem exists_input_of_map {P : Proc S α ι} {f : ι' → ι} {τ υ : S.Srt}
    {u' : Val S α ι' τ} {x : α υ} {P' : Proc S α ι'} (h : P.map f = .input u' x P') :
    ∃ (u : Val S α ι τ) (P₀ : Proc S α ι),
      P = .input u x P₀ ∧ u.map f = u' ∧ P₀.map f = P' := by
  rw [map_eq_vmap] at h
  obtain ⟨u, P₀, rfl, hu, h₁⟩ := exists_input_of_vmap h
  exact ⟨u, P₀, rfl, hu, by rwa [map_eq_vmap]⟩

theorem exists_output_of_map {P : Proc S α ι} {f : ι' → ι} {τ υ : S.Srt}
    {u' : Val S α ι' τ} {v' : Val S α ι' υ} {P' : Proc S α ι'}
    (h : P.map f = .output u' v' P') :
    ∃ (u : Val S α ι τ) (v : Val S α ι υ) (P₀ : Proc S α ι),
      P = .output u v P₀ ∧ u.map f = u' ∧ v.map f = v' ∧ P₀.map f = P' := by
  rw [map_eq_vmap] at h
  obtain ⟨u, v, P₀, rfl, hu, hv, h₁⟩ := exists_output_of_vmap h
  exact ⟨u, v, P₀, rfl, hu, hv, by rwa [map_eq_vmap]⟩

theorem exists_ite_of_map {P : Proc S α ι} {f : ι' → ι} {τ : S.Srt}
    {u' v' : Val S α ι' τ} {P' Q' : Proc S α ι'} (h : P.map f = .ite u' v' P' Q') :
    ∃ (u v : Val S α ι τ) (P₀ Q₀ : Proc S α ι),
      P = .ite u v P₀ Q₀ ∧ u.map f = u' ∧ v.map f = v' ∧ P₀.map f = P' ∧ Q₀.map f = Q' := by
  rw [map_eq_vmap] at h
  obtain ⟨u, v, P₀, Q₀, rfl, hu, hv, h₁, h₂⟩ := exists_ite_of_vmap h
  exact ⟨u, v, P₀, Q₀, rfl, hu, hv, by rwa [map_eq_vmap], by rwa [map_eq_vmap]⟩

theorem exists_new_of_map {P : Proc S α ι} {f : ι' → ι} {τ : S.Srt} {x : α τ}
    {P' : Proc S α ι'} (h : P.map f = .new x P') :
    ∃ P₀ : Proc S α ι, P = .new x P₀ ∧ P₀.map f = P' := by
  rw [map_eq_vmap] at h
  obtain ⟨P₀, rfl, h₁⟩ := exists_new_of_vmap h
  exact ⟨P₀, rfl, by rwa [map_eq_vmap]⟩

theorem exists_wait_of_map {P : Proc S α ι} {f : ι' → ι} {P' : Proc S α ι'}
    (h : P.map f = .wait P') : ∃ P₀, P = .wait P₀ ∧ P₀.map f = P' := by
  rw [map_eq_vmap] at h
  obtain ⟨P₀, rfl, h₁⟩ := exists_wait_of_vmap h
  exact ⟨P₀, rfl, by rwa [map_eq_vmap]⟩

end Proc

/-! ## A double object is determined by its projections -/

/-- A double value is its pair of projections. -/
theorem Val.eq_of_proj {τ : S.Srt} {u v : Val S α Bool τ}
    (h₁ : u.map (fun _ : Unit => true) = v.map (fun _ : Unit => true))
    (h₂ : u.map (fun _ : Unit => false) = v.map (fun _ : Unit => false)) : u = v := by
  funext b
  cases b
  · exact congrFun h₂ ()
  · exact congrFun h₁ ()

/-- **A bi-process is determined by its two projections.** Hence a double configuration with a
single running process is determined by the pair of simple configurations it projects to,
which is what makes a diff-equivalence refutable: there is only one candidate witness. -/
theorem Proc.eq_of_proj {X Y : Proc S α Bool} (h₁ : X.fst = Y.fst) (h₂ : X.snd = Y.snd) :
    X = Y := by
  induction X generalizing Y with
  | nil => cases Y <;> simp_all
  | par P Q ihP ihQ =>
    cases Y with
    | par P' Q' =>
      simp only [Proc.fst, Proc.snd, Proc.map_par, Proc.par.injEq] at h₁ h₂
      rw [ihP h₁.1 h₂.1, ihQ h₁.2 h₂.2]
    | _ => simp_all
  | repl P ih =>
    cases Y with
    | repl P' =>
      simp only [Proc.fst, Proc.snd, Proc.map_repl, Proc.repl.injEq] at h₁ h₂
      exact congrArg _ (ih h₁ h₂)
    | _ => simp_all
  | input u x P ih =>
    cases Y with
    | input u' x' P' =>
      simp only [Proc.fst, Proc.snd, Proc.map_input, Proc.input.injEq] at h₁ h₂
      obtain ⟨rfl, rfl, hu, hx, hP⟩ := h₁
      obtain rfl := eq_of_heq hx
      obtain ⟨-, -, hu', -, hP'⟩ := h₂
      rw [Val.eq_of_proj (eq_of_heq hu) (eq_of_heq hu'), ih hP hP']
    | _ => simp_all
  | output u v P ih =>
    cases Y with
    | output u' v' P' =>
      simp only [Proc.fst, Proc.snd, Proc.map_output, Proc.output.injEq] at h₁ h₂
      obtain ⟨rfl, rfl, hu, hv, hP⟩ := h₁
      obtain ⟨-, -, hu', hv', hP'⟩ := h₂
      rw [Val.eq_of_proj (eq_of_heq hu) (eq_of_heq hu'),
        Val.eq_of_proj (eq_of_heq hv) (eq_of_heq hv'), ih hP hP']
    | _ => simp_all
  | ite u v P Q ihP ihQ =>
    cases Y with
    | ite u' v' P' Q' =>
      simp only [Proc.fst, Proc.snd, Proc.map_ite, Proc.ite.injEq] at h₁ h₂
      obtain ⟨rfl, hu, hv, hP, hQ⟩ := h₁
      obtain ⟨-, hu', hv', hP', hQ'⟩ := h₂
      rw [Val.eq_of_proj (eq_of_heq hu) (eq_of_heq hu'),
        Val.eq_of_proj (eq_of_heq hv) (eq_of_heq hv'), ihP hP hP', ihQ hQ hQ']
    | _ => simp_all
  | new x P ih =>
    cases Y with
    | new x' P' =>
      simp only [Proc.fst, Proc.snd, Proc.map_new, Proc.new.injEq] at h₁ h₂
      obtain ⟨rfl, hx, hP⟩ := h₁
      obtain rfl := eq_of_heq hx
      obtain ⟨-, -, hP'⟩ := h₂
      rw [ih hP hP']
    | _ => simp_all
  | wait P ih =>
    cases Y with
    | wait P' =>
      simp only [Proc.fst, Proc.snd, Proc.map_wait, Proc.wait.injEq] at h₁ h₂
      exact congrArg _ (ih h₁ h₂)
    | _ => simp_all

/-- A double configuration running a single process is determined by its projections. -/
theorem PreConfig.eq_of_proj_singleton {K K' : PreConfig S α Bool} {X X' : Proc S α Bool}
    (hK : K.running = {X}) (hK' : K'.running = {X'}) (hw : K.waiting = K'.waiting)
    (h₁ : K.fst = K'.fst) (h₂ : K.snd = K'.snd) : K = K' := by
  obtain ⟨N, Pe, Pa⟩ := K
  obtain ⟨N', Pe', Pa'⟩ := K'
  simp only [PreConfig.fst, PreConfig.snd, PreConfig.map, PreConfig.mk.injEq] at h₁ h₂ ⊢
  refine ⟨funext fun b => ?_, ?_, hw⟩
  · cases b
    · exact congrFun h₂.1 ()
    · exact congrFun h₁.1 ()
  · subst hK
    subst hK'
    rw [Proc.eq_of_proj (X := X) (Y := X') ?_ ?_]
    · simpa [Proc.fst] using h₁.2.1
    · simpa [Proc.snd] using h₂.2.1

/-! ## Divergence and reindexing -/

/-- Divergence survives a *surjective* reindexing: the two components that disagree have to
stay in the picture. In particular divergence is preserved by swapping the components of a
double configuration. -/
theorem Val.Div.map {E : Rules S α} {τ : S.Srt} {u v : Val S α ι τ} (h : Val.Div E u v)
    {f : ι' → ι} (hf : Function.Surjective f) : Val.Div E (u.map f) (v.map f) := by
  obtain ⟨hne, hnn⟩ := h
  constructor
  · intro hc
    exact hne fun i => by obtain ⟨i', rfl⟩ := hf i; exact hc i'
  · intro hc
    exact hnn fun i => by obtain ⟨i', rfl⟩ := hf i; exact hc i'

/-- Divergence survives a surjective reindexing. -/
theorem Diverges.map {E : Rules S α} {K : PreConfig S α ι} (h : Diverges E K) {f : ι' → ι}
    (hf : Function.Surjective f) : Diverges E (K.map f) := by
  cases h with
  | comm h => simpa [PreConfig.map, Proc.map] using Diverges.comm (h.map hf)
  | test h => simpa [PreConfig.map, Proc.map] using Diverges.test (h.map hf)

/-- The components restrict the same names: the convention of §3.1.4, under which the rule
(new) of Table 3.2 asks exactly what the rule (new) of Table 3.1 asks of each component. -/
def PreConfig.SimpleNames (K : PreConfig S α ι) : Prop := ∀ i j, K.names i = K.names j

/-- **Under the convention of §3.1.4 the rule (new) is always applicable.** With simple names a
name fresh for one component is fresh for all of them, which is what the side condition of (new)
asks for. -/
theorem exists_fresh_name_simpleNames [Kinds S] {N : ι → Finset S.Op} (hN : ∀ i j, N i = N j)
    (τ : S.Srt) : ∃ n : S.Op, Kinds.Nm n ∧ S.resSort n = τ ∧ ∀ i, n ∉ N i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain ⟨n, hn, hτ, -⟩ := exists_fresh_name (∅ : Finset S.Op) τ
    exact ⟨n, hn, hτ, fun i => (hι.false i).elim⟩
  · obtain ⟨i₀⟩ := hι
    obtain ⟨n, hn, hτ, hfresh⟩ := exists_fresh_name (N i₀) τ
    exact ⟨n, hn, hτ, fun i => by rw [hN i i₀]; exact hfresh⟩

/-- Reindexing keeps the names simple. -/
theorem PreConfig.SimpleNames.map {K : PreConfig S α ι} (h : K.SimpleNames) (f : ι' → ι) :
    (K.map f).SimpleNames := fun i j => h (f i) (f j)

section Transition

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op]

/-- Reaching a divergent configuration survives a surjective reindexing. -/
theorem DivergesStar.map {E : Rules S α} {K : PreConfig S α ι} (h : DivergesStar E K)
    {f : ι' → ι} (hf : Function.Surjective f) : DivergesStar E (K.map f) := by
  obtain ⟨K', hstep, hdiv⟩ := h
  exact ⟨K'.map f, hstep.map f, hdiv.map hf⟩

/-- Creating a name keeps the names simple, so the whole semantics stays inside the
convention of §3.1.4. -/
theorem Transition.simpleNames {E : Rules S α} {K K' : PreConfig S α ι}
    (h : Transition E K K') (hK : K.SimpleNames) : K'.SimpleNames := by
  induction h with
  | @new N Pe Pa τ x P n hn hτ hfresh =>
    exact fun i j => by
      change insert n (N i) = insert n (N j)
      rw [show N i = N j from hK i j]
  | _ => exact hK

/-- **Lifting a transition of one component.** If a configuration without divergence steps
in one component, it steps as a whole, and the step of the component is the projection of
that step. With `Transition.map` this is the inspection of the rules in the proof of
Theorem 3.4. -/
theorem Transition.of_map [Nonempty ι'] {E : Rules S α} {K₀ L : PreConfig S α ι'}
    (h : Transition E K₀ L) {K : PreConfig S α ι} {f : ι' → ι} (hK : K₀ = K.map f)
    (hsimple : K.SimpleNames) (hnd : ¬ Diverges E K) :
    ∃ K' : PreConfig S α ι, Transition E K K' ∧ K'.map f = L := by
  obtain ⟨i₀⟩ : Nonempty ι' := inferInstance
  obtain ⟨NK, PeK, PaK⟩ := K
  induction h with
  | @nil N Pe Pa =>
    simp only [PreConfig.map, PreConfig.mk.injEq] at hK
    obtain ⟨hN, hPe, hPa⟩ := hK
    obtain ⟨P, rest, rfl, hP, hrest⟩ := exists_cons_of_map_eq_cons hPe.symm
    obtain rfl := Proc.eq_nil_of_map hP
    exact ⟨⟨NK, rest, PaK⟩, .nil, by simp [PreConfig.map, ← hN, hrest, ← hPa]⟩
  | @par N Pe Pa P' Q' =>
    simp only [PreConfig.map, PreConfig.mk.injEq] at hK
    obtain ⟨hN, hPe, hPa⟩ := hK
    obtain ⟨P, rest, rfl, hP, hrest⟩ := exists_cons_of_map_eq_cons hPe.symm
    obtain ⟨P₀, Q₀, rfl, hP₀, hQ₀⟩ := Proc.exists_par_of_map hP
    exact ⟨⟨NK, P₀ ::ₘ Q₀ ::ₘ rest, PaK⟩, .par,
      by simp [PreConfig.map, ← hN, hrest, ← hPa, hP₀, hQ₀]⟩
  | @repl N Pe Pa P' =>
    simp only [PreConfig.map, PreConfig.mk.injEq] at hK
    obtain ⟨hN, hPe, hPa⟩ := hK
    obtain ⟨P, rest, rfl, hP, hrest⟩ := exists_cons_of_map_eq_cons hPe.symm
    obtain ⟨P₀, rfl, hP₀⟩ := Proc.exists_repl_of_map hP
    exact ⟨⟨NK, P₀ ::ₘ .repl P₀ ::ₘ rest, PaK⟩, .repl,
      by simp [PreConfig.map, Proc.map, ← hN, hrest, ← hPa, hP₀]⟩
  | @comm N Pe Pa τ υ u' v' x t' P' Q' hconv =>
    simp only [PreConfig.map, PreConfig.mk.injEq] at hK
    obtain ⟨hN, hPe, hPa⟩ := hK
    obtain ⟨Pin, rest, rfl, hPin, hrest⟩ := exists_cons_of_map_eq_cons hPe.symm
    obtain ⟨Pout, rest', rfl, hPout, hrest'⟩ := exists_cons_of_map_eq_cons hrest
    obtain ⟨u, P₀, rfl, hu, hP₀⟩ := Proc.exists_input_of_map hPin
    obtain ⟨v, t, Q₀, rfl, hv, ht, hQ₀⟩ := Proc.exists_output_of_map hPout
    rw [← hu, ← hv] at hconv
    have heqv : Val.Eqv E u v := by
      rcases Classical.em (Val.Eqv E u v) with hc | hc
      · exact hc
      · exact absurd (Diverges.comm ⟨hc, fun hn => hn (f i₀) (hconv i₀)⟩) hnd
    refine ⟨⟨NK, P₀.substVar x t ::ₘ Q₀ ::ₘ rest', PaK⟩, .comm heqv, ?_⟩
    simp [PreConfig.map, ← hN, hrest', ← hPa, hQ₀, Proc.substVar_map, hP₀, ht]
  | @test_true N Pe Pa τ u' v' P' Q' hconv =>
    simp only [PreConfig.map, PreConfig.mk.injEq] at hK
    obtain ⟨hN, hPe, hPa⟩ := hK
    obtain ⟨P, rest, rfl, hP, hrest⟩ := exists_cons_of_map_eq_cons hPe.symm
    obtain ⟨u, v, P₀, Q₀, rfl, hu, hv, hP₀, hQ₀⟩ := Proc.exists_ite_of_map hP
    rw [← hu, ← hv] at hconv
    have heqv : Val.Eqv E u v := by
      rcases Classical.em (Val.Eqv E u v) with hc | hc
      · exact hc
      · exact absurd (Diverges.test ⟨hc, fun hn => hn (f i₀) (hconv i₀)⟩) hnd
    exact ⟨⟨NK, P₀ ::ₘ rest, PaK⟩, .test_true heqv,
      by simp [PreConfig.map, ← hN, hrest, ← hPa, hP₀]⟩
  | @test_false N Pe Pa τ u' v' P' Q' hne =>
    simp only [PreConfig.map, PreConfig.mk.injEq] at hK
    obtain ⟨hN, hPe, hPa⟩ := hK
    obtain ⟨P, rest, rfl, hP, hrest⟩ := exists_cons_of_map_eq_cons hPe.symm
    obtain ⟨u, v, P₀, Q₀, rfl, hu, hv, hP₀, hQ₀⟩ := Proc.exists_ite_of_map hP
    rw [← hu, ← hv] at hne
    have hneqv : Val.Neqv E u v := by
      rcases Classical.em (Val.Neqv E u v) with hc | hc
      · exact hc
      · exact absurd (Diverges.test ⟨fun he => hne i₀ (he (f i₀)), hc⟩) hnd
    exact ⟨⟨NK, Q₀ ::ₘ rest, PaK⟩, .test_false hneqv,
      by simp [PreConfig.map, ← hN, hrest, ← hPa, hQ₀]⟩
  | @new N Pe Pa τ x P' n hn hτ hfresh =>
    simp only [PreConfig.map, PreConfig.mk.injEq] at hK
    obtain ⟨hN, hPe, hPa⟩ := hK
    obtain ⟨P, rest, rfl, hP, hrest⟩ := exists_cons_of_map_eq_cons hPe.symm
    obtain ⟨P₀, rfl, hP₀⟩ := Proc.exists_new_of_map hP
    have hfresh' : ∀ i, n ∉ NK i := by
      intro i
      have hi := hfresh i₀
      rw [hN] at hi
      simpa [show NK (f i₀) = NK i from hsimple (f i₀) i] using hi
    refine ⟨⟨fun i => insert n (NK i), P₀.substVar x (fun _ => nameTerm hn hτ) ::ₘ rest, PaK⟩,
      .new hn hτ hfresh', ?_⟩
    simp [PreConfig.map, hN, hrest, ← hPa, Proc.substVar_map, hP₀, Function.comp_def]
  | @wait N Pe Pa P' =>
    simp only [PreConfig.map, PreConfig.mk.injEq] at hK
    obtain ⟨hN, hPe, hPa⟩ := hK
    obtain ⟨P, rest, rfl, hP, hrest⟩ := exists_cons_of_map_eq_cons hPe.symm
    obtain ⟨P₀, rfl, hP₀⟩ := Proc.exists_wait_of_map hP
    exact ⟨⟨NK, rest, P₀ ::ₘ PaK⟩, .wait,
      by simp [PreConfig.map, ← hN, hrest, ← hPa, hP₀]⟩
  | @next N Pe Pa hPa0 =>
    simp only [PreConfig.map, PreConfig.mk.injEq] at hK
    obtain ⟨hN, hPe, hPa⟩ := hK
    refine ⟨⟨NK, PaK, 0⟩, .next ?_, by simp [PreConfig.map, ← hN, ← hPa]⟩
    intro hc
    exact hPa0 (by rw [hPa, hc]; simp)

end Transition

end Specification
