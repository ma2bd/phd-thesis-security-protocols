import Specification.SymbNames
import Specification.SymbRename
import Specification.Bounds

/-!
# §3.5.1: the search is finite

After `lem:renom_sem_symb` the thesis writes: "Ce lemme nous permet de considérer les configurations
symboliques modulo `≅nam`. Dans ces conditions, la sémantique symbolique devient à branchement fini.
Par le lemme de König et le théorème 3.15, la décision de la diff-équivalence se ramène donc à un
nombre fini de problèmes de S-équivalence."

This file proves that sentence. Rather than quotient by `≅nam`, it exhibits *representatives*:
`succs J` is a finite list of successors of `J` — one per rule and per choice of the processes the
rule consumes, the fresh symbols taken canonically — and every successor of `J` is `≅nam` to one of
them (`exists_mem_succs`). Since divergence is invariant under `≅nam` (`lem:renom_sem_symb`, both
halves) and every rule drops the measure of a finite configuration, iterating `succs` for
`J.measure` steps collects a finite list of constraint systems, one of which fails S-equivalence
exactly when `J` diverges: `symbDivergesStar_iff_exists_mem_sysList`.

The list `succs J` is not merely finite: its length is quadratic in the number of running processes
(`length_succs_le`), hence in the measure and so in the size of `J` (`length_succs_le_measure`).
That is the polynomial bound on the branching that the NP argument of `th:dec_sem_symb`(1) needs,
over and above the finiteness that the König sentence needs. The *whole* collected list is of course
exponential in the measure, which is why that argument guesses one branch rather than enumerating.

The lists are noncomputable — the fresh symbols are chosen from the infinite supplies of §3.1.1 —
so this is the thesis' reduction to finitely many S-equivalence problems, not an algorithm.
-/

namespace Specification

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## Singling out one element of a list

The rules consume one or two of the running processes. Enumerating the ways to do that needs the
decompositions `l = b :: l'` of a multiset, up to the order of `l'`, and `Multiset.erase` would
ask for decidable equality of processes. `picks` avoids it. -/

/-- Every way of singling out one element of a list. -/
def picks {β : Type} : List β → List (β × List β)
  | [] => []
  | b :: l => (b, l) :: (picks l).map fun p => (p.1, b :: p.2)

/-- What `picks` returns are decompositions. -/
theorem cons_of_mem_picks {β : Type} : ∀ {l : List β} {p : β × List β}, p ∈ picks l →
    (↑l : Multiset β) = p.1 ::ₘ ↑p.2
  | b :: l, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · rfl
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      rw [show ((↑(b :: l) : Multiset β)) = b ::ₘ ↑l from rfl, cons_of_mem_picks hq]
      exact (Multiset.cons_swap _ _ _).symm

/-- And every decomposition is one of them. -/
theorem exists_mem_picks {β : Type} : ∀ {l : List β} {b : β} {m : Multiset β},
    (↑l : Multiset β) = b ::ₘ m → ∃ p ∈ picks l, p.1 = b ∧ (↑p.2 : Multiset β) = m
  | [], b, m, h => by simp at h
  | b₀ :: l, b, m, h => by
    have h' : b₀ ::ₘ (↑l : Multiset β) = b ::ₘ m := h
    rcases Multiset.cons_eq_cons.mp h' with ⟨rfl, rfl⟩ | ⟨-, cs, hl, hm⟩
    · exact ⟨(b₀, l), List.mem_cons_self .., rfl, rfl⟩
    · obtain ⟨q, hq, rfl, rfl⟩ := exists_mem_picks hl
      refine ⟨(q.1, b₀ :: q.2), List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q, hq, rfl⟩), rfl, ?_⟩
      rw [hm]
      rfl

theorem length_picks {β : Type} : ∀ l : List β, (picks l).length = l.length
  | [] => rfl
  | b :: l => by
    rw [picks, List.length_cons, List.length_map, length_picks l, List.length_cons]

/-- A uniform bound on the lists a `flatMap` concatenates bounds its length. -/
theorem length_flatMap_le {β γ : Type} {c : ℕ} {f : β → List γ} : ∀ {l : List β},
    (∀ p ∈ l, (f p).length ≤ c) → (l.flatMap f).length ≤ l.length * c
  | [], _ => by simp
  | b :: l, h => by
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul,
      Nat.add_comm (l.length * c) c]
    exact Nat.add_le_add (h b (List.mem_cons_self ..))
      (length_flatMap_le fun p hp => h p (List.mem_cons_of_mem _ hp))

/-- Every process costs at least one instruction. -/
theorem card_le_sum_instr (s : Multiset (Proc S α ι)) :
    Multiset.card s ≤ (s.map Proc.instr).sum := by
  refine Multiset.induction_on s ?_ ?_
  · simp
  · intro P s ih
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons, Nat.add_comm P.instr]
    exact Nat.add_le_add ih P.instr_pos

/-- A configuration has at most as many running processes as instructions. -/
theorem card_running_le_instr (K : PreConfig S α ι) : Multiset.card K.running ≤ K.instr :=
  (card_le_sum_instr K.running).trans (by rw [PreConfig.instr]; exact Nat.le_add_right _ _)

/-! ## The communication successor is a successor -/

section CommDef

variable [DecidableEq (Sigma α)] [DecidableEq S.Srt]

/-- The successor a communication between `R` and `R'` gives, when the two are an input and an
output whose channels and messages have matching sorts. -/
noncomputable def succComm (J : SymbConfig S α ι) (R R' : Proc S α ι)
    (Pe' : Multiset (Proc S α ι)) : List (SymbConfig S α ι) :=
  match R, R' with
  | @Proc.input _ _ _ τ₁ υ₁ u x P, @Proc.output _ _ _ τ₂ υ₂ v t Q =>
      if hτ : τ₂ = τ₁ then
        if hυ : υ₂ = υ₁ then
          [⟨⟨J.config.names, P.substVar x (hυ ▸ t) ::ₘ Q ::ₘ Pe', J.config.waiting⟩,
            J.sys ++ [.eq u (hτ ▸ v)]⟩]
        else []
      else []
  | _, _ => []

/-- And (comm) offers at most one per ordered pair. -/
theorem length_succComm_le (J : SymbConfig S α ι) (R R' : Proc S α ι)
    (Pe' : Multiset (Proc S α ι)) : (succComm J R R' Pe').length ≤ 1 := by
  cases R with
  | input u x P =>
    cases R' with
    | output v t Q =>
      rw [succComm]
      split
      · split
        · simp
        · simp
      · simp
    | _ => simp [succComm]
  | _ => simp [succComm]

end CommDef

/-! ## The canonical fresh variables -/

section Fresh

variable [∀ τ : S.Srt, Infinite (α τ)]


/-- A variable of sort `υ` fresh for a system, a configuration and a finite set: the side
conditions of (recv) and (send) can always be met. -/
noncomputable def freshVar (υ : S.Srt) (Γ : CSystem S α ι) (K : PreConfig S α ι)
    (F : Finset (Sigma α)) : α υ := (exists_fresh_config υ Γ K F).choose

theorem freshVar_notMem_csBound (υ : S.Srt) (Γ : CSystem S α ι) (K : PreConfig S α ι)
    (F : Finset (Sigma α)) : (⟨υ, freshVar υ Γ K F⟩ : Sigma α) ∉ csBound Γ :=
  (exists_fresh_config υ Γ K F).choose_spec.1

theorem freshVar_notMem_boundVars (υ : S.Srt) (Γ : CSystem S α ι) (K : PreConfig S α ι)
    (F : Finset (Sigma α)) : (⟨υ, freshVar υ Γ K F⟩ : Sigma α) ∉ K.boundVars :=
  (exists_fresh_config υ Γ K F).choose_spec.2.1

theorem freshVar_notMem (υ : S.Srt) (Γ : CSystem S α ι) (K : PreConfig S α ι)
    (F : Finset (Sigma α)) : (⟨υ, freshVar υ Γ K F⟩ : Sigma α) ∉ F :=
  (exists_fresh_config υ Γ K F).choose_spec.2.2

/-- The first variable a rule canonically takes: (recv) uses it for the message received,
(send) for the channel. -/
noncomputable def canonVar₁ (J : SymbConfig S α ι) (υ : S.Srt) : α υ :=
  freshVar υ J.sys J.config ∅

/-- The second one, distinct from the first: (recv) uses it for the channel, (send) for the
parameter under which it publishes. -/
noncomputable def canonVar₂ (J : SymbConfig S α ι) (υ τ : S.Srt) : α τ :=
  freshVar τ J.sys J.config {⟨υ, canonVar₁ J υ⟩}

theorem canonVar₂_ne (J : SymbConfig S α ι) (υ τ : S.Srt) :
    (⟨τ, canonVar₂ J υ τ⟩ : Sigma α) ≠ ⟨υ, canonVar₁ J υ⟩ := by
  intro hc
  have h : (⟨τ, canonVar₂ J υ τ⟩ : Sigma α) ∈ ({⟨υ, canonVar₁ J υ⟩} : Finset (Sigma α)) :=
    Finset.mem_singleton.mpr hc
  exact freshVar_notMem τ J.sys J.config _ h


end Fresh

variable [Kinds S]

/-! ## The canonical fresh name -/

section Canon

variable [DecidableEq S.Op] [Fintype ι]

/-- The name the rule (new) canonically creates: a name of the right sort, fresh for every
component. -/
noncomputable def freshName (N : ι → Finset S.Op) (τ : S.Srt) : S.Op :=
  (exists_fresh_name (Finset.univ.biUnion N) τ).choose

theorem freshName_nm (N : ι → Finset S.Op) (τ : S.Srt) : Kinds.Nm (freshName N τ) :=
  (exists_fresh_name (Finset.univ.biUnion N) τ).choose_spec.1

theorem freshName_resSort (N : ι → Finset S.Op) (τ : S.Srt) :
    S.resSort (freshName N τ) = τ :=
  (exists_fresh_name (Finset.univ.biUnion N) τ).choose_spec.2.1

theorem freshName_notMem (N : ι → Finset S.Op) (τ : S.Srt) (i : ι) :
    freshName N τ ∉ N i := fun hc =>
  (exists_fresh_name (Finset.univ.biUnion N) τ).choose_spec.2.2
    (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hc⟩)

end Canon

/-! ## The successor a communication gives

The rule (comm) consumes two processes, and the sorts of the two channels and of the message have
to agree, which is where decidable equality of sorts is used. -/

section Comm

variable [DecidableEq (Sigma α)] [DecidableEq S.Op] [DecidableEq S.Srt]

theorem succComm_transition {J : SymbConfig S α ι} {R R' : Proc S α ι}
    {Pe' : Multiset (Proc S α ι)} (hdec : J.config.running = R ::ₘ R' ::ₘ Pe') :
    ∀ J' ∈ succComm J R R' Pe', SymbTransition J J' := by
  obtain ⟨⟨N, Pe, Pa⟩, Γ⟩ := J
  subst hdec
  intro J' hJ'
  cases R with
  | input u x P =>
    cases R' with
    | output v t Q =>
      rw [succComm] at hJ'
      split at hJ'
      · split at hJ'
        · subst_vars
          rw [List.mem_singleton] at hJ'
          subst hJ'
          exact .comm
        · simp at hJ'
      · simp at hJ'
    | _ => simp [succComm] at hJ'
  | _ => simp [succComm] at hJ'

end Comm

/-! ## The successors a single process gives -/

section One

variable [DecidableEq (Sigma α)] [DecidableEq S.Op] [∀ τ : S.Srt, Infinite (α τ)] [Fintype ι]

/-- The successors of `J` that consume the process `R`, the rest of the running processes being
`Pe'`. Every rule but (comm) and (next) is here, with canonical fresh symbols. -/
noncomputable def succOne (J : SymbConfig S α ι) (R : Proc S α ι)
    (Pe' : Multiset (Proc S α ι)) : List (SymbConfig S α ι) :=
  match R with
  | .nil => [⟨⟨J.config.names, Pe', J.config.waiting⟩, J.sys⟩]
  | .par P Q => [⟨⟨J.config.names, P ::ₘ Q ::ₘ Pe', J.config.waiting⟩, J.sys⟩]
  | .repl P => [⟨⟨J.config.names, P ::ₘ .repl P ::ₘ Pe', J.config.waiting⟩, J.sys⟩]
  | .ite u v P Q =>
      [⟨⟨J.config.names, P ::ₘ Pe', J.config.waiting⟩, J.sys ++ [.eq u v]⟩,
        ⟨⟨J.config.names, Q ::ₘ Pe', J.config.waiting⟩, J.sys ++ [.neq u v]⟩]
  | @Proc.new _ _ _ τ x P =>
      [⟨⟨fun i => insert (freshName J.config.names τ) (J.config.names i),
          P.substVar x (fun _ => nameTerm (freshName_nm J.config.names τ)
            (freshName_resSort J.config.names τ)) ::ₘ Pe', J.config.waiting⟩, J.sys⟩]
  | .wait P => [⟨⟨J.config.names, Pe', P ::ₘ J.config.waiting⟩, J.sys⟩]
  | @Proc.input _ _ _ τ υ u x P =>
      [⟨⟨J.config.names, P.substVar x (fun _ => .var (canonVar₁ J υ)) ::ₘ Pe', J.config.waiting⟩,
        J.sys ++ [.ded (canonVar₁ J υ), .ded (canonVar₂ J υ τ),
          .eq (fun _ => .var (canonVar₂ J υ τ)) u]⟩]
  | @Proc.output _ _ _ τ υ u t Q =>
      [⟨⟨J.config.names, Q ::ₘ Pe', J.config.waiting⟩,
        J.sys ++ [.ded (canonVar₁ J τ), .eq (fun _ => .var (canonVar₁ J τ)) u,
          .pub (canonVar₂ J τ υ) t]⟩]

theorem succOne_transition {J : SymbConfig S α ι} {R : Proc S α ι} {Pe' : Multiset (Proc S α ι)}
    (hdec : J.config.running = R ::ₘ Pe') : ∀ J' ∈ succOne J R Pe', SymbTransition J J' := by
  obtain ⟨⟨N, Pe, Pa⟩, Γ⟩ := J
  subst hdec
  intro J' hJ'
  cases R with
  | nil =>
    rw [succOne, List.mem_singleton] at hJ'
    subst hJ'
    exact .nil
  | par P Q =>
    rw [succOne, List.mem_singleton] at hJ'
    subst hJ'
    exact .par
  | repl P =>
    rw [succOne, List.mem_singleton] at hJ'
    subst hJ'
    exact .repl
  | ite u v P Q =>
    rw [succOne, List.mem_cons, List.mem_singleton] at hJ'
    rcases hJ' with rfl | rfl
    · exact .test_true
    · exact .test_false
  | new x P =>
    rw [succOne, List.mem_singleton] at hJ'
    subst hJ'
    exact .new (freshName_nm _ _) (freshName_resSort _ _) (freshName_notMem _ _)
  | wait P =>
    rw [succOne, List.mem_singleton] at hJ'
    subst hJ'
    exact .wait
  | input u x P =>
    rw [succOne, List.mem_singleton] at hJ'
    subst hJ'
    exact .recv (freshVar_notMem_csBound _ _ _ _) (freshVar_notMem_csBound _ _ _ _)
      (canonVar₂_ne _ _ _).symm (freshVar_notMem_boundVars _ _ _ _)
      (freshVar_notMem_boundVars _ _ _ _)
  | output u t Q =>
    rw [succOne, List.mem_singleton] at hJ'
    subst hJ'
    exact .send (freshVar_notMem_csBound _ _ _ _) (freshVar_notMem_csBound _ _ _ _)
      (canonVar₂_ne _ _ _).symm (freshVar_notMem_boundVars _ _ _ _)
      (freshVar_notMem_boundVars _ _ _ _)

/-- A rule consuming one process offers at most two successors — two only for (test-1)/(test-2),
which is the one rule that branches. -/
theorem length_succOne_le (J : SymbConfig S α ι) (R : Proc S α ι)
    (Pe' : Multiset (Proc S α ι)) : (succOne J R Pe').length ≤ 2 := by
  cases R <;> simp [succOne]

end One

/-! ## The successors the search explores -/

section Succ

variable [DecidableEq (Sigma α)] [DecidableEq S.Op] [DecidableEq S.Srt]
  [∀ τ : S.Srt, Infinite (α τ)] [Fintype ι]

/-- **The successors the search explores**: (next) if a process waits, then one list per choice
of the process a rule consumes, then one per ordered pair of processes for (comm). -/
noncomputable def succs (J : SymbConfig S α ι) : List (SymbConfig S α ι) :=
  (if Multiset.card J.config.waiting = 0 then []
    else [⟨⟨J.config.names, J.config.waiting, 0⟩, J.sys⟩])
  ++ (picks J.config.running.toList).flatMap (fun p => succOne J p.1 ↑p.2)
  ++ (picks J.config.running.toList).flatMap
      (fun p => (picks p.2).flatMap fun q => succComm J p.1 q.1 ↑q.2)

/-- Every one of them is a successor. -/
theorem mem_succs_transition {J J' : SymbConfig S α ι} (h : J' ∈ succs J) :
    SymbTransition J J' := by
  obtain ⟨⟨N, Pe, Pa⟩, Γ⟩ := J
  rw [succs] at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · split at h
      · simp at h
      · rename_i hc
        rw [List.mem_singleton] at h
        subst h
        exact .next fun hz => hc (by rw [hz]; exact Multiset.card_zero)
    · obtain ⟨p, hp, hJ'⟩ := List.mem_flatMap.mp h
      refine succOne_transition ?_ J' hJ'
      rw [show (⟨⟨N, Pe, Pa⟩, Γ⟩ : SymbConfig S α ι).config.running = Pe from rfl,
        ← Multiset.coe_toList Pe]
      exact cons_of_mem_picks hp
  · obtain ⟨p, hp, h2⟩ := List.mem_flatMap.mp h
    obtain ⟨q, hq, hJ'⟩ := List.mem_flatMap.mp h2
    refine succComm_transition ?_ J' hJ'
    rw [show (⟨⟨N, Pe, Pa⟩, Γ⟩ : SymbConfig S α ι).config.running = Pe from rfl,
      ← Multiset.coe_toList Pe, cons_of_mem_picks hp, cons_of_mem_picks hq]

end Succ

/-! ## The branching is bounded, not merely finite

`th:dec_sem_symb`(1) needs more than the finiteness of `succs J`: "le nombre de transitions
possibles à partir d'une configuration symbolique est borné polynomialement par sa taille: choisir
une transition, c'est choisir la règle et le (ou les deux) processus concernés". That is exactly how
`succs` is built, so the bound is a count of its three parts: at most one (next) step, at most two
successors per running process, and at most one per ordered pair of them. What is *not* polynomial
is the whole list `sysListUpto` collects — the search tree is exponential, which is why the NP
argument guesses one branch of it instead of enumerating. -/

section Bound

variable [DecidableEq (Sigma α)] [DecidableEq S.Op] [DecidableEq S.Srt]
  [∀ τ : S.Srt, Infinite (α τ)] [Fintype ι]

/-- **The branching is quadratic in the number of running processes**: with `k` of them, at most
`1 + 2k + k²` successors — one (next) step, two per process for the one rule that branches, and
one per ordered pair for (comm). -/
theorem length_succs_le (J : SymbConfig S α ι) :
    (succs J).length ≤ 1 + Multiset.card J.config.running * 2
      + Multiset.card J.config.running * Multiset.card J.config.running := by
  have hpicks : (picks J.config.running.toList).length = Multiset.card J.config.running := by
    rw [length_picks, Multiset.length_toList]
  have h1 : ((if Multiset.card J.config.waiting = 0 then []
      else [(⟨⟨J.config.names, J.config.waiting, 0⟩, J.sys⟩ : SymbConfig S α ι)])).length ≤ 1 := by
    split <;> simp
  have h2 : ((picks J.config.running.toList).flatMap fun p => succOne J p.1 ↑p.2).length
      ≤ Multiset.card J.config.running * 2 :=
    (length_flatMap_le fun p _ => length_succOne_le J p.1 ↑p.2).trans_eq (by rw [hpicks])
  have h3 : ((picks J.config.running.toList).flatMap
      fun p => (picks p.2).flatMap fun q => succComm J p.1 q.1 ↑q.2).length
      ≤ Multiset.card J.config.running * Multiset.card J.config.running := by
    refine (length_flatMap_le (c := Multiset.card J.config.running) fun p hp => ?_).trans_eq
      (by rw [hpicks])
    have hlen : Multiset.card J.config.running = p.2.length + 1 := by
      have h := congrArg Multiset.card (cons_of_mem_picks hp)
      rwa [Multiset.coe_card, Multiset.card_cons, Multiset.coe_card, Multiset.length_toList] at h
    calc ((picks p.2).flatMap fun q => succComm J p.1 q.1 ↑q.2).length
        ≤ (picks p.2).length * 1 :=
          length_flatMap_le fun q _ => length_succComm_le J p.1 q.1 ↑q.2
      _ = p.2.length := by rw [length_picks, Nat.mul_one]
      _ ≤ Multiset.card J.config.running := by omega
  rw [succs, List.length_append, List.length_append]
  exact Nat.add_le_add (Nat.add_le_add h1 h2) h3

/-- **The bound in the thesis' terms**: the number of transitions out of a symbolic configuration
is quadratic in its measure, hence polynomial in its size — "le nombre de transitions possibles à
partir d'une configuration symbolique est borné polynomialement par sa taille". -/
theorem length_succs_le_measure (J : SymbConfig S α ι) :
    (succs J).length ≤ 1 + J.measure * 2 + J.measure * J.measure := by
  have hk : Multiset.card J.config.running ≤ J.measure :=
    (card_running_le_instr J.config).trans (by rw [SymbConfig.measure]; omega)
  exact (length_succs_le J).trans
    (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_right 2 hk)) (Nat.mul_le_mul hk hk))

end Bound

/-! ## `≅nam` and membership in `succs` -/

section Cong

variable [DecidableEq S.Op]

/-- `≅nam` of §3.5.1: two configurations that differ by a renaming of the variables and one of
the names. -/
def CongNam (J₁ J₂ : SymbConfig S α ι) : Prop :=
  ∃ (r : VRen α) (ρ : Renaming S), J₂ = (J₁.vren r).rename ρ

theorem CongNam.refl (J : SymbConfig S α ι) : CongNam J J :=
  ⟨VRen.id, Renaming.id, by rw [SymbConfig.vren_id, SymbConfig.rename_id]⟩

theorem CongNam.of_vren (r : VRen α) (J : SymbConfig S α ι) : CongNam J (J.vren r) :=
  ⟨r, Renaming.id, by rw [SymbConfig.rename_id]⟩

theorem CongNam.of_rename (ρ : Renaming S) (J : SymbConfig S α ι) : CongNam J (J.rename ρ) :=
  ⟨VRen.id, ρ, by rw [SymbConfig.vren_id]⟩

variable [DecidableEq (Sigma α)]

/-- **Divergence is invariant under `≅nam`**: `lem:renom_sem_symb`, its two halves together. -/
theorem symbDivergesStar_congNam [∀ τ : S.Srt, Infinite (α τ)] {E : Rules S α}
    (hfree : FreeNames E) {J₁ J₂ : SymbConfig S α Bool} (h : CongNam J₁ J₂) :
    SymbDivergesStar E J₂ ↔ SymbDivergesStar E J₁ := by
  obtain ⟨r, ρ, rfl⟩ := h
  rw [symbDivergesStar_rename_iff ρ hfree, symbDivergesStar_vren r]

end Cong

section Mem

variable [DecidableEq (Sigma α)] [DecidableEq S.Op] [DecidableEq S.Srt]
  [∀ τ : S.Srt, Infinite (α τ)] [Fintype ι]

theorem mem_succs_of_succOne {J J' : SymbConfig S α ι} {R : Proc S α ι}
    {Pe' : Multiset (Proc S α ι)} (hdec : J.config.running = R ::ₘ Pe')
    (h : J' ∈ succOne J R Pe') : J' ∈ succs J := by
  obtain ⟨p, hp, hp1, hp2⟩ :=
    exists_mem_picks ((Multiset.coe_toList J.config.running).trans hdec)
  rw [succs, List.mem_append, List.mem_append]
  refine Or.inl (Or.inr (List.mem_flatMap.mpr ⟨p, hp, ?_⟩))
  rw [hp1, hp2]
  exact h

theorem mem_succs_of_succComm {J J' : SymbConfig S α ι} {R R' : Proc S α ι}
    {Pe' : Multiset (Proc S α ι)} (hdec : J.config.running = R ::ₘ R' ::ₘ Pe')
    (h : J' ∈ succComm J R R' Pe') : J' ∈ succs J := by
  obtain ⟨p, hp, hp1, hp2⟩ :=
    exists_mem_picks ((Multiset.coe_toList J.config.running).trans hdec)
  obtain ⟨q, hq, hq1, hq2⟩ := exists_mem_picks (β := Proc S α ι) hp2
  rw [succs, List.mem_append, List.mem_append]
  refine Or.inr (List.mem_flatMap.mpr ⟨p, hp, List.mem_flatMap.mpr ⟨q, hq, ?_⟩⟩)
  rw [hp1, hq1, hq2]
  exact h

theorem mem_succs_next {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)}
    {Γ : CSystem S α ι} (hPa : Pa ≠ 0) :
    (⟨⟨N, Pa, 0⟩, Γ⟩ : SymbConfig S α ι) ∈ succs ⟨⟨N, Pe, Pa⟩, Γ⟩ := by
  rw [succs, List.mem_append, List.mem_append]
  refine Or.inl (Or.inl ?_)
  rw [ite_eq_right (fun hc => hPa (Multiset.card_eq_zero.mp hc))]
  exact List.mem_singleton_self _

end Mem

/-! ## Every successor is one of them up to `≅nam` -/

section Complete

variable [DecidableEq (Sigma α)] [DecidableEq S.Op] [DecidableEq S.Srt]
  [∀ τ : S.Srt, Infinite (α τ)] [Fintype ι]

/-- **The symbolic semantics is finitely branching modulo `≅nam`**: every successor of a
well-formed configuration whose names are recorded is `≅nam` to one of the finitely many members
of `succs J`. The only unbounded choice a rule makes is the fresh symbol it introduces, and that
choice is immaterial — for variables by `Specification/Replay.lean`, for names by
`Specification/SymbNames.lean`. -/
theorem exists_mem_succs {J J₂ : SymbConfig S α ι} (hwf : J.WF) (hnm : J.NamesIn)
    (h : SymbTransition J J₂) : ∃ J' ∈ succs J, CongNam J₂ J' := by
  cases h with
  | @nil N Pe Pa Γ =>
    refine ⟨⟨⟨N, Pe, Pa⟩, Γ⟩,
      mem_succs_of_succOne (R := .nil) (Pe' := Pe) rfl ?_, CongNam.refl _⟩
    rw [succOne]
    exact List.mem_singleton_self _
  | @par N Pe Pa P Q Γ =>
    refine ⟨⟨⟨N, P ::ₘ Q ::ₘ Pe, Pa⟩, Γ⟩,
      mem_succs_of_succOne (R := .par P Q) (Pe' := Pe) rfl ?_, CongNam.refl _⟩
    rw [succOne]
    exact List.mem_singleton_self _
  | @repl N Pe Pa P Γ =>
    refine ⟨⟨⟨N, P ::ₘ .repl P ::ₘ Pe, Pa⟩, Γ⟩,
      mem_succs_of_succOne (R := .repl P) (Pe' := Pe) rfl ?_, CongNam.refl _⟩
    rw [succOne]
    exact List.mem_singleton_self _
  | @comm N Pe Pa τ υ u v x t P Q Γ =>
    refine ⟨⟨⟨N, P.substVar x t ::ₘ Q ::ₘ Pe, Pa⟩, Γ ++ [.eq u v]⟩,
      mem_succs_of_succComm (R := .input u x P) (R' := .output v t Q) (Pe' := Pe) rfl ?_,
      CongNam.refl _⟩
    rw [succComm]
    simp
  | @test_true N Pe Pa τ u v P Q Γ =>
    refine ⟨⟨⟨N, P ::ₘ Pe, Pa⟩, Γ ++ [.eq u v]⟩,
      mem_succs_of_succOne (R := .ite u v P Q) (Pe' := Pe) rfl ?_, CongNam.refl _⟩
    rw [succOne]
    exact List.mem_cons_self ..
  | @test_false N Pe Pa τ u v P Q Γ =>
    refine ⟨⟨⟨N, Q ::ₘ Pe, Pa⟩, Γ ++ [.neq u v]⟩,
      mem_succs_of_succOne (R := .ite u v P Q) (Pe' := Pe) rfl ?_, CongNam.refl _⟩
    rw [succOne]
    exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  | @new N Pe Pa τ x P Γ n hn hτ hfresh =>
    obtain ⟨ρ, hρ⟩ := exists_rename_new hn hτ hfresh (freshName_nm N τ)
      (freshName_resSort N τ) (freshName_notMem N τ) hnm.1.1 hnm.1.2 hnm.2
    refine ⟨_, ?_, CongNam.of_rename ρ _⟩
    rw [← hρ]
    exact mem_succs_of_succOne (R := .new x P) (Pe' := Pe) rfl
      (by rw [succOne]; exact List.mem_singleton_self _)
  | @wait N Pe Pa P Γ =>
    refine ⟨⟨⟨N, Pe, P ::ₘ Pa⟩, Γ⟩,
      mem_succs_of_succOne (R := .wait P) (Pe' := Pe) rfl ?_, CongNam.refl _⟩
    rw [succOne]
    exact List.mem_singleton_self _
  | @next N Pe Pa Γ hPa => exact ⟨⟨⟨N, Pa, 0⟩, Γ⟩, mem_succs_next hPa, CongNam.refl _⟩
  | @recv N Pe Pa τ υ u x y z P Γ hy hz hyz hyb hzb =>
    obtain ⟨r, hr⟩ := exists_vren_recv
      (y₂ := canonVar₁ ⟨⟨N, .input u x P ::ₘ Pe, Pa⟩, Γ⟩ υ)
      (z₂ := canonVar₂ ⟨⟨N, .input u x P ::ₘ Pe, Pa⟩, Γ⟩ υ τ) hwf hy hyb hz hzb hyz
      (freshVar_notMem_csBound _ _ _ _) (freshVar_notMem_boundVars _ _ _ _)
      (freshVar_notMem_csBound _ _ _ _) (freshVar_notMem_boundVars _ _ _ _)
      (canonVar₂_ne _ _ _).symm
    refine ⟨_, ?_, CongNam.of_vren r _⟩
    rw [← hr]
    exact mem_succs_of_succOne (R := .input u x P) (Pe' := Pe) rfl
      (by rw [succOne]; exact List.mem_singleton_self _)
  | @send N Pe Pa τ υ u t z w Q Γ hz hw hzw hzb hwb =>
    obtain ⟨r, hr⟩ := exists_vren_send
      (z₂ := canonVar₁ ⟨⟨N, .output u t Q ::ₘ Pe, Pa⟩, Γ⟩ τ)
      (w₂ := canonVar₂ ⟨⟨N, .output u t Q ::ₘ Pe, Pa⟩, Γ⟩ τ υ) hwf hz hzb hw hwb hzw
      (freshVar_notMem_csBound _ _ _ _) (freshVar_notMem_boundVars _ _ _ _)
      (freshVar_notMem_csBound _ _ _ _) (freshVar_notMem_boundVars _ _ _ _)
      (canonVar₂_ne _ _ _).symm
    refine ⟨_, ?_, CongNam.of_vren r _⟩
    rw [← hr]
    exact mem_succs_of_succOne (R := .output u t Q) (Pe' := Pe) rfl
      (by rw [succOne]; exact List.mem_singleton_self _)

end Complete

/-! ## The finitely many S-equivalence problems -/

section Search

variable [DecidableEq (Sigma α)] [DecidableEq S.Op] [DecidableEq S.Srt]
  [∀ τ : S.Srt, Infinite (α τ)] [Fintype ι]

/-- The constraint systems the search collects from `J` with a budget of `n` steps: the system `J`
carries, and those its canonical successors collect with one step less. -/
noncomputable def sysListUpto : ℕ → SymbConfig S α ι → List (CSystem S α ι)
  | 0, J => [J.sys]
  | n + 1, J => J.sys :: (succs J).flatMap (sysListUpto n)

/-- Every system collected is the system of a configuration the run reaches. -/
theorem exists_transitions_of_mem_sysListUpto : ∀ {n : ℕ} {J : SymbConfig S α ι}
    {Γ : CSystem S α ι}, Γ ∈ sysListUpto n J → ∃ J', SymbTransitions J J' ∧ J'.sys = Γ
  | 0, J, Γ, h => by
    rw [sysListUpto, List.mem_singleton] at h
    exact ⟨J, .refl, h.symm⟩
  | n + 1, J, Γ, h => by
    rw [sysListUpto, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨J, .refl, rfl⟩
    · obtain ⟨J₁, hJ₁, h⟩ := List.mem_flatMap.mp h
      obtain ⟨J', hsteps, hΓ⟩ := exists_transitions_of_mem_sysListUpto h
      exact ⟨J', (Relation.ReflTransGen.single (mem_succs_transition hJ₁)).trans hsteps, hΓ⟩

variable {E : Rules S α}

/-- **A divergent run is found within the budget**: if `J` is finite, well-formed, records its names
and has measure at most `n`, then one of the systems collected with budget `n` already has
non-S-equivalent projections. Each step of the run is replaced by the canonical successor it is
`≅nam` to, which changes neither divergence (`lem:renom_sem_symb`) nor the invariants, and drops the
measure. -/
theorem exists_mem_sysListUpto : ∀ {n : ℕ} {J : SymbConfig S α Bool}, FreeNames E →
    J.config.NoRepl → J.WF → J.NamesIn → J.measure ≤ n → SymbDivergesStar E J →
      ∃ Γ ∈ sysListUpto n J, ¬ SEquiv E (csFst Γ) (csSnd Γ)
  | 0, J, hfree, hnr, hwf, hnm, hmes, ⟨J₀, hsteps, hdiv⟩ => by
    rcases hsteps.cases_head with rfl | ⟨J₂, hstep, hrest⟩
    · exact ⟨J.sys, by rw [sysListUpto]; exact List.mem_singleton_self _, hdiv⟩
    · exact absurd (Nat.lt_of_lt_of_le (hstep.measure_lt hnr) hmes) (Nat.not_lt_zero _)
  | n + 1, J, hfree, hnr, hwf, hnm, hmes, ⟨J₀, hsteps, hdiv⟩ => by
    rcases hsteps.cases_head with rfl | ⟨J₂, hstep, hrest⟩
    · exact ⟨J.sys, by rw [sysListUpto]; exact List.mem_cons_self .., hdiv⟩
    · obtain ⟨J', hmem, hcong⟩ := exists_mem_succs hwf hnm hstep
      have hstep' : SymbTransition J J' := mem_succs_transition hmem
      have hdiv' : SymbDivergesStar E J' :=
        (symbDivergesStar_congNam hfree hcong).mpr ⟨J₀, hrest, hdiv⟩
      have hle : J'.measure ≤ n :=
        Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (hstep'.measure_lt hnr) hmes)
      obtain ⟨Γ, hΓmem, hΓ⟩ := exists_mem_sysListUpto hfree (hstep'.noRepl hnr) (hstep'.wf hwf)
        (hstep'.namesIn hnm) hle hdiv'
      refine ⟨Γ, ?_, hΓ⟩
      rw [sysListUpto]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨J', hmem, hΓmem⟩)

/-- **Deciding divergence comes down to finitely many S-equivalence problems.** This is the sentence
§3.5.1 draws from `lem:renom_sem_symb` and König's lemma: for a finite, well-formed configuration
whose names are recorded, `sysListUpto J.measure J` is a finite list of constraint systems, and `J`
reaches a divergent configuration exactly when one of them has non-S-equivalent projections. With
`th:cc_sem_symb` (`symbDivergesStar_iff_divergesStar`) this decides the diff-equivalence of the
configuration the run starts from, given an oracle for S-equivalence. -/
theorem symbDivergesStar_iff_exists_mem_sysList (hfree : FreeNames E) {J : SymbConfig S α Bool}
    (hnr : J.config.NoRepl) (hwf : J.WF) (hnm : J.NamesIn) :
    SymbDivergesStar E J ↔ ∃ Γ ∈ sysListUpto J.measure J, ¬ SEquiv E (csFst Γ) (csSnd Γ) := by
  refine ⟨exists_mem_sysListUpto hfree hnr hwf hnm le_rfl, ?_⟩
  rintro ⟨Γ, hmem, hΓ⟩
  obtain ⟨J', hsteps, rfl⟩ := exists_transitions_of_mem_sysListUpto hmem
  exact ⟨J', hsteps, hΓ⟩

/-- **The thesis' sentence, end to end.** Whether a finite bi-configuration diverges under some
public context — the diff-equivalence of §3.1.4 — is decided by the finitely many S-equivalence
problems that `sysListUpto` collects from `𝒥(𝒦)`. The left-hand side is `th:cc_sem_symb`'s, the
passage to the symbolic semantics; the right-hand side is a finite list. -/
theorem divergesStar_iff_exists_mem_sysList [Nonempty S.Srt] (hinf : FreeConstsInfinite E)
    (hfree : FreeNames E)
    {K : PreConfig S α Bool} (hsimple : K.SimpleNames) (hcl : K.AllClosed) (hnm : K.AllNamesIn)
    (hnr : K.NoRepl) :
    (∃ L : PreConfig S α Unit, L.Public ∧ (L.map fun _ : Bool => ()).AllClosed ∧
        DivergesStar E ((L.map fun _ : Bool => ()).comp K))
      ↔ ∃ Γ ∈ sysListUpto (SymbConfig.of K).measure (SymbConfig.of K),
          ¬ SEquiv E (csFst Γ) (csSnd Γ) := by
  have hwf : (SymbConfig.of K).WF :=
    ⟨.nil, fun P hP => by simpa [csDed] using (Proc.closedIn_iff P ∅).mp (hcl.1 P hP),
      fun P hP => by simpa [csDed] using (Proc.closedIn_iff P ∅).mp (hcl.2 P hP),
      fun p _ => by simp [csBound]⟩
  have hnmJ : (SymbConfig.of K).NamesIn := ⟨hnm, fun it hit => by simp at hit⟩
  rw [divergesStar_iff_symbDivergesStar hinf hfree hsimple hcl hnm]
  exact symbDivergesStar_iff_exists_mem_sysList hfree hnr hwf hnmJ

end Search

end Specification
