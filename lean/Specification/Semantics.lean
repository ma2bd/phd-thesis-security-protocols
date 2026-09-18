import Specification.Processes

/-!
# Configurations and the small-step semantics (§3.1.2 and §3.1.4)

Tables 3.1 and 3.2 of the thesis are *one* relation here: `Transition` is stated for
`ι`-indexed values, so `ι = Unit` is Table 3.1 and `ι = Bool` Table 3.2. The rules (comm),
(test-1) and (test-2) use `Val.Eqv` and `Val.Neqv`, which are `=_E` and `≠_E` when there is
one component and the double `=_E` and `≠_E` of §3.1.4 when there are two. The conservativity
of the extension (§3.1.4: a single configuration steps in Table 3.2 exactly as in Table 3.1)
is `Transition.map` below, applied to the two projections.

Table 3.3 becomes `Diverges`. Divergence needs two components that disagree, so it is
impossible as soon as `ι` is a subsingleton (`not_diverges`): the single semantics of
Table 3.1 never diverges, as the thesis notes.

**Names.** A double configuration of §3.1.4 restricts a finite set of *double* names, which
the thesis requires to be a partial injection so that `fst` and `snd` of that set make sense.
Here each component carries its own finite set of names (`names : ι → Finset S.Op`) and a
projection just reads off a component, so the pairing — the only thing the injectivity
condition is used for — is not needed. The rule (new) picks a name fresh for *every*
component and adds it to all of them, as (new) of Table 3.2 does.
-/

namespace Specification

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι ι' ι'' : Type}

/-! ## Configurations -/

/-- A pre-configuration `𝒦 = ℰ; 𝒫e; 𝒫a` (Definition 3.1): the restricted names, the
processes currently running, and the processes waiting for the next phase. -/
structure PreConfig (S : Signature) (α : S.Srt → Type) (ι : Type) where
  /-- The restricted names `ℰ`, one finite set per component. -/
  names : ι → Finset S.Op
  /-- The running processes `𝒫e`. -/
  running : Multiset (Proc S α ι)
  /-- The waiting processes `𝒫a`. -/
  waiting : Multiset (Proc S α ι)

namespace PreConfig

/-- Reindexing a pre-configuration, component by component. -/
def map (f : ι' → ι) (K : PreConfig S α ι) : PreConfig S α ι' where
  names := K.names ∘ f
  running := K.running.map (Proc.map f)
  waiting := K.waiting.map (Proc.map f)

@[simp] theorem map_names (f : ι' → ι) (K : PreConfig S α ι) :
    (K.map f).names = K.names ∘ f := rfl

@[simp] theorem map_running (f : ι' → ι) (K : PreConfig S α ι) :
    (K.map f).running = K.running.map (Proc.map f) := rfl

@[simp] theorem map_waiting (f : ι' → ι) (K : PreConfig S α ι) :
    (K.map f).waiting = K.waiting.map (Proc.map f) := rfl

@[simp] theorem map_id (K : PreConfig S α ι) : K.map id = K := by
  cases K; simp [map, Multiset.map_id']

@[simp] theorem map_map (f : ι' → ι) (g : ι'' → ι') (K : PreConfig S α ι) :
    (K.map f).map g = K.map (f ∘ g) := by
  cases K
  simp [map, Multiset.map_map, Function.comp_def]

/-- `fst(𝒦)`: the first projection of a double configuration (§3.1.4). -/
abbrev fst (K : PreConfig S α Bool) : PreConfig S α Unit := K.map fun _ => true

/-- `snd(𝒦)`: the second projection of a double configuration (§3.1.4). -/
abbrev snd (K : PreConfig S α Bool) : PreConfig S α Unit := K.map fun _ => false

section DecidableOp

variable [DecidableEq S.Op]

/-- The composition `𝒦 | 𝒦'` of §3.1.2. The thesis asks the two sets of names to be
disjoint; nothing below needs that hypothesis, and the compositions the equivalences of
§3.1.3 use are with *public* configurations, whose name sets are empty anyway. -/
def comp (K L : PreConfig S α ι) : PreConfig S α ι where
  names := fun i => K.names i ∪ L.names i
  running := K.running + L.running
  waiting := K.waiting + L.waiting

@[simp] theorem comp_names (K L : PreConfig S α ι) (i : ι) :
    (K.comp L).names i = K.names i ∪ L.names i := rfl

@[simp] theorem comp_running (K L : PreConfig S α ι) :
    (K.comp L).running = K.running + L.running := rfl

@[simp] theorem comp_waiting (K L : PreConfig S α ι) :
    (K.comp L).waiting = K.waiting + L.waiting := rfl

theorem comp_assoc (K L M : PreConfig S α ι) : (K.comp L).comp M = K.comp (L.comp M) := by
  simp [comp, Finset.union_assoc, add_assoc]

/-- Composition commutes with reindexing. -/
@[simp] theorem comp_map (K L : PreConfig S α ι) (f : ι' → ι) :
    (K.comp L).map f = (K.map f).comp (L.map f) := by
  simp [comp, map, Function.comp_def]

end DecidableOp

section Kinds

variable [Kinds S]

/-- A public configuration: the attacker's. Every term occurring in it is public (§3.1.3),
and it restricts no name — a public term contains none, so restricted names could only be
unused ones. -/
structure Public (K : PreConfig S α ι) : Prop where
  /-- No restricted names. -/
  names : ∀ i, K.names i = ∅
  /-- Every running process is public. -/
  running : ∀ P ∈ K.running, P.Public
  /-- Every waiting process is public. -/
  waiting : ∀ P ∈ K.waiting, P.Public

/-- Reindexing preserves publicness. -/
theorem Public.map {K : PreConfig S α ι} (hK : K.Public) (f : ι' → ι) : (K.map f).Public where
  names i := hK.names (f i)
  running P hP := by
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hP
    exact (hK.running Q hQ).map f
  waiting P hP := by
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hP
    exact (hK.waiting Q hQ).map f

section DecidableOp

variable [DecidableEq S.Op]

/-- A composition of public configurations is public. -/
theorem Public.comp {K L : PreConfig S α ι} (hK : K.Public) (hL : L.Public) :
    (K.comp L).Public where
  names i := by simp [hK.names i, hL.names i]
  running P hP := by
    rcases Multiset.mem_add.mp hP with h | h
    · exact hK.running P h
    · exact hL.running P h
  waiting P hP := by
    rcases Multiset.mem_add.mp hP with h | h
    · exact hK.waiting P h
    · exact hL.waiting P h

end DecidableOp

section Closed

variable [DecidableEq (Sigma α)]

/-- A *configuration* (Definition 3.1): the processes are closed and their names are among
the restricted ones. -/
structure WellFormed (K : PreConfig S α ι) : Prop where
  /-- The running processes are closed. -/
  running_closed : ∀ P ∈ K.running, P.Closed
  /-- The waiting processes are closed. -/
  waiting_closed : ∀ P ∈ K.waiting, P.Closed
  /-- The names of the running processes are restricted. -/
  running_names : ∀ P ∈ K.running, P.NamesIn K.names
  /-- The names of the waiting processes are restricted. -/
  waiting_names : ∀ P ∈ K.waiting, P.NamesIn K.names

end Closed

end Kinds

end PreConfig

/-! ## Divergence (Table 3.3) -/

/-- The divergent double configurations of Table 3.3: a communication or a test whose
components disagree on the equality of the two values. With one component this is
impossible (`not_diverges`). -/
inductive Diverges (E : Rules S α) : PreConfig S α ι → Prop
  | /-- (div-comm): the channels of a possible communication disagree. -/
    comm {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {τ υ : S.Srt}
      {u v : Val S α ι τ} {x : α υ} {t : Val S α ι υ} {P Q : Proc S α ι}
      (h : Val.Div E u v) :
      Diverges E ⟨N, .input u x P ::ₘ .output v t Q ::ₘ Pe, Pa⟩
  | /-- (div-test): the two sides of a test disagree. -/
    test {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {τ : S.Srt}
      {u v : Val S α ι τ} {P Q : Proc S α ι} (h : Val.Div E u v) :
      Diverges E ⟨N, .ite u v P Q ::ₘ Pe, Pa⟩

/-- Divergence needs two components that disagree, so the single semantics of Table 3.1
never diverges. -/
theorem not_diverges [Subsingleton ι] {E : Rules S α} (K : PreConfig S α ι) :
    ¬ Diverges E K := by
  intro h
  cases h with
  | comm h => exact Val.not_div _ _ h
  | test h => exact Val.not_div _ _ h

/-! ## Transitions (Tables 3.1 and 3.2) -/

section Transition

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op]

/-- The small-step transition relation of Table 3.1 (`ι = Unit`) and of Table 3.2
(`ι = Bool`). -/
inductive Transition (E : Rules S α) : PreConfig S α ι → PreConfig S α ι → Prop
  | /-- (nil): a process terminates. -/
    nil {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} :
      Transition E ⟨N, .nil ::ₘ Pe, Pa⟩ ⟨N, Pe, Pa⟩
  | /-- (par): parallel composition. -/
    par {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {P Q : Proc S α ι} :
      Transition E ⟨N, .par P Q ::ₘ Pe, Pa⟩ ⟨N, P ::ₘ Q ::ₘ Pe, Pa⟩
  | /-- (repl): replication. -/
    repl {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {P : Proc S α ι} :
      Transition E ⟨N, .repl P ::ₘ Pe, Pa⟩ ⟨N, P ::ₘ .repl P ::ₘ Pe, Pa⟩
  | /-- (comm): communication of `t` on a channel `u =ᴱ v`. The sorts agree by typing. -/
    comm {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {τ υ : S.Srt}
      {u v : Val S α ι τ} {x : α υ} {t : Val S α ι υ} {P Q : Proc S α ι}
      (h : Val.Eqv E u v) :
      Transition E ⟨N, .input u x P ::ₘ .output v t Q ::ₘ Pe, Pa⟩
        ⟨N, P.substVar x t ::ₘ Q ::ₘ Pe, Pa⟩
  | /-- (test-1): a successful test. -/
    test_true {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {τ : S.Srt}
      {u v : Val S α ι τ} {P Q : Proc S α ι} (h : Val.Eqv E u v) :
      Transition E ⟨N, .ite u v P Q ::ₘ Pe, Pa⟩ ⟨N, P ::ₘ Pe, Pa⟩
  | /-- (test-2): a failed test. -/
    test_false {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {τ : S.Srt}
      {u v : Val S α ι τ} {P Q : Proc S α ι} (h : Val.Neqv E u v) :
      Transition E ⟨N, .ite u v P Q ::ₘ Pe, Pa⟩ ⟨N, Q ::ₘ Pe, Pa⟩
  | /-- (new): creation of a name fresh for every component. -/
    new {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {τ : S.Srt} {x : α τ}
      {P : Proc S α ι} {n : S.Op} (hn : Kinds.Nm n) (hτ : S.resSort n = τ)
      (hfresh : ∀ i, n ∉ N i) :
      Transition E ⟨N, .new x P ::ₘ Pe, Pa⟩
        ⟨fun i => insert n (N i), P.substVar x (fun _ => nameTerm hn hτ) ::ₘ Pe, Pa⟩
  | /-- (wait): the process waits for the next phase. -/
    wait {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {P : Proc S α ι} :
      Transition E ⟨N, .wait P ::ₘ Pe, Pa⟩ ⟨N, Pe, P ::ₘ Pa⟩
  | /-- (next): the running processes are dropped and the waiting ones start. -/
    next {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} (h : Pa ≠ 0) :
      Transition E ⟨N, Pe, Pa⟩ ⟨N, Pa, 0⟩

/-- `→*`: several transitions. -/
abbrev Transitions (E : Rules S α) : PreConfig S α ι → PreConfig S α ι → Prop :=
  Relation.ReflTransGen (Transition E)

/-- `⇑`: a configuration that reaches a divergent one (§3.1.4). -/
def DivergesStar (E : Rules S α) (K : PreConfig S α ι) : Prop :=
  ∃ K', Transitions E K K' ∧ Diverges E K'

/-- **Transitions survive reindexing**, and in particular projection: this is the
conservativity of Table 3.2 over Table 3.1 announced in §3.1.4. The rules (comm), (test-1)
and (test-2) survive because `Val.Eqv` and `Val.Neqv` are conditions on *every* component. -/
theorem Transition.map {E : Rules S α} {K K' : PreConfig S α ι} (h : Transition E K K')
    (f : ι' → ι) : Transition E (K.map f) (K'.map f) := by
  induction h with
  | nil => simpa [PreConfig.map, Proc.map] using Transition.nil
  | par => simpa [PreConfig.map, Proc.map] using Transition.par
  | repl => simpa [PreConfig.map, Proc.map] using Transition.repl
  | comm h =>
    simpa [PreConfig.map, Proc.map, Proc.substVar_map] using Transition.comm (h.map f)
  | test_true h => simpa [PreConfig.map, Proc.map] using Transition.test_true (h.map f)
  | test_false h => simpa [PreConfig.map, Proc.map] using Transition.test_false (h.map f)
  | new hn hτ hfresh =>
    simpa [PreConfig.map, Proc.map, Proc.substVar_map, Function.comp_def] using
      Transition.new (E := E) hn hτ (fun i => hfresh (f i))
  | wait => simpa [PreConfig.map, Proc.map] using Transition.wait
  | next h =>
    exact Transition.next (by simpa [PreConfig.map] using fun hc => h (by simpa using hc))

/-- Several transitions survive reindexing. -/
theorem Transitions.map {E : Rules S α} {K K' : PreConfig S α ι} (h : Transitions E K K')
    (f : ι' → ι) : Transitions E (K.map f) (K'.map f) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hstep.map f)

/-- A transition only adds names: this is the thesis' remark that `ℰ ⊆ ℰ'`. -/
theorem Transition.names_subset {E : Rules S α} {K K' : PreConfig S α ι}
    (h : Transition E K K') (i : ι) : K.names i ⊆ K'.names i := by
  induction h with
  | new hn hτ hfresh => exact Finset.subset_insert _ _
  | _ => exact Finset.Subset.refl _

/-- Hence `ℰ ⊆ ℰ'` along any derivation. -/
theorem Transitions.names_subset {E : Rules S α} {K K' : PreConfig S α ι}
    (h : Transitions E K K') (i : ι) : K.names i ⊆ K'.names i := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | tail _ hstep ih => exact ih.trans (hstep.names_subset i)

end Transition

end Specification
