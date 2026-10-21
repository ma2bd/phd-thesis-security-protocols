import Specification.Processes

/-!
# Configurations and the small-step semantics (§3.1.2 and §3.1.4)

`tab:sem` and `tab:ex_session` of the thesis are *one* relation here: `Transition` is stated for
`ι`-indexed values, so `ι = Unit` is `tab:sem` and `ι = Bool` `tab:ex_session`. The rules (comm),
(test-1) and (test-2) use `Val.Eqv` and `Val.Neqv`, which are `=_E` and `≠_E` when there is one
component and the double `=_E` and `≠_E` of §3.1.4 when there are two. The conservativity of the
extension (§3.1.4: a single configuration steps in `tab:ex_session` exactly as in `tab:sem`) is
`Transition.map` below, applied to the two projections.

`tab:ex_primitives1` becomes `Diverges`. Divergence needs two components that disagree, so it is
impossible as soon as `ι` is a subsingleton (`not_diverges`): the single semantics of `tab:sem`
never diverges, as the thesis notes.

**Names.** A double configuration of §3.1.4 restricts a finite set of *double* names, which
the thesis requires to be a partial injection so that `fst` and `snd` of that set make sense. Here
each component carries its own finite set of names (`names : ι → Finset S.Op`) and a projection just
reads off a component, so the pairing — the only thing the injectivity condition is used for — is
not needed. The rule (new) picks a name fresh for *every* component and adds it to all of them, as
(new) of `tab:ex_session` does.
-/

namespace Specification

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι ι' ι'' : Type}

/-! ## Configurations -/

/-- A pre-configuration `𝒦 = ℰ; 𝒫e; 𝒫a` (`def:config`): the restricted names, the processes
currently running, and the processes waiting for the next phase. -/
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

/-- Reindexing along a map of a subsingleton index type changes nothing. -/
@[simp] theorem map_subsingleton [Subsingleton ι] (f : ι → ι) (K : PreConfig S α ι) :
    K.map f = K := by
  rw [show f = id from funext fun i => Subsingleton.elim _ _, map_id]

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

/-- A *configuration* (`def:config`): the processes are closed and their names are among the
restricted ones. -/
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

/-! ## The empty configuration -/

section DecidableOp

variable [DecidableEq S.Op]

/-- The empty configuration: the neutral element of composition. -/
abbrev emptyConfig (S : Signature) (α : S.Srt → Type) (ι : Type) : PreConfig S α ι :=
  ⟨fun _ => ∅, 0, 0⟩

@[simp] theorem emptyConfig_comp (K : PreConfig S α ι) : (emptyConfig S α ι).comp K = K := by
  cases K
  simp [PreConfig.comp]

end DecidableOp

/-- Moving a process past two others in a multiset. -/
theorem cons_swap₂ (B A₁ A₂ : Proc S α ι) (cs : Multiset (Proc S α ι)) :
    B ::ₘ A₁ ::ₘ A₂ ::ₘ cs = A₁ ::ₘ A₂ ::ₘ B ::ₘ cs :=
  (Multiset.cons_swap B A₁ _).trans (congrArg (Multiset.cons A₁) (Multiset.cons_swap B A₂ cs))

/-! ## Divergence (`tab:ex_primitives1`) -/

/-- The divergent double configurations of `tab:ex_primitives1`: a communication or a test whose
components disagree on the equality of the two values. With one component this is impossible
(`not_diverges`). -/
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

/-- Divergence needs two components that disagree, so the single semantics of `tab:sem` never
diverges. -/
theorem not_diverges [Subsingleton ι] {E : Rules S α} (K : PreConfig S α ι) :
    ¬ Diverges E K := by
  intro h
  cases h with
  | comm h => exact Val.not_div _ _ h
  | test h => exact Val.not_div _ _ h

/-! ## Transitions (`tab:sem` and `tab:ex_session`) -/

section Transition

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op]

/-- The small-step transition relation of `tab:sem` (`ι = Unit`) and of `tab:ex_session` (`ι =
Bool`). -/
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

/-- **Transitions survive reindexing**, and in particular projection: this is the conservativity of
`tab:ex_session` over `tab:sem` announced in §3.1.4. The rules (comm), (test-1) and (test-2) survive
because `Val.Eqv` and `Val.Neqv` are conditions on *every* component. -/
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

/-- Every transition either creates a name — and then it is the rule (new), with its name fresh
for the restricted ones — or leaves the restricted names alone. -/
theorem Transition.new_or_names_eq {E : Rules S α} {K K' : PreConfig S α ι}
    (h : Transition E K K') :
    (∃ n : S.Op, Kinds.Nm n ∧ (∀ i, n ∉ K.names i) ∧ ∀ i, K'.names i = insert n (K.names i))
      ∨ ∀ i, K'.names i = K.names i := by
  induction h with
  | @new N Pe Pa τ x P n hn hτ hfresh => exact Or.inl ⟨n, hn, hfresh, fun _ => rfl⟩
  | _ => exact Or.inr fun _ => rfl

/-- Hence `ℰ ⊆ ℰ'` along any derivation. -/
theorem Transitions.names_subset {E : Rules S α} {K K' : PreConfig S α ι}
    (h : Transitions E K K') (i : ι) : K.names i ⊆ K'.names i := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | tail _ hstep ih => exact ih.trans (hstep.names_subset i)

/-! ## Transitions and composition -/

/-- A transition survives composition with a configuration that restricts no name —
*except* for the rule (next), which also drops the running processes of that other
configuration. -/
theorem Transition.comp_left_or_next {E : Rules S α} {K K' : PreConfig S α ι}
    (h : Transition E K K') (L : PreConfig S α ι) (hL : ∀ i, L.names i = ∅) :
    Transition E (L.comp K) (L.comp K') ∨
      (K' = ⟨K.names, K.waiting, 0⟩ ∧ K.waiting ≠ 0) := by
  induction h with
  | @nil N Pe Pa =>
    refine Or.inl ?_
    rw [show L.comp ⟨N, Proc.nil ::ₘ Pe, Pa⟩ =
      ⟨fun i => L.names i ∪ N i, Proc.nil ::ₘ (L.running + Pe), L.waiting + Pa⟩ from by
        simp [PreConfig.comp, Multiset.add_cons]]
    exact .nil
  | @par N Pe Pa P Q =>
    refine Or.inl ?_
    rw [show L.comp ⟨N, Proc.par P Q ::ₘ Pe, Pa⟩ =
      ⟨fun i => L.names i ∪ N i, Proc.par P Q ::ₘ (L.running + Pe), L.waiting + Pa⟩ from by
        simp [PreConfig.comp, Multiset.add_cons]]
    rw [show L.comp ⟨N, P ::ₘ Q ::ₘ Pe, Pa⟩ =
      ⟨fun i => L.names i ∪ N i, P ::ₘ Q ::ₘ (L.running + Pe), L.waiting + Pa⟩ from by
        simp [PreConfig.comp, Multiset.add_cons]]
    exact .par
  | @repl N Pe Pa P =>
    refine Or.inl ?_
    rw [show L.comp ⟨N, Proc.repl P ::ₘ Pe, Pa⟩ =
      ⟨fun i => L.names i ∪ N i, Proc.repl P ::ₘ (L.running + Pe), L.waiting + Pa⟩ from by
        simp [PreConfig.comp, Multiset.add_cons]]
    rw [show L.comp ⟨N, P ::ₘ Proc.repl P ::ₘ Pe, Pa⟩ =
      ⟨fun i => L.names i ∪ N i, P ::ₘ Proc.repl P ::ₘ (L.running + Pe), L.waiting + Pa⟩ from by
        simp [PreConfig.comp, Multiset.add_cons]]
    exact .repl
  | @comm N Pe Pa τ υ u v x t P Q hconv =>
    refine Or.inl ?_
    rw [show L.comp ⟨N, Proc.input u x P ::ₘ Proc.output v t Q ::ₘ Pe, Pa⟩ =
      ⟨fun i => L.names i ∪ N i,
        Proc.input u x P ::ₘ Proc.output v t Q ::ₘ (L.running + Pe), L.waiting + Pa⟩ from by
        simp [PreConfig.comp, Multiset.add_cons]]
    rw [show L.comp ⟨N, P.substVar x t ::ₘ Q ::ₘ Pe, Pa⟩ =
      ⟨fun i => L.names i ∪ N i, P.substVar x t ::ₘ Q ::ₘ (L.running + Pe),
        L.waiting + Pa⟩ from by simp [PreConfig.comp, Multiset.add_cons]]
    exact .comm hconv
  | @test_true N Pe Pa τ u v P Q hconv =>
    refine Or.inl ?_
    rw [show L.comp ⟨N, Proc.ite u v P Q ::ₘ Pe, Pa⟩ =
      ⟨fun i => L.names i ∪ N i, Proc.ite u v P Q ::ₘ (L.running + Pe), L.waiting + Pa⟩ from by
        simp [PreConfig.comp, Multiset.add_cons]]
    rw [show L.comp ⟨N, P ::ₘ Pe, Pa⟩ =
      ⟨fun i => L.names i ∪ N i, P ::ₘ (L.running + Pe), L.waiting + Pa⟩ from by
        simp [PreConfig.comp, Multiset.add_cons]]
    exact .test_true hconv
  | @test_false N Pe Pa τ u v P Q hne =>
    refine Or.inl ?_
    rw [show L.comp ⟨N, Proc.ite u v P Q ::ₘ Pe, Pa⟩ =
      ⟨fun i => L.names i ∪ N i, Proc.ite u v P Q ::ₘ (L.running + Pe), L.waiting + Pa⟩ from by
        simp [PreConfig.comp, Multiset.add_cons]]
    rw [show L.comp ⟨N, Q ::ₘ Pe, Pa⟩ =
      ⟨fun i => L.names i ∪ N i, Q ::ₘ (L.running + Pe), L.waiting + Pa⟩ from by
        simp [PreConfig.comp, Multiset.add_cons]]
    exact .test_false hne
  | @new N Pe Pa τ x P n hn hτ hfresh =>
    refine Or.inl ?_
    rw [show L.comp ⟨N, Proc.new x P ::ₘ Pe, Pa⟩ =
      ⟨fun i => L.names i ∪ N i, Proc.new x P ::ₘ (L.running + Pe), L.waiting + Pa⟩ from by
        simp [PreConfig.comp, Multiset.add_cons]]
    rw [show L.comp ⟨fun i => insert n (N i),
        P.substVar x (fun _ => nameTerm hn hτ) ::ₘ Pe, Pa⟩ =
      ⟨fun i => insert n (L.names i ∪ N i),
        P.substVar x (fun _ => nameTerm hn hτ) ::ₘ (L.running + Pe), L.waiting + Pa⟩ from by
        simp [PreConfig.comp, Multiset.add_cons, hL]]
    exact .new hn hτ fun i => by simp [hL i, hfresh i]
  | @wait N Pe Pa P =>
    refine Or.inl ?_
    rw [show L.comp ⟨N, Proc.wait P ::ₘ Pe, Pa⟩ =
      ⟨fun i => L.names i ∪ N i, Proc.wait P ::ₘ (L.running + Pe), L.waiting + Pa⟩ from by
        simp [PreConfig.comp, Multiset.add_cons]]
    rw [show L.comp ⟨N, Pe, P ::ₘ Pa⟩ =
      ⟨fun i => L.names i ∪ N i, L.running + Pe, P ::ₘ (L.waiting + Pa)⟩ from by
        simp [PreConfig.comp, Multiset.add_cons]]
    exact .wait
  | @next N Pe Pa hPa => exact Or.inr ⟨rfl, hPa⟩

/-- A process that is neither a prefix nor a test: only the rules (nil), (par) and (repl)
can reduce such a process, and none of them involves any other process. -/
inductive Proc.Structural : Proc S α ι → Prop
  | /-- The empty process. -/
    nil : Proc.Structural .nil
  | /-- A parallel composition. -/
    par (P Q : Proc S α ι) : Proc.Structural (.par P Q)
  | /-- A replication. -/
    repl (P : Proc S α ι) : Proc.Structural (.repl P)

/-- **Inverting a transition at a distinguished running process**, when that process is
structural. Either the transition leaves it alone — and then any other process in its place
admits the same transition — or (next) drops it, or the transition is the rule that reduces
it. -/
theorem Transition.cons_inv {E : Rules S α} {K₀ M : PreConfig S α ι} (h : Transition E K₀ M)
    {N : ι → Finset S.Op} {A : Proc S α ι} {Pe Pa : Multiset (Proc S α ι)}
    (hK₀ : K₀ = ⟨N, A ::ₘ Pe, Pa⟩) (hA : A.Structural) :
    (∃ (N' : ι → Finset S.Op) (Pe' Pa' : Multiset (Proc S α ι)),
        M = ⟨N', A ::ₘ Pe', Pa'⟩ ∧
        ∀ B : Proc S α ι, Transition E ⟨N, B ::ₘ Pe, Pa⟩ ⟨N', B ::ₘ Pe', Pa'⟩) ∨
      (M = ⟨N, Pa, 0⟩ ∧ Pa ≠ 0) ∨
      (A = .nil ∧ M = ⟨N, Pe, Pa⟩) ∨
      (∃ P Q, A = .par P Q ∧ M = ⟨N, P ::ₘ Q ::ₘ Pe, Pa⟩) ∨
      (∃ P, A = .repl P ∧ M = ⟨N, P ::ₘ .repl P ::ₘ Pe, Pa⟩) := by
  induction h with
  | @nil N' Pe' Pa' =>
    simp only [PreConfig.mk.injEq] at hK₀
    obtain ⟨rfl, hPe, rfl⟩ := hK₀
    rcases Multiset.cons_eq_cons.mp hPe with ⟨rfl, rfl⟩ | ⟨-, cs, rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · refine Or.inl ⟨N', cs, Pa', rfl, fun B => ?_⟩
      rw [Multiset.cons_swap B Proc.nil cs]
      exact .nil
  | @par N' Pe' Pa' P Q =>
    simp only [PreConfig.mk.injEq] at hK₀
    obtain ⟨rfl, hPe, rfl⟩ := hK₀
    rcases Multiset.cons_eq_cons.mp hPe with ⟨rfl, rfl⟩ | ⟨-, cs, rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨P, Q, rfl, rfl⟩)))
    · refine Or.inl ⟨N', P ::ₘ Q ::ₘ cs, Pa', ?_, fun B => ?_⟩
      · rw [(cons_swap₂ A P Q cs).symm]
      · rw [Multiset.cons_swap B (Proc.par P Q) cs, cons_swap₂ B P Q cs]
        exact .par
  | @repl N' Pe' Pa' P =>
    simp only [PreConfig.mk.injEq] at hK₀
    obtain ⟨rfl, hPe, rfl⟩ := hK₀
    rcases Multiset.cons_eq_cons.mp hPe with ⟨rfl, rfl⟩ | ⟨-, cs, rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨P, rfl, rfl⟩)))
    · refine Or.inl ⟨N', P ::ₘ .repl P ::ₘ cs, Pa', ?_, fun B => ?_⟩
      · rw [(cons_swap₂ A P (.repl P) cs).symm]
      · rw [Multiset.cons_swap B (Proc.repl P) cs, cons_swap₂ B P (.repl P) cs]
        exact .repl
  | @comm N' Pe' Pa' τ υ u v x t P Q hconv =>
    simp only [PreConfig.mk.injEq] at hK₀
    obtain ⟨rfl, hPe, rfl⟩ := hK₀
    rcases Multiset.cons_eq_cons.mp hPe with ⟨rfl, -⟩ | ⟨-, cs, hPe', rfl⟩
    · cases hA
    · rcases Multiset.cons_eq_cons.mp hPe' with ⟨rfl, -⟩ | ⟨-, ds, rfl, rfl⟩
      · cases hA
      · refine Or.inl ⟨N', P.substVar x t ::ₘ Q ::ₘ ds, Pa', ?_, fun B => ?_⟩
        · rw [(cons_swap₂ A (P.substVar x t) Q ds).symm]
        · rw [cons_swap₂ B (Proc.input u x P) (Proc.output v t Q) ds,
            cons_swap₂ B (P.substVar x t) Q ds]
          exact .comm hconv
  | @test_true N' Pe' Pa' τ u v P Q hconv =>
    simp only [PreConfig.mk.injEq] at hK₀
    obtain ⟨rfl, hPe, rfl⟩ := hK₀
    rcases Multiset.cons_eq_cons.mp hPe with ⟨rfl, -⟩ | ⟨-, cs, rfl, rfl⟩
    · cases hA
    · refine Or.inl ⟨N', P ::ₘ cs, Pa', ?_, fun B => ?_⟩
      · rw [Multiset.cons_swap P A cs]
      · rw [Multiset.cons_swap B (Proc.ite u v P Q) cs, Multiset.cons_swap B P cs]
        exact .test_true hconv
  | @test_false N' Pe' Pa' τ u v P Q hne =>
    simp only [PreConfig.mk.injEq] at hK₀
    obtain ⟨rfl, hPe, rfl⟩ := hK₀
    rcases Multiset.cons_eq_cons.mp hPe with ⟨rfl, -⟩ | ⟨-, cs, rfl, rfl⟩
    · cases hA
    · refine Or.inl ⟨N', Q ::ₘ cs, Pa', ?_, fun B => ?_⟩
      · rw [Multiset.cons_swap Q A cs]
      · rw [Multiset.cons_swap B (Proc.ite u v P Q) cs, Multiset.cons_swap B Q cs]
        exact .test_false hne
  | @new N' Pe' Pa' τ x P n hn hτ hfresh =>
    simp only [PreConfig.mk.injEq] at hK₀
    obtain ⟨rfl, hPe, rfl⟩ := hK₀
    rcases Multiset.cons_eq_cons.mp hPe with ⟨rfl, -⟩ | ⟨-, cs, rfl, rfl⟩
    · cases hA
    · refine Or.inl ⟨fun i => insert n (N' i),
        P.substVar x (fun _ => nameTerm hn hτ) ::ₘ cs, Pa', ?_, fun B => ?_⟩
      · rw [Multiset.cons_swap (P.substVar x (fun _ => nameTerm hn hτ)) A cs]
      · rw [Multiset.cons_swap B (Proc.new x P) cs,
          Multiset.cons_swap B (P.substVar x (fun _ => nameTerm hn hτ)) cs]
        exact .new hn hτ hfresh
  | @wait N' Pe' Pa' P =>
    simp only [PreConfig.mk.injEq] at hK₀
    obtain ⟨rfl, hPe, rfl⟩ := hK₀
    rcases Multiset.cons_eq_cons.mp hPe with ⟨rfl, -⟩ | ⟨-, cs, rfl, rfl⟩
    · cases hA
    · refine Or.inl ⟨N', cs, P ::ₘ Pa', rfl, fun B => ?_⟩
      rw [Multiset.cons_swap B (Proc.wait P) cs]
      exact .wait
  | @next N' Pe' Pa' hPa =>
    simp only [PreConfig.mk.injEq] at hK₀
    obtain ⟨rfl, -, rfl⟩ := hK₀
    exact Or.inr (Or.inl ⟨rfl, hPa⟩)

/-- Processes put behind a `wait` come back to the waiting multiset. -/
theorem transitions_unwrap_wait {E : Rules S α} (N : ι → Finset S.Op)
    (Pe Qs : Multiset (Proc S α ι)) :
    ∀ Pa, Transitions E ⟨N, Pe + Qs.map Proc.wait, Pa⟩ ⟨N, Pe, Qs + Pa⟩ := by
  induction Qs using Multiset.induction_on with
  | empty => intro Pa; simp only [Multiset.map_zero, add_zero, zero_add]; exact .refl
  | cons Q Qs ih =>
    intro Pa
    refine Relation.ReflTransGen.head (b := ⟨N, Pe + Qs.map Proc.wait, Q ::ₘ Pa⟩) ?_ ?_
    · rw [show Pe + (Q ::ₘ Qs).map Proc.wait = Proc.wait Q ::ₘ (Pe + Qs.map Proc.wait) from by
        simp [Multiset.add_cons]]
      exact .wait
    · have := ih (Q ::ₘ Pa)
      rwa [show Qs + (Q ::ₘ Pa) = Q ::ₘ Qs + Pa from by simp [Multiset.add_cons]] at this

/-! ## Closedness is preserved (the first half of `def:config`) -/

/-- Every process of the configuration is closed. -/
def PreConfig.AllClosed (K : PreConfig S α ι) : Prop :=
  (∀ P ∈ K.running, P.Closed) ∧ ∀ P ∈ K.waiting, P.Closed

/-- **The semantics keeps the processes closed.** The rules (comm) and (new) substitute a
*closed* value — a received message, a fresh name — so `Proc.Closed.substVar` applies; every
other rule only takes processes apart. -/
theorem Transition.allClosed {E : Rules S α} {K K' : PreConfig S α ι}
    (h : Transition E K K') (hK : K.AllClosed) : K'.AllClosed := by
  obtain ⟨hrun, hwait⟩ := hK
  induction h with
  | @nil N Pe Pa =>
    exact ⟨fun P hP => hrun P (Multiset.mem_cons_of_mem hP), hwait⟩
  | @par N Pe Pa P Q =>
    refine ⟨fun R hR => ?_, hwait⟩
    have h0 := hrun _ (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact h0.1
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact h0.2
      · exact hrun R (Multiset.mem_cons_of_mem hR)
  | @repl N Pe Pa P =>
    refine ⟨fun R hR => ?_, hwait⟩
    have h0 := hrun _ (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact h0
    · exact hrun R hR
  | @comm N Pe Pa τ υ u v x t P Q hconv =>
    refine ⟨fun R hR => ?_, hwait⟩
    have hin := hrun _ (Multiset.mem_cons_self _ _)
    have hout := hrun _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact Proc.ClosedIn.substVar (Val.closed_of_subset_empty hout.2.1) hin.2
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact hout.2.2
      · exact hrun R (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hR))
  | @test_true N Pe Pa τ u v P Q hconv =>
    refine ⟨fun R hR => ?_, hwait⟩
    have h0 := hrun _ (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact h0.2.2.1
    · exact hrun R (Multiset.mem_cons_of_mem hR)
  | @test_false N Pe Pa τ u v P Q hconv =>
    refine ⟨fun R hR => ?_, hwait⟩
    have h0 := hrun _ (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact h0.2.2.2
    · exact hrun R (Multiset.mem_cons_of_mem hR)
  | @new N Pe Pa τ x P n hn hτ hfresh =>
    refine ⟨fun R hR => ?_, hwait⟩
    have h0 := hrun _ (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact Proc.ClosedIn.substVar (fun _ => by simp [nameTerm]) h0
    · exact hrun R (Multiset.mem_cons_of_mem hR)
  | @wait N Pe Pa P =>
    refine ⟨fun R hR => hrun R (Multiset.mem_cons_of_mem hR), fun R hR => ?_⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact hrun (Proc.wait R) (Multiset.mem_cons_self _ _)
    · exact hwait R hR
  | @next N Pe Pa hPa => exact ⟨hwait, by simp⟩

/-- Every process of the configuration has its names restricted. -/
def PreConfig.AllNamesIn (K : PreConfig S α ι) : Prop :=
  (∀ P ∈ K.running, P.NamesIn K.names) ∧ ∀ P ∈ K.waiting, P.NamesIn K.names

/-- **The semantics keeps the names restricted.** This is the other half of `def:config`: the rule
(comm) substitutes a value whose names are already restricted, and (new) adds its name to the
restricted ones. -/
theorem Transition.allNamesIn {E : Rules S α} {K K' : PreConfig S α ι}
    (h : Transition E K K') (hK : K.AllNamesIn) : K'.AllNamesIn := by
  obtain ⟨hrun, hwait⟩ := hK
  induction h with
  | @nil N Pe Pa => exact ⟨fun P hP => hrun P (Multiset.mem_cons_of_mem hP), hwait⟩
  | @par N Pe Pa P Q =>
    refine ⟨fun R hR => ?_, hwait⟩
    have h0 := hrun _ (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact h0.1
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact h0.2
      · exact hrun R (Multiset.mem_cons_of_mem hR)
  | @repl N Pe Pa P =>
    refine ⟨fun R hR => ?_, hwait⟩
    have h0 := hrun _ (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact h0
    · exact hrun R hR
  | @comm N Pe Pa τ υ u v x t P Q hconv =>
    refine ⟨fun R hR => ?_, hwait⟩
    have hin := hrun _ (Multiset.mem_cons_self _ _)
    have hout := hrun _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact Proc.NamesIn.substVar hout.2.1 hin.2
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact hout.2.2
      · exact hrun R (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hR))
  | @test_true N Pe Pa τ u v P Q hconv =>
    refine ⟨fun R hR => ?_, hwait⟩
    have h0 := hrun _ (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact h0.2.2.1
    · exact hrun R (Multiset.mem_cons_of_mem hR)
  | @test_false N Pe Pa τ u v P Q hconv =>
    refine ⟨fun R hR => ?_, hwait⟩
    have h0 := hrun _ (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact h0.2.2.2
    · exact hrun R (Multiset.mem_cons_of_mem hR)
  | @new N Pe Pa τ x P n hn hτ hfresh =>
    have hmono : ∀ i, N i ⊆ insert n (N i) := fun i => Finset.subset_insert _ _
    have hnm : Val.NamesIn (fun i => insert n (N i))
        (fun _ : ι => nameTerm hn hτ : Val S α ι τ) := fun i m _ hocc => by
      have hmn : m = n := eq_of_occurs_constTerm (Kinds.nm_arity n hn) hτ hocc
      subst hmn
      exact Finset.mem_insert_self _ _
    refine ⟨fun R hR => ?_, fun R hR => (hwait R hR).mono hmono⟩
    have h0 := hrun _ (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact Proc.NamesIn.substVar hnm (h0.mono hmono)
    · exact (hrun R (Multiset.mem_cons_of_mem hR)).mono hmono
  | @wait N Pe Pa P =>
    refine ⟨fun R hR => hrun R (Multiset.mem_cons_of_mem hR), fun R hR => ?_⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact hrun (Proc.wait R) (Multiset.mem_cons_self _ _)
    · exact hwait R hR
  | @next N Pe Pa hPa => exact ⟨hwait, by simp⟩

/-- **`def:config` is preserved by the semantics**, both halves together. -/
theorem Transition.wellFormed {E : Rules S α} {K K' : PreConfig S α ι}
    (h : Transition E K K') (hK : K.WellFormed) : K'.WellFormed := by
  have hcl := h.allClosed ⟨hK.running_closed, hK.waiting_closed⟩
  have hnm := h.allNamesIn ⟨hK.running_names, hK.waiting_names⟩
  exact ⟨hcl.1, hcl.2, hnm.1, hnm.2⟩

/-- Several transitions keep the processes closed. -/
theorem Transitions.allClosed {E : Rules S α} {K K' : PreConfig S α ι}
    (h : Transitions E K K') (hK : K.AllClosed) : K'.AllClosed := by
  induction h with
  | refl => exact hK
  | tail _ hstep ih => exact hstep.allClosed ih

end Transition

/-! ## Two more facts about composition -/

section CompMore

variable [DecidableEq S.Op]

/-- Composition is commutative. -/
theorem PreConfig.comp_comm (K L : PreConfig S α ι) : K.comp L = L.comp K := by
  simp [comp, Finset.union_comm, add_comm]

/-- Divergence survives putting a configuration alongside. -/
theorem Diverges.comp_left {E : Rules S α} {K : PreConfig S α ι} (h : Diverges E K)
    (L : PreConfig S α ι) : Diverges E (L.comp K) := by
  cases h with
  | @comm N Pe Pa τ υ u v x t P Q hdiv =>
    rw [show L.comp ⟨N, Proc.input u x P ::ₘ Proc.output v t Q ::ₘ Pe, Pa⟩ =
      ⟨fun i => L.names i ∪ N i, Proc.input u x P ::ₘ Proc.output v t Q ::ₘ (L.running + Pe),
        L.waiting + Pa⟩ from by simp [PreConfig.comp, Multiset.add_cons]]
    exact .comm hdiv
  | @test N Pe Pa τ u v P Q hdiv =>
    rw [show L.comp ⟨N, Proc.ite u v P Q ::ₘ Pe, Pa⟩ =
      ⟨fun i => L.names i ∪ N i, Proc.ite u v P Q ::ₘ (L.running + Pe), L.waiting + Pa⟩ from by
        simp [PreConfig.comp, Multiset.add_cons]]
    exact .test hdiv

end CompMore

section CompInv

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op]

/-! ## Inverting a transition of a composition -/

/-- The possibilities for a transition of `𝒦₁ | 𝒦₂`: it happens inside one of the two — creating
a name there or not — it is a communication across them (in either direction), or it is the rule
(next), which acts on the configuration as a whole. The two `new` cases are kept apart because
they are the only ones that change the restricted names, and because the name they create is
fresh for *both* parts. -/
inductive CompStep (E : Rules S α) (K₁ K₂ M : PreConfig S α ι) : Prop
  | /-- Inside `𝒦₁`, leaving the names alone. -/
    left (K₁' : PreConfig S α ι) (h : Transition E K₁ K₁')
      (hn : ∀ i, K₁'.names i = K₁.names i) (hM : M = K₁'.comp K₂)
  | /-- Inside `𝒦₂`, leaving the names alone. -/
    right (K₂' : PreConfig S α ι) (h : Transition E K₂ K₂')
      (hn : ∀ i, K₂'.names i = K₂.names i) (hM : M = K₁.comp K₂')
  | /-- A name created inside `𝒦₁`. -/
    newLeft {τ : S.Srt} (x : α τ) (P : Proc S α ι) (Pe₁ : Multiset (Proc S α ι)) (n : S.Op)
      (hnm : Kinds.Nm n) (hτ : S.resSort n = τ)
      (hfresh : ∀ i, n ∉ K₁.names i ∪ K₂.names i) (h₁ : K₁.running = .new x P ::ₘ Pe₁)
      (hM : M = ⟨fun i => insert n (K₁.names i ∪ K₂.names i),
        P.substVar x (fun _ => nameTerm hnm hτ) ::ₘ (Pe₁ + K₂.running),
        K₁.waiting + K₂.waiting⟩)
  | /-- A name created inside `𝒦₂`. -/
    newRight {τ : S.Srt} (x : α τ) (P : Proc S α ι) (Pe₂ : Multiset (Proc S α ι)) (n : S.Op)
      (hnm : Kinds.Nm n) (hτ : S.resSort n = τ)
      (hfresh : ∀ i, n ∉ K₁.names i ∪ K₂.names i) (h₂ : K₂.running = .new x P ::ₘ Pe₂)
      (hM : M = ⟨fun i => insert n (K₁.names i ∪ K₂.names i),
        P.substVar x (fun _ => nameTerm hnm hτ) ::ₘ (K₁.running + Pe₂),
        K₁.waiting + K₂.waiting⟩)
  | /-- A communication, `𝒦₁` receiving. -/
    commLR {τ υ : S.Srt} (u v : Val S α ι τ) (x : α υ) (t : Val S α ι υ) (P Q : Proc S α ι)
      (Pe₁ Pe₂ : Multiset (Proc S α ι)) (heqv : Val.Eqv E u v)
      (h₁ : K₁.running = .input u x P ::ₘ Pe₁) (h₂ : K₂.running = .output v t Q ::ₘ Pe₂)
      (hM : M = ⟨fun i => K₁.names i ∪ K₂.names i, P.substVar x t ::ₘ Q ::ₘ (Pe₁ + Pe₂),
        K₁.waiting + K₂.waiting⟩)
  | /-- A communication, `𝒦₂` receiving. -/
    commRL {τ υ : S.Srt} (u v : Val S α ι τ) (x : α υ) (t : Val S α ι υ) (P Q : Proc S α ι)
      (Pe₁ Pe₂ : Multiset (Proc S α ι)) (heqv : Val.Eqv E u v)
      (h₁ : K₂.running = .input u x P ::ₘ Pe₂) (h₂ : K₁.running = .output v t Q ::ₘ Pe₁)
      (hM : M = ⟨fun i => K₁.names i ∪ K₂.names i, P.substVar x t ::ₘ Q ::ₘ (Pe₁ + Pe₂),
        K₁.waiting + K₂.waiting⟩)
  | /-- The phase change. -/
    next (h : K₁.waiting + K₂.waiting ≠ 0)
      (hM : M = ⟨fun i => K₁.names i ∪ K₂.names i, K₁.waiting + K₂.waiting, 0⟩)

/-- A `cons` on the left of an equality with a sum sits in one of the two summands. -/
theorem cons_eq_add_cases {A : Type} {a : A} {s X Y : Multiset A} (h : a ::ₘ s = X + Y) :
    (∃ X', X = a ::ₘ X' ∧ s = X' + Y) ∨ ∃ Y', Y = a ::ₘ Y' ∧ s = X + Y' := by
  have ha : a ∈ X + Y := by rw [← h]; exact Multiset.mem_cons_self _ _
  rcases Multiset.mem_add.mp ha with ha' | ha'
  · obtain ⟨X', rfl⟩ := Multiset.exists_cons_of_mem ha'
    refine Or.inl ⟨X', rfl, ?_⟩
    rwa [Multiset.cons_add, Multiset.cons_inj_right] at h
  · obtain ⟨Y', rfl⟩ := Multiset.exists_cons_of_mem ha'
    refine Or.inr ⟨Y', rfl, ?_⟩
    rwa [Multiset.add_cons, Multiset.cons_inj_right] at h

/-- **Inverting a transition of a composition.** -/
theorem Transition.comp_inv {E : Rules S α} {K₁ K₂ M M₀ : PreConfig S α ι}
    (h : Transition E M₀ M) (hM₀ : M₀ = K₁.comp K₂) : CompStep E K₁ K₂ M := by
  obtain ⟨N₁, Pe₁, Pa₁⟩ := K₁
  obtain ⟨N₂, Pe₂, Pa₂⟩ := K₂
  induction h with
  | @nil N Pe Pa =>
    simp only [PreConfig.comp, PreConfig.mk.injEq] at hM₀
    obtain ⟨rfl, hrun, rfl⟩ := hM₀
    rcases cons_eq_add_cases hrun with ⟨X, rfl, rfl⟩ | ⟨Y, rfl, rfl⟩
    · exact .left _ .nil (fun _ => rfl) (by simp [PreConfig.comp])
    · exact .right _ .nil (fun _ => rfl) (by simp [PreConfig.comp])
  | @par N Pe Pa P Q =>
    simp only [PreConfig.comp, PreConfig.mk.injEq] at hM₀
    obtain ⟨rfl, hrun, rfl⟩ := hM₀
    rcases cons_eq_add_cases hrun with ⟨X, rfl, rfl⟩ | ⟨Y, rfl, rfl⟩
    · exact .left _ .par (fun _ => rfl) (by simp [PreConfig.comp, Multiset.cons_add])
    · exact .right _ .par (fun _ => rfl) (by simp [PreConfig.comp, Multiset.add_cons])
  | @repl N Pe Pa P =>
    simp only [PreConfig.comp, PreConfig.mk.injEq] at hM₀
    obtain ⟨rfl, hrun, rfl⟩ := hM₀
    rcases cons_eq_add_cases hrun with ⟨X, rfl, rfl⟩ | ⟨Y, rfl, rfl⟩
    · exact .left _ .repl (fun _ => rfl) (by simp [PreConfig.comp, Multiset.cons_add])
    · exact .right _ .repl (fun _ => rfl) (by simp [PreConfig.comp, Multiset.add_cons])
  | @comm N Pe Pa τ υ u v x t P Q hconv =>
    simp only [PreConfig.comp, PreConfig.mk.injEq] at hM₀
    obtain ⟨rfl, hrun, rfl⟩ := hM₀
    rcases cons_eq_add_cases hrun with ⟨X, rfl, hrest⟩ | ⟨Y, rfl, hrest⟩
    · rcases cons_eq_add_cases hrest with ⟨X', rfl, rfl⟩ | ⟨Y', rfl, rfl⟩
      · exact .left _ (.comm hconv) (fun _ => rfl)
          (by simp [PreConfig.comp, Multiset.cons_add])
      · exact .commLR u v x t P Q X Y' hconv rfl rfl (by simp)
    · rcases cons_eq_add_cases hrest with ⟨X', rfl, rfl⟩ | ⟨Y', rfl, rfl⟩
      · exact .commRL u v x t P Q X' Y hconv rfl rfl (by simp)
      · exact .right _ (.comm hconv) (fun _ => rfl)
          (by simp [PreConfig.comp, Multiset.add_cons])
  | @test_true N Pe Pa τ u v P Q hconv =>
    simp only [PreConfig.comp, PreConfig.mk.injEq] at hM₀
    obtain ⟨rfl, hrun, rfl⟩ := hM₀
    rcases cons_eq_add_cases hrun with ⟨X, rfl, rfl⟩ | ⟨Y, rfl, rfl⟩
    · exact .left _ (.test_true hconv) (fun _ => rfl)
        (by simp [PreConfig.comp, Multiset.cons_add])
    · exact .right _ (.test_true hconv) (fun _ => rfl)
        (by simp [PreConfig.comp, Multiset.add_cons])
  | @test_false N Pe Pa τ u v P Q hconv =>
    simp only [PreConfig.comp, PreConfig.mk.injEq] at hM₀
    obtain ⟨rfl, hrun, rfl⟩ := hM₀
    rcases cons_eq_add_cases hrun with ⟨X, rfl, rfl⟩ | ⟨Y, rfl, rfl⟩
    · exact .left _ (.test_false hconv) (fun _ => rfl)
        (by simp [PreConfig.comp, Multiset.cons_add])
    · exact .right _ (.test_false hconv) (fun _ => rfl)
        (by simp [PreConfig.comp, Multiset.add_cons])
  | @new N Pe Pa τ x P n hn hτ hfresh =>
    simp only [PreConfig.comp, PreConfig.mk.injEq] at hM₀
    obtain ⟨rfl, hrun, rfl⟩ := hM₀
    rcases cons_eq_add_cases hrun with ⟨X, rfl, rfl⟩ | ⟨Y, rfl, rfl⟩
    · exact .newLeft x P X n hn hτ hfresh rfl (by simp)
    · exact .newRight x P Y n hn hτ hfresh rfl (by simp)
  | @wait N Pe Pa P =>
    simp only [PreConfig.comp, PreConfig.mk.injEq] at hM₀
    obtain ⟨rfl, hrun, rfl⟩ := hM₀
    rcases cons_eq_add_cases hrun with ⟨X, rfl, rfl⟩ | ⟨Y, rfl, rfl⟩
    · exact .left _ .wait (fun _ => rfl) (by simp [PreConfig.comp, Multiset.cons_add])
    · exact .right _ .wait (fun _ => rfl) (by simp [PreConfig.comp, Multiset.add_cons])
  | @next N Pe Pa hPa =>
    simp only [PreConfig.comp, PreConfig.mk.injEq] at hM₀
    obtain ⟨rfl, rfl, rfl⟩ := hM₀
    exact .next hPa rfl

end CompInv

end Specification
