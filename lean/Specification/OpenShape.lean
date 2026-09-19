import Specification.OpenComplete
import Specification.SecurityProperties

/-!
# The shape of the attacker (Lemma 3.11)

Lemma 3.11 refines Theorem 3.10: the attacker it produces is not just *some* simple public
closed configuration, but a single sequential process
`C_L[\pwait. c(x₁) … c(xₙ). if u = v then 0 else 0]` whose context `C_L` is built from the
instructions `u(x)` and `ū⟨v⟩` alone. The thesis proves it in one sentence — *"étant donné la
forme de `P` et la sémantique du `wait`, la preuve de (ii) ⇒ (i), à l'aide du
lemme 3.9, montre l'existence d'un contexte `L` de la forme voulue"*. This file separates the
two halves of that sentence.

* The part that holds for **every** configuration is the shape `AttackerShape` that Lemma 3.9
  builds into the attacker, carried through `Attacks` in `Specification.OpenSound`: a chain of
  `ū⟨v⟩`, `u(x)` and `\pwait` prefixes ending in `0`, in a test `if u = v then 0 else 0`, or in
  the broadcast `new y. ū⟨y⟩` of a fresh name. `exists_shaped_attacker` is Theorem 3.10 read
  with that extra conclusion.

* The part that uses **the form of `P`** is the `\pwait`. It comes from the observation that as
  long as every value in sight is *diagonal* — all its components equal, which is what a
  `diff`-free process has — nothing can diverge: `Val.Div` asks for two components that
  disagree. In `P* = C[Q | \pwait. new x. c̄⟨diff[t,x]⟩]` the only `diff` sits behind the
  `\pwait`, so `Proc.Diag` below, which deliberately does *not* look under a `\pwait`, holds of
  `P*`; and it is preserved by every rule but (next). Hence a divergence of `P*` alongside any
  simple attacker must pass through a phase change (`exists_next_of_divergesStar`,
  `exists_next_of_openDivergesStar`), which is what puts a `\pwait` in the attacker.

**What the thesis claims and this file does not.** Lemma 3.11 states the base case to be a
*test*, and the receptions to come after the `\pwait`. The construction of Lemma 3.9 also
produces the two other base cases, from the rules (div-recv) and (div-send), so the claim is not
the shape the construction gives; for the particular `P*` it is nonetheless true, because after
the phase change the only processes left are the emissions `c̄⟨diff[tᵢ,xᵢ]⟩` on the *public
constant* `c` — there is no reception left, so (div-recv) cannot fire, and the channel of an
emission is deducible, so (div-send) collapses to (div-static). Making that formal needs an
invariant on the processes a phase change can promote, which is not developed here.

**One further gap, in the statement rather than the proof.** Theorem 3.10 needs the attacker
configuration *closed*, as Definition 3.1 asks of a configuration; `NoDiv`, which is where the
hypothesis `fst(P*) ≉diff snd(P*)` of Lemma 3.11 leads, quantifies over the public
pre-configurations without asking for closedness, so it hands out an attacker with free
variables. The two agree, because substituting for the free variables of the attacker distinct
free public constants that occur nowhere else changes nothing: `Preliminaires.conv_replaceConsts`
sends the substituted configuration back to the original, so the substitution both preserves and
reflects `=ᴱ`, hence preserves `≠ᴱ` and `↑` as well. This is §3.1.1's assumption that `ℱpub`
contains infinitely many free constants of each sort, used a second time. That closing
substitution is not formalised here, which is why `exists_shaped_attacker` takes a closed
attacker as its hypothesis and `exists_next_of_not_hiddenOffline`, which starts from `NoDiv`,
concludes only the phase change.
-/

namespace Specification

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## Diagonal values, processes and contexts -/

/-- A *diagonal* value: all its components are the same term. The values of a `diff`-free
process are diagonal. -/
def Val.Diag {τ : S.Srt} (u : Val S α ι τ) : Prop := ∀ i j, u i = u j

theorem Val.diag_map {τ : S.Srt} (u : Val S α Unit τ) (f : ι → Unit) : Val.Diag (u.map f) :=
  fun i j => congrArg u (Subsingleton.elim (f i) (f j))

theorem Val.diag_const {τ : S.Srt} (t : Term S α τ) : Val.Diag (fun _ : ι => t) :=
  fun _ _ => rfl

theorem Val.Diag.substVar [DecidableEq (Sigma α)] {τ υ : S.Srt} {u : Val S α ι τ}
    {x : α υ} {t : Val S α ι υ} (hu : Val.Diag u) (ht : Val.Diag t) :
    Val.Diag (Val.substVar u x t) := fun i j => by
  simp only [Val.substVar, hu i j, ht i j]

/-- A process all of whose values are diagonal — *except* those behind a `\pwait`, which the
current phase cannot reach. The processes of `P*` in Lemma 3.11 are diagonal in this sense: the
only `diff` of `P*` sits behind its `\pwait`. -/
def Proc.Diag : Proc S α ι → Prop
  | .nil => True
  | .par P Q => P.Diag ∧ Q.Diag
  | .repl P => P.Diag
  | .input u _ P => Val.Diag u ∧ P.Diag
  | .output u v P => Val.Diag u ∧ Val.Diag v ∧ P.Diag
  | .ite u v P Q => Val.Diag u ∧ Val.Diag v ∧ P.Diag ∧ Q.Diag
  | .new _ P => P.Diag
  | .wait _ => True

/-- A simple process is diagonal in every component. -/
theorem Proc.diag_map (P : Proc S α Unit) (f : ι → Unit) : (P.map f).Diag := by
  induction P with
  | nil => trivial
  | par _ _ ihP ihQ => exact ⟨ihP, ihQ⟩
  | repl _ ih => exact ih
  | input u _ _ ih => exact ⟨Val.diag_map u f, ih⟩
  | output u v _ ih => exact ⟨Val.diag_map u f, Val.diag_map v f, ih⟩
  | ite u v _ _ ihP ihQ => exact ⟨Val.diag_map u f, Val.diag_map v f, ihP, ihQ⟩
  | new _ _ ih => exact ih
  | wait => trivial

theorem Proc.Diag.substVar [DecidableEq (Sigma α)] {υ : S.Srt} {x : α υ} {t : Val S α ι υ}
    (ht : Val.Diag t) {P : Proc S α ι} (hP : P.Diag) : (P.substVar x t).Diag := by
  induction P with
  | nil => trivial
  | par _ _ ihP ihQ => exact ⟨ihP hP.1, ihQ hP.2⟩
  | repl _ ih => exact ih hP
  | input u y _ ih =>
    refine ⟨hP.1.substVar ht, ?_⟩
    by_cases hy : (⟨_, y⟩ : Sigma α) = (⟨υ, x⟩ : Sigma α)
    · rw [ite_eq_left hy]; exact hP.2
    · rw [ite_eq_right hy]; exact ih hP.2
  | output _ _ _ ih => exact ⟨hP.1.substVar ht, hP.2.1.substVar ht, ih hP.2.2⟩
  | ite _ _ _ _ ihP ihQ =>
    exact ⟨hP.1.substVar ht, hP.2.1.substVar ht, ihP hP.2.2.1, ihQ hP.2.2.2⟩
  | new y _ ih =>
    by_cases hy : (⟨_, y⟩ : Sigma α) = (⟨υ, x⟩ : Sigma α)
    · rw [Proc.substVar, ite_eq_left hy]; exact hP
    · rw [Proc.substVar, ite_eq_right hy]; exact ih hP
  | wait => trivial

/-- A context all of whose values are diagonal. -/
def Ctx.Diag : Ctx S α ι → Prop
  | .hole => True
  | .parL C Q => C.Diag ∧ Q.Diag
  | .parR P C => P.Diag ∧ C.Diag
  | .repl C => C.Diag
  | .input u _ C => Val.Diag u ∧ C.Diag
  | .output u v C => Val.Diag u ∧ Val.Diag v ∧ C.Diag
  | .iteL u v C Q => Val.Diag u ∧ Val.Diag v ∧ C.Diag ∧ Q.Diag
  | .iteR u v P C => Val.Diag u ∧ Val.Diag v ∧ P.Diag ∧ C.Diag
  | .new _ C => C.Diag
  | .wait _ => True

/-- Filling a diagonal context with a diagonal process. A `\pwait` in the context makes the
filling diagonal whatever is put in the hole, which is what Definition 3.9's `P*` uses. -/
theorem Ctx.Diag.fill {C : Ctx S α ι} (hC : C.Diag) {P : Proc S α ι} (hP : P.Diag) :
    (C.fill P).Diag := by
  induction C with
  | hole => exact hP
  | parL _ _ ih => exact ⟨ih hC.1, hC.2⟩
  | parR _ _ ih => exact ⟨hC.1, ih hC.2⟩
  | repl _ ih => exact ih hC
  | input _ _ _ ih => exact ⟨hC.1, ih hC.2⟩
  | output _ _ _ ih => exact ⟨hC.1, hC.2.1, ih hC.2.2⟩
  | iteL _ _ _ _ ih => exact ⟨hC.1, hC.2.1, ih hC.2.2.1, hC.2.2.2⟩
  | iteR _ _ _ _ ih => exact ⟨hC.1, hC.2.1, hC.2.2.1, ih hC.2.2.2⟩
  | new _ _ ih => exact ih hC
  | wait => trivial

/-- A simple context is diagonal in every component. -/
theorem Ctx.diag_map (C : Ctx S α Unit) (f : ι → Unit) : (C.map f).Diag := by
  induction C with
  | hole => trivial
  | parL _ Q ih => exact ⟨ih, Q.diag_map f⟩
  | parR P _ ih => exact ⟨P.diag_map f, ih⟩
  | repl _ ih => exact ih
  | input u _ _ ih => exact ⟨Val.diag_map u f, ih⟩
  | output u v _ ih => exact ⟨Val.diag_map u f, Val.diag_map v f, ih⟩
  | iteL u v _ Q ih => exact ⟨Val.diag_map u f, Val.diag_map v f, ih, Q.diag_map f⟩
  | iteR u v P _ ih => exact ⟨Val.diag_map u f, Val.diag_map v f, P.diag_map f, ih⟩
  | new _ _ ih => exact ih
  | wait => trivial

/-- A configuration whose running processes are all diagonal. The waiting ones are left free:
they are exactly what a `diff` behind a `\pwait` becomes. -/
def PreConfig.Diag (K : PreConfig S α ι) : Prop := ∀ P ∈ K.running, P.Diag

/-- A simple configuration is diagonal in every component: this is the attacker `ℒ` of §3.1.4,
which the definition of `≈diff` takes simple. -/
theorem PreConfig.diag_map (L : PreConfig S α Unit) (f : ι → Unit) : (L.map f).Diag := by
  intro P hP
  obtain ⟨R, -, rfl⟩ := Multiset.mem_map.mp hP
  exact R.diag_map f

theorem PreConfig.Diag.comp [DecidableEq S.Op] {K L : PreConfig S α ι} (hK : K.Diag)
    (hL : L.Diag) : (K.comp L).Diag := by
  intro P hP
  rcases Multiset.mem_add.mp hP with hP | hP
  · exact hK P hP
  · exact hL P hP

/-- **The processes of `P*` are diagonal.** In `P* = C[Q | \pwait. new x. c̄⟨diff[t,x]⟩]` of
Definition 3.9 the context `C` and the observation point `Q` are `diff`-free and the only `diff`
sits behind the `\pwait`, so `P*` is diagonal in the sense of `Proc.Diag` whatever the emission
behind the `\pwait` is. -/
theorem diag_fill_wait {C : Ctx S α ι} (hC : C.Diag) {Q : Proc S α ι} (hQ : Q.Diag)
    (R : Proc S α ι) : (C.fill (.par Q (.wait R))).Diag :=
  hC.fill ⟨hQ, trivial⟩

/-! ## A diagonal configuration does not diverge -/

section NoInstances

variable {E : Rules S α}

/-- **Two diagonal values never disagree.** `Val.Div` asks for one component on which the two
are convertible and one on which they are not; if each of the two values has a single component
repeated, the two cases coincide. -/
theorem not_div_of_diag [Nonempty ι] {τ : S.Srt} {u v : Val S α ι τ} (hu : Val.Diag u)
    (hv : Val.Diag v) : ¬ Val.Div E u v := by
  rintro ⟨hne, hnn⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rcases Classical.em (Conv E (u i₀) (v i₀)) with hc | hc
  · exact hne fun i => by rw [hu i i₀, hv i i₀]; exact hc
  · exact hnn fun i => by rw [hu i i₀, hv i i₀]; exact hc

/-- **A configuration with diagonal running processes does not diverge**: both (div-comm) and
(div-test) need two values of a running process to disagree. -/
theorem not_diverges_of_diag [Nonempty ι] {K : PreConfig S α ι} (hK : K.Diag) :
    ¬ Diverges E K := by
  intro h
  cases h with
  | comm hdiv =>
    exact not_div_of_diag (hK _ (Multiset.mem_cons_self _ _)).1
      (hK _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))).1 hdiv
  | test hdiv =>
    obtain ⟨hu, hv, -⟩ := hK _ (Multiset.mem_cons_self _ _)
    exact not_div_of_diag hu hv hdiv

end NoInstances

section Diag

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op] {E : Rules S α}

/-- **Only the rule (next) breaks diagonality**: every other rule keeps the running processes
diagonal, since the values it moves around come from diagonal processes and the name it creates
is the same in every component. The rule (wait) sends a process to the waiting multiset, where
`PreConfig.Diag` no longer constrains it. -/
theorem Transition.diag {K K' : PreConfig S α ι} (hK : K.Diag) (h : Transition E K K') :
    K'.Diag ∨ (K.waiting ≠ 0 ∧ K' = ⟨K.names, K.waiting, 0⟩) := by
  cases h with
  | nil => exact .inl fun P hP => hK P (Multiset.mem_cons_of_mem hP)
  | par =>
    refine .inl fun P hP => ?_
    have h := hK _ (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_cons.mp hP with rfl | hP
    · exact h.1
    · rcases Multiset.mem_cons.mp hP with rfl | hP
      · exact h.2
      · exact hK P (Multiset.mem_cons_of_mem hP)
  | repl =>
    refine .inl fun P hP => ?_
    have h := hK _ (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_cons.mp hP with rfl | hP
    · exact h
    · rcases Multiset.mem_cons.mp hP with rfl | hP
      · exact h
      · exact hK P (Multiset.mem_cons_of_mem hP)
  | comm =>
    refine .inl fun P hP => ?_
    have hin := hK _ (Multiset.mem_cons_self _ _)
    have hout := hK _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    rcases Multiset.mem_cons.mp hP with rfl | hP
    · exact Proc.Diag.substVar hout.2.1 hin.2
    · rcases Multiset.mem_cons.mp hP with rfl | hP
      · exact hout.2.2
      · exact hK P (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hP))
  | test_true =>
    refine .inl fun P hP => ?_
    have h := hK _ (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_cons.mp hP with rfl | hP
    · exact h.2.2.1
    · exact hK P (Multiset.mem_cons_of_mem hP)
  | test_false =>
    refine .inl fun P hP => ?_
    have h := hK _ (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_cons.mp hP with rfl | hP
    · exact h.2.2.2
    · exact hK P (Multiset.mem_cons_of_mem hP)
  | new hn hτ hfresh =>
    refine .inl fun P hP => ?_
    have h := hK _ (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_cons.mp hP with rfl | hP
    · exact Proc.Diag.substVar (Val.diag_const _) h
    · exact hK P (Multiset.mem_cons_of_mem hP)
  | wait => exact .inl fun P hP => hK P (Multiset.mem_cons_of_mem hP)
  | next hne => exact .inr ⟨hne, rfl⟩

/-- **A divergence of a diagonal configuration has to pass through a phase change.** This is
the observation Lemma 3.11 needs about the form of `P*`: nothing the attacker does before the
`\pwait` can make the two components disagree, so the attacker it exhibits contains a `\pwait`.
-/
theorem exists_next_of_divergesStar [Nonempty ι] {K K' : PreConfig S α ι}
    (hsteps : Transitions E K K') (hdiv : Diverges E K') :
    K.Diag → ∃ K₁ : PreConfig S α ι, Transitions E K K₁ ∧ K₁.Diag ∧ K₁.waiting ≠ 0 ∧
      DivergesStar E ⟨K₁.names, K₁.waiting, 0⟩ := by
  induction hsteps using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun hK => absurd hdiv (not_diverges_of_diag hK)
  | @head K₀ K₁ hstep hrest ih =>
    intro hK
    rcases hstep.diag hK with hK₁ | ⟨hne, rfl⟩
    · obtain ⟨K₂, hsteps₂, h₂, hne₂, hd₂⟩ := ih hK₁
      exact ⟨K₂, .head hstep hsteps₂, h₂, hne₂, hd₂⟩
    · exact ⟨K₀, .refl, hK, hne, ⟨K', hrest, hdiv⟩⟩

end Diag

/-! ## The same for the open semantics -/

section OpenDiag

variable [Kinds S] {E : Rules S α}

/-- A deducible value built from diagonal knowledge is diagonal: the attacker applies the same
public symbol in every component. -/
theorem Deducible.diag {D : Set (Know S α ι)} (hD : ∀ k ∈ D, Val.Diag (Sigma.snd k))
    {τ : S.Srt} {u : Val S α ι τ} (h : Deducible D u) : Val.Diag u := by
  induction h with
  | known hmem => exact hD _ hmem
  | app hf hpub us _ ih => exact fun i j => by simp only [ih _ i j]

/-- A deducible value's names come from the knowledge: the attacker applies public symbols, and
public symbols are not names. -/
theorem Deducible.namesIn {D : Set (Know S α ι)} {N : ι → Finset S.Op}
    (hD : ∀ k ∈ D, Val.NamesIn N (Sigma.snd k)) {τ : S.Srt} {u : Val S α ι τ}
    (h : Deducible D u) : Val.NamesIn N u := by
  induction h with
  | known hk => exact hD _ hk
  | @app τ' f hf hpub us hus ih =>
    intro i n hn hocc
    rcases hocc.app_inv with rfl | ⟨j, hj⟩
    · exact absurd hpub (Kinds.nm_not_pub _ hn)
    · exact ih j i n hn hj

/-- An extended configuration whose running processes and whose knowledge are all diagonal. -/
structure ExtConfig.Diag (I : ExtConfig S α ι) : Prop where
  /-- The running processes are diagonal. -/
  config : I.config.Diag
  /-- So is everything the attacker knows. -/
  knows : ∀ k ∈ I.knows, Val.Diag (Sigma.snd k)

/-- **A diagonal extended configuration is not divergent.** The rule (div-static) is the one
the attacker performs on its own, and it needs two deducible values that disagree; by
`Deducible.diag` both are diagonal. -/
theorem not_openDiverges_of_diag [Nonempty ι] {I : ExtConfig S α ι} (hI : I.Diag) :
    ¬ OpenDiverges E I := by
  intro h
  cases h with
  | inner hd => exact not_diverges_of_diag hI.config hd
  | recv hv hdiv =>
    exact not_div_of_diag (hI.config _ (Multiset.mem_cons_self _ _)).1 (hv.diag hI.knows) hdiv
  | send hv hdiv =>
    exact not_div_of_diag (hI.config _ (Multiset.mem_cons_self _ _)).1 (hv.diag hI.knows) hdiv
  | static hu hv hdiv => exact not_div_of_diag (hu.diag hI.knows) (hv.diag hI.knows) hdiv

section Steps

variable [DecidableEq (Sigma α)] [DecidableEq S.Op]

/-- **Only the rule (next) breaks diagonality**, in the open semantics too: the message the
attacker sends is deducible, hence diagonal, and the one it receives comes from a diagonal
emission. -/
theorem OpenTransition.diag {I I' : ExtConfig S α ι} (hI : I.Diag)
    (h : OpenTransition E I I') :
    I'.Diag ∨ (I.config.waiting ≠ 0 ∧
      I' = ⟨⟨I.config.names, I.config.waiting, 0⟩, I.knows⟩) := by
  cases h with
  | step hstep =>
    rcases hstep.diag hI.config with hK' | ⟨hne, hK'⟩
    · exact .inl ⟨hK', hI.knows⟩
    · exact .inr ⟨hne, by rw [hK']⟩
  | recv ht hv huv =>
    refine .inl ⟨fun P hP => ?_, hI.knows⟩
    have hin := hI.config _ (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_cons.mp hP with rfl | hP
    · exact Proc.Diag.substVar (ht.diag hI.knows) hin.2
    · exact hI.config P (Multiset.mem_cons_of_mem hP)
  | send hv huv =>
    have hout := hI.config _ (Multiset.mem_cons_self _ _)
    refine .inl ⟨fun P hP => ?_, fun k hk => ?_⟩
    · rcases Multiset.mem_cons.mp hP with rfl | hP
      · exact hout.2.2
      · exact hI.config P (Multiset.mem_cons_of_mem hP)
    · rcases hk with rfl | hk
      · exact hout.2.1
      · exact hI.knows k hk

/-- **An open divergence of a diagonal extended configuration has to pass through a phase
change**, the open counterpart of `exists_next_of_divergesStar`. -/
theorem exists_next_of_openDivergesStar [Nonempty ι] {I I' : ExtConfig S α ι}
    (hsteps : OpenTransitions E I I') (hdiv : OpenDiverges E I') :
    I.Diag → ∃ J : ExtConfig S α ι, OpenTransitions E I J ∧ J.Diag ∧ J.config.waiting ≠ 0 ∧
      OpenDivergesStar E ⟨⟨J.config.names, J.config.waiting, 0⟩, J.knows⟩ := by
  induction hsteps using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun hI => absurd hdiv (not_openDiverges_of_diag hI)
  | @head I₀ I₁ hstep hrest ih =>
    intro hI
    rcases hstep.diag hI with hI₁ | ⟨hne, rfl⟩
    · obtain ⟨J, hsteps₂, h₂, hne₂, hd₂⟩ := ih hI₁
      exact ⟨J, .head hstep hsteps₂, h₂, hne₂, hd₂⟩
    · exact ⟨I₀, .refl, hI, hne, ⟨I', hrest, hdiv⟩⟩

end Steps

end OpenDiag

/-! ## Lemma 3.11 -/

section Shape

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op] [Nonempty ι] {E : Rules S α}
  [∀ τ : S.Srt, Infinite (α τ)]

/-- **Lemma 3.11.** Whatever public closed configuration `ℒ` makes the double configuration
`𝒦` diverge, a *single sequential* public closed process `M` does too, and `M` is a chain of
`ū⟨v⟩`, `u(x)` and `\pwait` prefixes ending in `0`, in a test, or in the broadcast of a fresh
name. Together with `exists_next_of_divergesStar` — which forces one of those prefixes to be a
`\pwait` when `𝒦` is `P*` — this is the shape Lemma 3.11 asks for. -/
theorem exists_shaped_attacker [Finite ι] (hinf : PubConstsInfinite S) (hfreenm : FreeNames E)
    (hpubfree : ∀ c : S.Op, Kinds.Pub c → S.arity c = 0 → FreeSem E c)
    {K : PreConfig S α ι} (hsimple : K.SimpleNames) (hcl : K.AllClosed) (hnm : K.AllNamesIn)
    {L : PreConfig S α Unit} (hL : L.Public) (hLcl : (L.map fun _ : ι => ()).AllClosed)
    (h : DivergesStar E ((L.map fun _ : ι => ()).comp K)) :
    ∃ M : Proc S α Unit, M.Closed ∧ M.Public ∧ AttackerShape M ∧
      DivergesStar E ((⟨fun _ => ∅, {M.map fun _ : ι => ()}, 0⟩ : PreConfig S α ι).comp K) :=
  exists_attacker_of_openDivergesStar hsimple hcl
    ((divergesStar_iff_openDivergesStar hinf hfreenm hpubfree hsimple hcl hnm).mp
      ⟨L, hL, hLcl, h⟩)

end Shape

/-! ## `P*` and the phase change

The two processes Definition 3.9 compares are the projections of a single bi-process `P*`, and
the double configuration of `P*` witnesses `≈diff` between them — provided its two projections
mention the same names, which they do as soon as the secret's names occur in the protocol, and
which the convention of §3.1.4 that the double configuration restricts *simple* names demands.
-/

section Star

/-- `diff[u,v]`: the bi-value with `u` on the first component and `v` on the second (§3.1.4). -/
def diffVal {τ : S.Srt} (u v : Term S α τ) : Val S α Bool τ := fun b => cond b u v

@[simp] theorem diffVal_true {τ : S.Srt} (u v : Term S α τ) : diffVal u v true = u := rfl

@[simp] theorem diffVal_false {τ : S.Srt} (u v : Term S α τ) : diffVal u v false = v := rfl

/-- `P* = C[Q | \pwait. new x. c̄⟨diff[t,x]⟩]` of Definition 3.9, as a bi-process. -/
noncomputable def starProc {c : S.Op} (hc : S.arity c = 0) (C : Ctx S α Unit)
    (Q : Proc S α Unit) {τ : S.Srt} (t : Val S α Unit τ) (x : α τ) : Proc S α Bool :=
  (C.map fun _ => ()).fill (.par (Q.map fun _ => ())
    (.wait (.new x (.output (fun _ => constTerm hc rfl) (diffVal (t ()) (.var x)) .nil))))

section Simple

variable {c : S.Op} {hc : S.arity c = 0} {C : Ctx S α Unit} {Q : Proc S α Unit} {τ : S.Srt}
  {t : Val S α Unit τ} {x : α τ}

/-- A bi-process filled into the image of a simple context projects to the simple context. -/
theorem fill_map_proj (C : Ctx S α Unit) (R : Proc S α Bool) (f : Unit → Bool) :
    (((C.map fun _ : Bool => (() : Unit)).fill R).map f) = C.fill (R.map f) := by
  rw [← Ctx.map_fill, Ctx.map_map, show ((fun _ : Bool => (() : Unit)) ∘ f) = id from rfl,
    Ctx.map_id]

@[simp] theorem map_map_proj (Q : Proc S α Unit) (f : Unit → Bool) :
    ((Q.map fun _ : Bool => (() : Unit)).map f) = Q := by
  rw [Proc.map_map, show ((fun _ : Bool => (() : Unit)) ∘ f) = id from rfl, Proc.map_id]

@[simp] theorem fst_starProc : (starProc hc C Q t x).fst =
    C.fill (.par Q (.wait (.new x (.output (fun _ => constTerm hc rfl) t .nil)))) := by
  simp only [starProc, Proc.fst, fill_map_proj, Proc.map, map_map_proj, Val.map,
    Function.comp_def, diffVal_true]

@[simp] theorem snd_starProc : (starProc hc C Q t x).snd =
    C.fill (.par Q (.wait (.new x (.output (fun _ => constTerm hc rfl)
      (fun _ => .var x) .nil)))) := by
  simp only [starProc, Proc.snd, fill_map_proj, Proc.map, map_map_proj, Val.map,
    Function.comp_def, diffVal_false]

/-- **The bi-process `P*` is diagonal**: its only `diff` sits behind the `\pwait`. -/
theorem diag_starProc : (starProc hc C Q t x).Diag :=
  diag_fill_wait (C.diag_map _) (Q.diag_map _) _

end Simple

section Config

variable [Kinds S] [DecidableEq S.Op]

/-- `𝒦(P*)`, the double configuration of `P*`. -/
noncomputable def starConfig {c : S.Op} (hc : S.arity c = 0) (C : Ctx S α Unit)
    (Q : Proc S α Unit) {τ : S.Srt} (t : Val S α Unit τ) (x : α τ) : PreConfig S α Bool :=
  ⟨fun _ => procNames (starProc hc C Q t x).fst, {starProc hc C Q t x}, 0⟩

variable {c : S.Op} {hc : S.arity c = 0} {C : Ctx S α Unit} {Q : Proc S α Unit} {τ : S.Srt}
  {t : Val S α Unit τ} {x : α τ}

theorem diag_starConfig : (starConfig hc C Q t x).Diag := by
  intro P hP
  obtain rfl := Multiset.mem_singleton.mp hP
  exact diag_starProc

section Div

variable [DecidableEq (Sigma α)] {E : Rules S α}

/-- The double configuration of `P*` witnesses the diff-equivalence of Definition 3.9, so a
secret that is not hidden off-line gives a divergence of `𝒦(P*)`. -/
theorem not_noDiv_starConfig
    (hnames : procNames (starProc hc C Q t x).fst = procNames (starProc hc C Q t x).snd)
    (h : ¬ HiddenOffline (DiffEquiv E) hc C Q t x) : ¬ NoDiv E (starConfig hc C Q t x) := by
  intro hnd
  refine h ⟨starConfig hc C Q t x, fun _ _ => rfl, hnd, ?_, ?_⟩
  · simp only [starConfig, configOf, PreConfig.map, Function.comp_def, Multiset.map_singleton,
      Multiset.map_zero, fst_starProc]
  · simp only [starConfig, configOf, PreConfig.map, Function.comp_def, Multiset.map_singleton,
      Multiset.map_zero, hnames, snd_starProc]

/-- **Lemma 3.11, the `\pwait`.** A secret that is not hidden off-line gives a simple attacker
`ℒ` and a divergence of `ℒ | 𝒦(P*)` that passes through a *phase change*: up to that point
every value in sight is diagonal, so nothing can diverge. This is the step the thesis justifies
by "étant donné la forme de `P` et la sémantique du `\pwait`", and it is what puts the `\pwait`
into the attacker Lemma 3.9 builds. -/
theorem exists_next_of_not_hiddenOffline
    (hnames : procNames (starProc hc C Q t x).fst = procNames (starProc hc C Q t x).snd)
    (h : ¬ HiddenOffline (DiffEquiv E) hc C Q t x) :
    ∃ (L : PreConfig S α Unit) (K₁ : PreConfig S α Bool), L.Public ∧ L.AllClosed ∧
      Transitions E ((diag L).comp (starConfig hc C Q t x)) K₁ ∧ K₁.Diag ∧
      K₁.waiting ≠ 0 ∧ DivergesStar E ⟨K₁.names, K₁.waiting, 0⟩ := by
  obtain ⟨L, hL, hLcl, hdiv⟩ : ∃ L : PreConfig S α Unit, L.Public ∧ L.AllClosed ∧
      DivergesStar E ((diag L).comp (starConfig hc C Q t x)) := by
    by_contra hcon
    exact not_noDiv_starConfig hnames h fun L hL hLcl hd => hcon ⟨L, hL, hLcl, hd⟩
  obtain ⟨K', hsteps, hd⟩ := hdiv
  obtain ⟨K₁, hsteps₁, hdiag₁, hne₁, hd₁⟩ :=
    exists_next_of_divergesStar hsteps hd ((PreConfig.diag_map L _).comp diag_starConfig)
  exact ⟨L, K₁, hL, hLcl, hsteps₁, hdiag₁, hne₁, hd₁⟩

end Div

end Config

end Star

end Specification
