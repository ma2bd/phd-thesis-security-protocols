import Procedure.Complete
import Procedure.Criterion
import Procedure.Strat
import Procedure.Resolved
import Procedure.Initial
import Specification

/-!
# The contract: what a refactor must not change

The development is a proved artifact, and the refactors planned in `PLAN-CH4.md` — annotating the
constraints with their arity, making `Ψ` write-only, putting the phase in the state — all touch
the state type or the measure. This file pins the statements that must survive them **verbatim**:
the two directions of chapter 4's main theorem and the bridge to chapter 3's semantics, together
with three of chapter 3's own results as a backstop, and §4.6's criterion, which joins the two
directions at the encoding the construction runs on.

Each signature is pinned with `#guard_msgs`, so a change to any of them breaks *this* file rather
than silently weakening a theorem elsewhere. The termination results are deliberately **not** here:
the measure is expected to change shape, and `lem:term_preres`' conditional clauses are among the
things the refactor is meant to remove.

What this file checks is the statement only. What a refactor must also preserve is that nothing is
`sorry`ed and that the axioms stay `[propext, Classical.choice, Quot.sound]`: the build enforces the
first, and `Audit.lean` at the package root — run after the build, by CI as well — walks the
compiled environment of all five libraries and enforces the second.
-/

/--
info: @Procedure.exists_resolved_of_initial_renClosure : ∀ {S : Preliminaires.Signature} {α :
  S.Srt → Type} {ι : Type} [inst : Specification.Kinds S] [inst_1 : DecidableEq (Sigma α)]
  [Fintype ι] [Nonempty ι] [Subsingleton ι] [∀ (τ : S.Srt), Infinite (α τ)] {E R :
  Preliminaires.Rules S α} {θ : Preliminaires.Subst S α α} (i₀ : ι) {Γ₀ :
  Specification.CSystem S α ι} {W : (τ : S.Srt) → α τ → α τ}, Preliminaires.SubtermProperty
  R → (∀ p ∈ R, Preliminaires.Conv E p.lhs p.rhs) → (∀ p ∈ E, Preliminaires.Conv R p.lhs
  p.rhs) → Preliminaires.Confluent R → Preliminaires.Terminating R → (∀ (υ : S.Srt) (l' r' :
  Preliminaires.Term S α υ), ⟨υ, (l', r')⟩ ∈ R → ∀ (y : α υ), l' ≠ Preliminaires.Term.var y)
  → (∀ (υ : S.Srt), Specification.PubTerm (Specification.cstTerm S α υ))
  → Procedure.WFresh W Γ₀
  → Specification.SysWF Γ₀ → Specification.Sol E Γ₀ θ → ∃ Λ rc' lv', Procedure.XStdStar
  (Preliminaires.renClosure R) (Procedure.ofCSystemW W Γ₀) Λ ∧ Procedure.XResolved E
  (Preliminaires.renClosure R) Λ ∧ Procedure.RcOk rc' Λ ∧ Procedure.XSatBy E
  (Preliminaires.renClosure R) false rc' lv' Λ ∧
  Procedure.XLinkStep (Procedure.rcW W (Procedure.rcOfSol Γ₀ θ)) (Procedure.ofCSystemW W Γ₀) rc' Λ
-/
#guard_msgs (whitespace := lax) in
#check @Procedure.exists_resolved_of_initial_renClosure

/--
info: @Procedure.exists_resolved_of_initial : ∀ {S : Preliminaires.Signature} {α : S.Srt → Type}
  {ι : Type} [inst : Specification.Kinds S] [inst_1 : DecidableEq (Sigma α)] [Fintype ι]
  [Nonempty ι] [Subsingleton ι] [∀ (τ : S.Srt), Infinite (α τ)] {E R : Preliminaires.Rules S
  α} {θ : Preliminaires.Subst S α α} (i₀ : ι) {Γ₀ : Specification.CSystem S α ι} {W : (τ :
  S.Srt) → α τ → α τ}, Preliminaires.SubtermProperty R → (∀ p ∈ R, Preliminaires.Conv E
  p.lhs p.rhs) → (∀ p ∈ E, Preliminaires.Conv R p.lhs p.rhs) → Preliminaires.Confluent R →
  Preliminaires.Terminating R → (∀ (υ : S.Srt) (l' r' : Preliminaires.Term S α υ), ⟨υ, (l',
  r')⟩ ∈ R → ∀ (y : α υ), l' ≠ Preliminaires.Term.var y) → (∀ (υ : S.Srt),
  Specification.PubTerm (Specification.cstTerm S α υ)) → Procedure.WFresh W Γ₀
  → Specification.SysWF
  Γ₀ → Specification.Sol E Γ₀ θ → (∀ (Θ : Procedure.XSystem S α ι), Procedure.XStdStar R
  (Procedure.ofCSystemW W Γ₀) Θ → Procedure.XRulesFresh R Θ) → ∃ Λ rc' lv',
  Procedure.XStdStar R (Procedure.ofCSystemW W Γ₀) Λ ∧ Procedure.XResolved E R Λ ∧
  Procedure.RcOk rc' Λ ∧ Procedure.XSatBy E R false rc' lv' Λ ∧
  Procedure.XLinkStep (Procedure.rcW W (Procedure.rcOfSol Γ₀ θ)) (Procedure.ofCSystemW W Γ₀) rc' Λ
-/
#guard_msgs (whitespace := lax) in
#check @Procedure.exists_resolved_of_initial

/--
info: @Procedure.sol_iff_exists_resolved : ∀ {S : Preliminaires.Signature} {α : S.Srt → Type} {ι :
  Type} [inst : DecidableEq (Sigma α)] [inst_1 : Specification.Kinds S] [Finite ι] [Nonempty ι]
  [∀ (τ : S.Srt), Infinite (α τ)] {E R : Preliminaires.Rules S α} [Subsingleton ι] [Nonempty
  S.Srt] (i₀ : ι) {W : (τ : S.Srt) → α τ → α τ} {Γ₀ : Specification.CSystem S α ι},
  Specification.FreeConstsInfinite E → Preliminaires.SubtermProperty R → (∀ p ∈ R,
  Preliminaires.Conv E p.lhs p.rhs) → (∀ p ∈ E, Preliminaires.Conv R p.lhs p.rhs) →
  Preliminaires.Confluent R → Preliminaires.Terminating R → (∀ (υ : S.Srt) (l' r' :
  Preliminaires.Term S α υ), ⟨υ, (l', r')⟩ ∈ R → ∀ (y : α υ), l' ≠ Preliminaires.Term.var y) →
  (∀ p ∈ R, ∀ (f : S.Op), Preliminaires.Occurs f p.lhs ∨ Preliminaires.Occurs f p.rhs →
  ¬Preliminaires.FreeSem E f) → (∀ (υ : S.Srt), Specification.PubTerm (Specification.cstTerm S α
  υ)) → Procedure.WFresh W Γ₀ → Specification.SysWF Γ₀ → ((∃ θ, Specification.Sol E Γ₀ θ) ↔ ∃ Λ,
  Procedure.XStdStar (Preliminaires.renClosure R) (Procedure.ofCSystemW W Γ₀) Λ ∧
  Procedure.XResolved E (Preliminaires.renClosure R) Λ)
-/
#guard_msgs (whitespace := lax) in
#check @Procedure.sol_iff_exists_resolved

/--
info: @Procedure.xSatisfiable_of_resolved_derivation : ∀ {S : Preliminaires.Signature} {α :
  S.Srt → Type} {ι : Type} [inst : Specification.Kinds S] [inst_1 : DecidableEq (Sigma α)]
  [Nonempty ι] [∀ (τ : S.Srt), Infinite (α τ)] {E R : Preliminaires.Rules S α} {Y : Set
  (Sigma α)} {Γ₀ : Specification.CSystem S α ι}, (∀ p ∈ R, ∀ (f : S.Op),
  Preliminaires.Occurs f p.lhs ∨ Preliminaires.Occurs f p.rhs → ¬Preliminaires.FreeSem E f)
  → Specification.SysWF Γ₀ → ∀ {Γ : Procedure.XSystem S α ι}, Procedure.XTransStar R
  (Procedure.ofCSystem Γ₀) Γ → Procedure.XResolved E R Γ → ∀ (hc : Procedure.FreshConsts E
  Γ), Procedure.XSatisfiable E R Y Γ
-/
#guard_msgs (whitespace := lax) in
#check @Procedure.xSatisfiable_of_resolved_derivation

/--
info: @Procedure.xSatisfiable_of_resolved : ∀ {S : Preliminaires.Signature} {α : S.Srt → Type}
  {ι : Type} [inst : Specification.Kinds S] [inst_1 : DecidableEq (Sigma α)] {E R :
  Preliminaires.Rules S α} {Γ : Procedure.XSystem S α ι} [Nonempty ι] [∀ (τ : S.Srt),
  Infinite (α τ)] {Y : Set (Sigma α)}, (∀ p ∈ R, ∀ (f : S.Op), Preliminaires.Occurs f p.lhs
  ∨ Preliminaires.Occurs f p.rhs → ¬Preliminaires.FreeSem E f) → Procedure.XSysWF Γ →
  Procedure.XSigmaOk Γ → Procedure.XResolved E R Γ → ∀ (hc : Procedure.FreshConsts E Γ),
  Procedure.XSatisfiable E R Y Γ
-/
#guard_msgs (whitespace := lax) in
#check @Procedure.xSatisfiable_of_resolved

/--
info: @Procedure.xSatisfiable_ofCSystem : ∀ {S : Preliminaires.Signature} {α : S.Srt → Type} {ι
  : Type} [inst : Specification.Kinds S] [inst_1 : DecidableEq (Sigma α)] {E R :
  Preliminaires.Rules S α} {Γ : Specification.CSystem S α ι} {Y : Set (Sigma α)},
  Specification.SysWF Γ → Specification.Satisfiable E Γ → Procedure.XSatisfiable E R Y
  (Procedure.ofCSystem Γ)
-/
#guard_msgs (whitespace := lax) in
#check @Procedure.xSatisfiable_ofCSystem

/--
info: @Procedure.xSysWF_ofCSystem : ∀ {S : Preliminaires.Signature} {α : S.Srt → Type} {ι :
  Type} [inst : Specification.Kinds S] [inst_1 : DecidableEq (Sigma α)] [Nonempty ι] {Γ :
  Specification.CSystem S α ι}, Specification.SysWF Γ → Procedure.XSysWF
  (Procedure.ofCSystem Γ)
-/
#guard_msgs (whitespace := lax) in
#check @Procedure.xSysWF_ofCSystem

/--
info: @Specification.equiv_incl : ∀ {S : Preliminaires.Signature} {α : S.Srt → Type} [inst :
  Specification.Kinds S] [inst_1 : DecidableEq (Sigma α)] [inst_2 : DecidableEq S.Op] {E :
  Preliminaires.Rules S α} [∀ (τ : S.Srt), Nonempty (α τ)] {K₁ K₂ : Specification.PreConfig
  S α Unit}, (Specification.DiffEquiv E K₁ K₂ → Specification.StrongBarbedCong E K₁ K₂) ∧
  (Specification.StrongBarbedCong E K₁ K₂ → Specification.BarbedCong E K₁ K₂) ∧
  (Specification.BarbedCong E K₁ K₂ → Specification.MayEquiv E K₁ K₂)
-/
#guard_msgs (whitespace := lax) in
#check @Specification.equiv_incl

/--
info: @Specification.divergesStar_iff_symbDivergesStar : ∀ {S : Preliminaires.Signature} {α :
  S.Srt → Type} [inst : Specification.Kinds S] [inst_1 : DecidableEq (Sigma α)] [inst_2 :
  DecidableEq S.Op] [Nonempty S.Srt] [∀ (τ : S.Srt), Infinite (α τ)] {E :
  Preliminaires.Rules S α}, Specification.FreeConstsInfinite E → Specification.FreeNames E →
  ∀ {K : Specification.PreConfig S α Bool}, K.SimpleNames → K.AllClosed → K.AllNamesIn → ((∃
  L, L.Public ∧ (Specification.PreConfig.map (fun x ↦ ()) L).AllClosed ∧
  Specification.DivergesStar E ((Specification.PreConfig.map (fun x ↦ ()) L).comp K)) ↔
  Specification.SymbDivergesStar E (Specification.SymbConfig.of K))
-/
#guard_msgs (whitespace := lax) in
#check @Specification.divergesStar_iff_symbDivergesStar

/--
info: @Specification.satisfiable_unifSystem_iff : ∀ {S : Preliminaires.Signature} {α : S.Srt →
  Type} [inst : DecidableEq (Sigma α)] [inst_1 : Specification.Kinds S] {E :
  Preliminaires.Rules S α}, Specification.FreeConstsInfinite E → ∀ {τ : S.Srt} {u v :
  Preliminaires.Term S α τ} {xs : List (Sigma α)}, (∀ q ∈ u.varFinset, q ∈ xs) → (∀ q ∈
  v.varFinset, q ∈ xs) → (Specification.Satisfiable E (Specification.unifSystem xs u v) ↔ ∃
  σ, (∀ (ν : S.Srt) (x : α ν), Specification.PubTerm (σ ν x)) ∧ Preliminaires.Conv E
  (Preliminaires.Term.subst σ u) (Preliminaires.Term.subst σ v))
-/
#guard_msgs (whitespace := lax) in
#check @Specification.satisfiable_unifSystem_iff
