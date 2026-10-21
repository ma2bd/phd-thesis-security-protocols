import Specification.Contexts
import Specification.Safety

/-!
# The security properties of §3.2

The properties themselves: simple secrecy (`def:simple_secrecy`), resistance to off-line dictionary
attacks (`def:att_dict`) and strong secrecy (`def:strong_secrecy`), each stated on a protocol
presented as `C[Q]` in the sense of `Specification.Contexts`.

Two of them are *safety* properties, of the shape "no public context makes the process signal on the
private constant `bad`"; `signalProcOn_signalOnly` checks that the signal they add satisfies
condition (*) of `lem:codage_surete` — `bad` occurs in it only as the *channel*, its payload being
the public channel constant — so that `Split.codage_surete` applies to them and turns them into the
absence of divergence. The other two are stated with respect to an observational equivalence, taken
as a parameter, as the thesis does ("soit `≅` une équivalence observationnelle parmi `≈may`, `≈b`,
`≈bf`, `≈diff`").

`def:auth` (authentication) is not here: it quantifies over monitor processes `T_inj` and
`T_non-inj` that the thesis specifies in prose and only sketches as an encoding.
-/

namespace Specification

open Preliminaires

variable {S : Signature} {α : S.Srt → Type}

section Signal

variable [Kinds S] {E : Rules S α}

/-! ## The signal -/

/-- The signal `bad⟨bad⟩` of §3.2. -/
def signalProc {bad : S.Op} (h0 : S.arity bad = 0) : Proc S α Unit :=
  .output (fun _ => constTerm h0 rfl) (fun _ => constTerm h0 rfl) .nil

/-- The channel to signal on. -/
def signalChan {bad : S.Op} (h0 : S.arity bad = 0) : Chan S α :=
  ⟨S.resSort bad, constTerm h0 rfl⟩

/-- The signal `bad⟨v⟩`, whose payload is immaterial to the barb: `Emits` looks at the channel only.
Condition (*) of `lem:codage_surete` asks the payload to avoid `bad`, so the properties below emit
the public channel constant. -/
def signalProcOn {bad : S.Op} (h0 : S.arity bad = 0) {υ : S.Srt} (v : Val S α Unit υ) :
    Proc S α Unit := .output (fun _ => constTerm h0 rfl) v .nil

/-- Such a signal satisfies condition (*) of `lem:codage_surete`: `bad` occurs in it only as the
channel of an emission on `bad`. -/
theorem signalProcOn_signalOnly (D : Split E) {υ : S.Srt} {v : Val S α Unit υ}
    (hv : D.BadFree (v ())) : D.SignalOnly (signalProcOn (α := α) D.bad_arity v) :=
  ⟨Or.inr ⟨rfl, rfl⟩, hv, trivial⟩

/-- In particular the signal the properties below use, whose payload is the public channel
constant, satisfies it. -/
theorem signalProcOn_chan_signalOnly (D : Split E) {c : S.Op} (hc : S.arity c = 0)
    (hcb : c ≠ D.bad) :
    D.SignalOnly (signalProcOn (α := α) D.bad_arity (fun _ => constTerm hc rfl)) :=
  signalProcOn_signalOnly D fun hocc => hcb (eq_of_occurs_constTerm hc rfl hocc).symm

end Signal

section Properties

variable [Kinds S] [DecidableEq S.Op] [DecidableEq (Sigma α)] {E : Rules S α}

/-! ## A process as a configuration -/

open Classical in
/-- The names occurring in a term. -/
noncomputable def termNames : ∀ {τ : S.Srt}, Term S α τ → Finset S.Op
  | _, .var _ => ∅
  | _, .app f _ ts =>
      (if Kinds.Nm f then {f} else ∅) ∪ Finset.univ.biUnion fun i => termNames (ts i)

/-- The names occurring in a process. -/
noncomputable def procNames : Proc S α Unit → Finset S.Op
  | .nil => ∅
  | .par P Q => procNames P ∪ procNames Q
  | .repl P => procNames P
  | .input u _ P => termNames (u ()) ∪ procNames P
  | .output u v P => termNames (u ()) ∪ termNames (v ()) ∪ procNames P
  | .ite u v P Q => termNames (u ()) ∪ termNames (v ()) ∪ procNames P ∪ procNames Q
  | .new _ P => procNames P
  | .wait P => procNames P

/-- `𝒦(P) = names(P); {P}; ∅`: a process seen as a configuration (§3.1.2). -/
noncomputable def configOf (P : Proc S α Unit) : PreConfig S α Unit :=
  ⟨fun _ => procNames P, {P}, 0⟩

/-! ## The properties -/

/-- **`def:simple_secrecy`.** The *simple secrecy* of `t` from the point `Q` in `P = C[Q]`: no
public context makes `C[Q | c(x). if x = t then bad⟨c⟩]` signal on `bad`. The thesis writes the
signal `bad⟨⟩`; a payload is needed here, and the public channel constant is one that condition (*)
of `lem:codage_surete` accepts. Here `bad` is a private free constant and `c` a public one, neither
occurring in `P`, and `x` is a variable of the sort of `t` that the context binds nowhere. -/
def SimpleSecrecy (E : Rules S α) {bad c : S.Op} (hbad : S.arity bad = 0)
    (hc : S.arity c = 0) (C : Ctx S α Unit) (Q : Proc S α Unit) {τ : S.Srt}
    (t : Val S α Unit τ) (x : α τ) : Prop :=
  ∀ L : PreConfig S α Unit, L.Public →
    ¬ Barb E (L.comp (configOf (C.fill (.par Q
      (.input (fun _ => constTerm hc rfl) x
        (.ite (fun _ => .var x) t (signalProcOn hbad (fun _ => constTerm hc rfl))
          .nil))))))
      (signalChan hbad)

/-- **`def:att_dict`.** The term `t` is *hidden off-line* from the point `Q` in `P = C[Q]` with
respect to the equivalence `R`: after the active phase of the protocol, the attacker cannot tell the
secret `t` from a fresh name. -/
def HiddenOffline (R : PreConfig S α Unit → PreConfig S α Unit → Prop) {c : S.Op}
    (hc : S.arity c = 0) (C : Ctx S α Unit) (Q : Proc S α Unit) {τ : S.Srt}
    (t : Val S α Unit τ) (x : α τ) : Prop :=
  R (configOf (C.fill (.par Q (.wait (.new x (.output (fun _ => constTerm hc rfl) t .nil))))))
    (configOf (C.fill (.par Q
      (.wait (.new x (.output (fun _ => constTerm hc rfl) (fun _ => .var x) .nil))))))

/-- **`def:strong_secrecy`.** The *strong secrecy* of `t` in `P = C[let x = t in Q]` with respect to
the equivalence `R`: the attacker cannot tell the protocol that uses `t` from the one that uses a
value it chose itself. -/
def StrongSecrecy (R : PreConfig S α Unit → PreConfig S α Unit → Prop) {c : S.Op}
    (hc : S.arity c = 0) (C : Ctx S α Unit) (Q : Proc S α Unit) {τ : S.Srt}
    (t : Val S α Unit τ) (x x' : α τ) : Prop :=
  R (configOf (C.fill (.input (fun _ => constTerm hc rfl) x Q)))
    (configOf (C.fill (.input (fun _ => constTerm hc rfl) x' (Q.substVar x t))))

end Properties

end Specification
