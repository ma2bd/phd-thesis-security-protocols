import Specification.Bounds
import Specification.Reductions

/-!
# Proposition 3.21: satisfiability encodes 3-SAT

The last result of §3.5.2: over the *empty* theory, with an untyped signature containing one
binary public symbol `#` and one private constant `k`, satisfiability of intruder constraint
systems is NP-hard, because 3-SAT reduces to it.

The encoding is the thesis': `c₀ = #(k,k)` and `c₁ = #(c₀,k)` are the two truth values, which
the frame publishes; `kᵢ` is a private tag for the `i`-th clause; and the frame publishes,
for each clause, three messages
```
  #(kᵢ, x_{j_{i1}}),  #(#(kᵢ, s_{i1}), x_{j_{i2}}),  #(#(#(kᵢ, s_{i1}), s_{i2}), x_{j_{i3}})
```
where the `xⱼ` are the propositional variables, each constrained to be deducible *before* the
frame publishes anything else — so its only possible values are the terms the attacker can build
out of `c₀` and `c₁`. The constraint to satisfy is that `#(#(#(kᵢ, s_{i1}), s_{i2}), s_{i3})` be
deducible, and the point of the gadget is that this happens exactly when one of the three
literals of the clause is satisfied: to reach the tag `kᵢ`, which is not deducible, the attacker
must use one of the three published messages, and the `k`-th one serves only if `x_{j_{ik}}` has
taken the value `s_{ik}`.

The thesis states the correspondence solution by solution; what is proved here is the
satisfiability statement it is used for, which is what a reduction needs.
-/

namespace Specification

open Preliminaires

/-! ## The empty theory -/

section Empty

variable {S : Signature} {α : S.Srt → Type}

/-- The empty theory rewrites nothing. -/
theorem not_step_empty {τ : S.Srt} {a b : Term S α τ} : ¬ Step (∅ : Rules S α) a b := by
  intro h
  induction h with
  | rule σ hr => exact absurd hr (Set.notMem_empty _)
  | congr i h hj ih => exact ih

/-- So `=ᴱ` is syntactic equality. -/
theorem conv_empty_iff {τ : S.Srt} {a b : Term S α τ} :
    Conv (∅ : Rules S α) a b ↔ a = b := by
  constructor
  · intro h
    induction h with
    | rel a b hab => exact absurd hab not_step_empty
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ihab ihbc => exact ihab.trans ihbc
  · rintro rfl
    exact .refl _

end Empty

namespace ThreeSat

/-! ## The signature -/

/-- The symbols: one binary symbol `#`, and the private constants `k p` (the encoding uses
`k 0`; the others are there because `Kinds` asks for infinitely many names). -/
inductive Op where
  | /-- The binary public symbol `#`. -/
    hash
  | /-- The `p`-th private constant. -/
    nm (p : ℕ)
  deriving DecidableEq

/-- The untyped signature of Proposition 3.21. It is reducible, so that the generic lemmas
about terms, systems and solutions apply to it without unfolding by hand. -/
@[reducible] def sig : Signature where
  Srt := Unit
  Op := Op
  arity := fun f => match f with | .hash => 2 | .nm _ => 0
  argSort := fun _ _ => ()
  resSort := fun _ => ()
  cst := fun _ => Op.nm 0
  cst_arity := fun _ => rfl
  cst_sort := fun _ => rfl

instance : Kinds sig where
  Pub := fun f => f = Op.hash
  Nm := fun f => f ≠ Op.hash
  nm_arity := by
    intro f hf
    cases f with
    | hash => exact absurd rfl hf
    | nm p => rfl
  nm_not_pub := fun _ hf hc => hf hc
  nm_infinite := by
    intro τ
    have hne : ∀ p : ℕ, (Op.nm p : sig.Op) ≠ Op.hash := fun p h => Op.noConfusion h
    have hsort : ∀ p : ℕ, sig.resSort (Op.nm p) = τ := fun _ => rfl
    refine Infinite.of_injective (fun p : ℕ => ⟨Op.nm p, hne p, hsort p⟩) ?_
    intro p q hpq
    exact Op.nm.inj (congrArg Subtype.val hpq)

/-- The variables: the parameters the frame uses, the propositional variables, and one witness
per clause. -/
inductive Var where
  | /-- The parameter publishing `c₀`. -/
    w0
  | /-- The parameter publishing `c₁`. -/
    w1
  | /-- The parameter publishing the `k`-th message of clause `i`. -/
    wc (i k : ℕ)
  | /-- The `i`-th propositional variable. -/
    x (i : ℕ)
  | /-- The witness of clause `i`. -/
    y (i : ℕ)
  deriving DecidableEq

/-- The variables, as a family over the single sort. -/
abbrev vars : sig.Srt → Type := fun _ => Var

/-- A term of the signature. -/
abbrev Tm : Type := Term sig vars ()

/-- A value: the systems here are simple, so every value is a constant function. -/
abbrev val (t : Tm) : Val sig vars Unit () := fun _ => t

instance : DecidableEq (Sigma vars) := fun p q =>
  decidable_of_iff (p.2 = q.2) (by
    constructor
    · intro h
      obtain ⟨⟨⟩, a⟩ := p
      obtain ⟨⟨⟩, b⟩ := q
      exact congrArg _ h
    · intro h
      rw [h])

theorem sigma_snd_inj {a b : Var} (h : (⟨(), a⟩ : Sigma vars) = ⟨(), b⟩) : a = b := by
  simpa using h

/-! ## `#` and the tower of private constants -/

/-- The arguments of `#`. -/
def args (a b : Tm) : (i : Fin (sig.arity Op.hash)) → Term sig vars (sig.argSort Op.hash i) :=
  fun i => if i.val = 0 then a else b

/-- `#(a, b)`. -/
def hsh (a b : Tm) : Tm := .app Op.hash rfl (args a b)

/-- The private constant `k`. -/
def kst : Tm := constTerm (f := Op.nm 0) rfl rfl

/-- The head symbol of a term, which tells `#` from a constant. -/
def head : Tm → Option Op
  | .var _ => none
  | .app f _ _ => some f

/-- The first argument of a `#`. -/
def fstArg : Tm → Option Tm
  | .app Op.hash _ ts => some (ts ⟨0, Nat.zero_lt_two⟩)
  | _ => none

/-- The second argument of a `#`. -/
def sndArg : Tm → Option Tm
  | .app Op.hash _ ts => some (ts ⟨1, Nat.one_lt_two⟩)
  | _ => none

@[simp] theorem head_hsh (a b : Tm) : head (hsh a b) = some Op.hash := rfl

@[simp] theorem head_kst : head kst = some (Op.nm 0) := rfl

@[simp] theorem head_var (v : Var) : head (.var v) = none := rfl

@[simp] theorem fstArg_hsh (a b : Tm) : fstArg (hsh a b) = some a := rfl

@[simp] theorem sndArg_hsh (a b : Tm) : sndArg (hsh a b) = some b := rfl

/-- The tower `k`, `#(k,k)`, `#(#(k,k),k)`, …: all the closed terms the encoding uses are
members of it, which is what makes them pairwise distinct. -/
def tower : ℕ → Tm
  | 0 => kst
  | p + 1 => hsh (tower p) kst

@[simp] theorem hsh_inj {a b a' b' : Tm} : hsh a b = hsh a' b' ↔ a = a' ∧ b = b' := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg fstArg h, by simpa using congrArg sndArg h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem hsh_ne_kst {a b : Tm} : hsh a b ≠ kst := by
  intro h
  have h1 := congrArg head h
  simp at h1

@[simp] theorem tower_zero : tower 0 = kst := rfl

@[simp] theorem tower_succ (p : ℕ) : tower (p + 1) = hsh (tower p) kst := rfl

theorem tower_inj {p q : ℕ} (h : tower p = tower q) : p = q := by
  induction p generalizing q with
  | zero =>
    cases q with
    | zero => rfl
    | succ q => exact absurd h.symm hsh_ne_kst
  | succ p ih =>
    cases q with
    | zero => exact absurd h hsh_ne_kst
    | succ q =>
      rw [tower_succ, tower_succ, hsh_inj] at h
      exact congrArg _ (ih h.1)

@[simp] theorem tower_eq_iff {p q : ℕ} : tower p = tower q ↔ p = q :=
  ⟨tower_inj, fun h => h ▸ rfl⟩

theorem tower_ne {p q : ℕ} (h : p ≠ q) : tower p ≠ tower q := fun hc => h (tower_inj hc)

/-- `c₀`: the truth value *false*. -/
abbrev c0 : Tm := tower 1

/-- `c₁`: the truth value *true*. -/
abbrev c1 : Tm := tower 2

/-- The truth value a sign denotes. -/
def sgn (b : Bool) : Tm := if b then c1 else c0

/-- The private tag of clause `i`. -/
abbrev tag (i : ℕ) : Tm := tower (i + 3)

@[simp] theorem sgn_false : sgn false = tower 1 := rfl

@[simp] theorem sgn_true : sgn true = tower 2 := rfl

theorem sgn_inj {b b' : Bool} (h : sgn b = sgn b') : b = b' := by
  cases b <;> cases b' <;> first
    | rfl
    | (rw [sgn_false, sgn_true, tower_eq_iff] at h; exact absurd h (by omega))

theorem sgn_ne_kst (b : Bool) : sgn b ≠ kst := by
  cases b
  · change tower 1 ≠ tower 0
    exact tower_ne (by omega)
  · change tower 2 ≠ tower 0
    exact tower_ne (by omega)

theorem kst_ne_sgn (b : Bool) : kst ≠ sgn b := fun h => sgn_ne_kst b h.symm

theorem tag_ne_sgn (i : ℕ) (b : Bool) : tag i ≠ sgn b := by
  cases b
  · change tower (i + 3) ≠ tower 1
    exact tower_ne (by omega)
  · change tower (i + 3) ≠ tower 2
    exact tower_ne (by omega)

theorem tag_ne_kst (i : ℕ) : tag i ≠ kst := by
  change tower (i + 3) ≠ tower 0
  exact tower_ne (by omega)

/-! ## Variables of the closed terms -/

@[simp] theorem varFinset_hsh (a b : Tm) :
    (hsh a b).varFinset = a.varFinset ∪ b.varFinset := by
  rw [hsh, Term.varFinset_app]
  ext q
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨i, hi⟩
    rw [args] at hi
    by_cases h0 : i.val = 0
    · rw [ite_eq_left h0] at hi
      exact Or.inl hi
    · rw [ite_eq_right h0] at hi
      exact Or.inr hi
  · rintro (hq | hq)
    · refine ⟨⟨0, Nat.zero_lt_two⟩, ?_⟩
      rw [args]
      simpa using hq
    · refine ⟨⟨1, Nat.one_lt_two⟩, ?_⟩
      rw [args]
      simpa using hq

@[simp] theorem varFinset_kst : (kst : Tm).varFinset = ∅ := varFinset_constTerm _ _

@[simp] theorem varFinset_tower (p : ℕ) : (tower p : Tm).varFinset = ∅ := by
  induction p with
  | zero => exact varFinset_kst
  | succ p ih => simp [ih]

@[simp] theorem varFinset_sgn (b : Bool) : (sgn b).varFinset = ∅ := by
  cases b <;> exact varFinset_tower _

/-- Values of this signature have one component, so their variables are the term's. -/
@[simp] theorem vars_val (t : Tm) : Val.vars (val t) = ↑t.varFinset := by
  change (⋃ _ : Unit, (↑t.varFinset : Set (Sigma vars))) = ↑t.varFinset
  exact Set.iUnion_const _

/-! ## The instance, and the system it becomes -/

/-- A clause of a 3-SAT instance: three literals, each a propositional variable with a sign. -/
structure Clause where
  /-- The variable of the first literal. -/
  j₁ : ℕ
  /-- Its sign. -/
  s₁ : Bool
  /-- The variable of the second literal. -/
  j₂ : ℕ
  /-- Its sign. -/
  s₂ : Bool
  /-- The variable of the third literal. -/
  j₃ : ℕ
  /-- Its sign. -/
  s₃ : Bool

/-- **3-SAT**: a valuation satisfying each of the `m` first clauses. -/
def Sat3 (cls : ℕ → Clause) (m : ℕ) : Prop :=
  ∃ v : ℕ → Bool, ∀ i < m,
    v (cls i).j₁ = (cls i).s₁ ∨ v (cls i).j₂ = (cls i).s₂ ∨ v (cls i).j₃ = (cls i).s₃

section Encoding

variable (cls : ℕ → Clause)

/-- The propositional variable of the `l`-th literal of clause `i` (`l < 3`). -/
def lit (i l : ℕ) : ℕ :=
  if l = 0 then (cls i).j₁ else if l = 1 then (cls i).j₂ else (cls i).j₃

/-- Its sign. -/
def sgnl (i l : ℕ) : Bool :=
  if l = 0 then (cls i).s₁ else if l = 1 then (cls i).s₂ else (cls i).s₃

/-- The chain of clause `i`: its private tag, then one sign per literal. Its last link is what
the clause demands the attacker build. -/
def chain (i : ℕ) : ℕ → Tm
  | 0 => tag i
  | l + 1 => hsh (chain i l) (sgn (sgnl cls i l))

/-- What clause `i` demands the attacker build. -/
abbrev target (i : ℕ) : Tm := chain cls i 3

/-- The `l`-th message the frame publishes for clause `i`: the `l`-th link of the chain, ended
by the propositional variable of the `l`-th literal. -/
def msg (i l : ℕ) : Tm := hsh (chain cls i l) (.var (Var.x (lit cls i l)))

@[simp] theorem chain_zero (i : ℕ) : chain cls i 0 = tag i := rfl

@[simp] theorem chain_succ (i l : ℕ) :
    chain cls i (l + 1) = hsh (chain cls i l) (sgn (sgnl cls i l)) := rfl

@[simp] theorem varFinset_chain (i l : ℕ) : (chain cls i l).varFinset = ∅ := by
  induction l with
  | zero => simp
  | succ l ih => simp [ih]

@[simp] theorem varFinset_msg (i l : ℕ) :
    (msg cls i l).varFinset = {⟨(), Var.x (lit cls i l)⟩} := by simp [msg]

/-- A `ded` item of this signature: the sort has to be given, every variable having all of
them. -/
abbrev dedV (v : Var) : Item sig vars Unit := Item.ded (τ := ()) v

/-- The frame publishes the two truth values. -/
def base : CSystem sig vars Unit :=
  [] ++ [Item.pub Var.w0 (val c0)] ++ [Item.pub Var.w1 (val c1)]

/-- Then the `p` first propositional variables are asked for, each to be built out of the two
truth values alone — which is the thesis' arity condition on `Xⱼ`. -/
def xPart : ℕ → CSystem sig vars Unit
  | 0 => base
  | p + 1 => xPart p ++ [dedV (Var.x p)]

/-- Then the gadgets of the `p` first clauses are published. -/
def framePart (n : ℕ) : ℕ → CSystem sig vars Unit
  | 0 => xPart n
  | p + 1 => framePart n p ++ [Item.pub (Var.wc p 0) (val (msg cls p 0))]
      ++ [Item.pub (Var.wc p 1) (val (msg cls p 1))]
      ++ [Item.pub (Var.wc p 2) (val (msg cls p 2))]

/-- Then each of the `p` first clauses demands the last link of its chain. -/
def sysUpto (n m : ℕ) : ℕ → CSystem sig vars Unit
  | 0 => framePart cls n m
  | p + 1 => sysUpto n m p ++ [dedV (Var.y p)]
      ++ [Item.eq (val (.var (Var.y p))) (val (target cls p))]

/-- **The system a 3-SAT instance becomes**: `n` propositional variables, `m` clauses. -/
def sys (n m : ℕ) : CSystem sig vars Unit := sysUpto cls n m m

theorem exists_append_xPart (n : ℕ) : ∀ p : ℕ, ∃ Δ, framePart cls n p = xPart n ++ Δ
  | 0 => ⟨[], by rw [framePart, List.append_nil]⟩
  | p + 1 => by
    obtain ⟨Δ, hΔ⟩ := exists_append_xPart n p
    refine ⟨Δ ++ [Item.pub (Var.wc p 0) (val (msg cls p 0))]
      ++ [Item.pub (Var.wc p 1) (val (msg cls p 1))]
      ++ [Item.pub (Var.wc p 2) (val (msg cls p 2))], ?_⟩
    rw [framePart, hΔ]
    simp only [List.append_assoc]

theorem exists_append_framePart (n m : ℕ) :
    ∀ p : ℕ, ∃ Δ, sysUpto cls n m p = framePart cls n m ++ Δ
  | 0 => ⟨[], by rw [sysUpto, List.append_nil]⟩
  | p + 1 => by
    obtain ⟨Δ, hΔ⟩ := exists_append_framePart n m p
    refine ⟨Δ ++ [dedV (Var.y p)]
      ++ [Item.eq (val (.var (Var.y p))) (val (target cls p))], ?_⟩
    rw [sysUpto, hΔ]
    simp only [List.append_assoc]

/-! ## What the system binds, publishes and asks for -/

/-- The value the two truth values take is closed, so instantiating changes nothing. -/
theorem closed_val_of_varFinset {t : Tm} (h : t.varFinset = ∅) : Val.Closed (val t) :=
  fun _ => h

@[simp] theorem isubst_val_closed {ρ : ∀ τ : sig.Srt, vars τ → Val sig vars Unit τ} {t : Tm}
    (h : t.varFinset = ∅) : Val.isubst ρ (val t) = val t :=
  Val.isubst_closed (closed_val_of_varFinset h)

theorem mem_csBound_base {v : Var} :
    (⟨(), v⟩ : Sigma vars) ∈ csBound base ↔ v = Var.w0 ∨ v = Var.w1 := by
  simp [base, csBound, Item.bound]

theorem mem_csBound_xPart {n : ℕ} {v : Var} :
    (⟨(), v⟩ : Sigma vars) ∈ csBound (xPart n) ↔
      v = Var.w0 ∨ v = Var.w1 ∨ ∃ i, i < n ∧ v = Var.x i := by
  induction n with
  | zero =>
    rw [xPart, mem_csBound_base]
    constructor
    · exact fun h => h.imp id Or.inl
    · rintro (h | h | ⟨i, hi, -⟩)
      · exact Or.inl h
      · exact Or.inr h
      · omega
  | succ n ih =>
    rw [xPart, csBound_append, csBound_ded]
    simp only [Set.mem_union, Set.mem_singleton_iff, ih, Sigma.mk.injEq, heq_eq_eq, true_and]
    constructor
    · rintro ((h | h | ⟨i, hi, rfl⟩) | rfl)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨i, by omega, rfl⟩)
      · exact Or.inr (Or.inr ⟨n, by omega, rfl⟩)
    · rintro (h | h | ⟨i, hi, rfl⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
        · exact Or.inl (Or.inr (Or.inr ⟨i, hi', rfl⟩))
        · exact Or.inr rfl

theorem mem_csBound_framePart {n : ℕ} {v : Var} :
    ∀ {p : ℕ}, (⟨(), v⟩ : Sigma vars) ∈ csBound (framePart cls n p) ↔
      (v = Var.w0 ∨ v = Var.w1 ∨ ∃ i, i < n ∧ v = Var.x i) ∨
        ∃ i, i < p ∧ ∃ k, k < 3 ∧ v = Var.wc i k
  | 0 => by
    rw [framePart, mem_csBound_xPart]
    constructor
    · exact fun h => Or.inl h
    · rintro (h | ⟨i, hi, -⟩)
      · exact h
      · omega
  | p + 1 => by
    rw [framePart, csBound_append, csBound_append, csBound_append, csBound_pub, csBound_pub,
      csBound_pub]
    simp only [Set.mem_union, Set.mem_singleton_iff, mem_csBound_framePart, Sigma.mk.injEq,
      heq_eq_eq, true_and]
    constructor
    · rintro ((((h | ⟨i, hi, k, hk, rfl⟩) | rfl) | rfl) | rfl)
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, k, hk, rfl⟩
      · exact Or.inr ⟨p, by omega, 0, by omega, rfl⟩
      · exact Or.inr ⟨p, by omega, 1, by omega, rfl⟩
      · exact Or.inr ⟨p, by omega, 2, by omega, rfl⟩
    · rintro (h | ⟨i, hi, k, hk, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, hi', k, hk, rfl⟩)))
        · rcases k with _ | _ | _ | k
          · exact Or.inl (Or.inl (Or.inr rfl))
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr rfl
          · omega

theorem mem_csBound_sysUpto {n m : ℕ} {v : Var} :
    ∀ {p : ℕ}, (⟨(), v⟩ : Sigma vars) ∈ csBound (sysUpto cls n m p) ↔
      ((v = Var.w0 ∨ v = Var.w1 ∨ ∃ i, i < n ∧ v = Var.x i) ∨
        ∃ i, i < m ∧ ∃ k, k < 3 ∧ v = Var.wc i k) ∨ ∃ i, i < p ∧ v = Var.y i
  | 0 => by
    rw [sysUpto, mem_csBound_framePart]
    constructor
    · exact fun h => Or.inl h
    · rintro (h | ⟨i, hi, -⟩)
      · exact h
      · omega
  | p + 1 => by
    rw [sysUpto, csBound_append, csBound_append, csBound_ded, csBound_eq]
    simp only [Set.mem_union, Set.mem_singleton_iff, mem_csBound_sysUpto, Sigma.mk.injEq,
      heq_eq_eq, true_and, Set.mem_empty_iff_false, or_false]
    constructor
    · rintro ((h | ⟨i, hi, rfl⟩) | rfl)
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, rfl⟩
      · exact Or.inr ⟨p, by omega, rfl⟩
    · rintro (h | ⟨i, hi, rfl⟩)
      · exact Or.inl (Or.inl h)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
        · exact Or.inl (Or.inr ⟨i, hi', rfl⟩)
        · exact Or.inr rfl

/-! ### The variables a solution must give a recipe for -/

theorem mem_csDed_xPart {n i : ℕ} (hi : i < n) :
    (⟨(), Var.x i⟩ : Sigma vars) ∈ csDed (xPart n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [xPart, csDed_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · exact Or.inl (ih hi')
    · exact Or.inr (by simp)

theorem mem_csDed_framePart {n p i : ℕ} (hi : i < n) :
    (⟨(), Var.x i⟩ : Sigma vars) ∈ csDed (framePart cls n p) := by
  obtain ⟨Δ, hΔ⟩ := exists_append_xPart cls n p
  rw [hΔ, csDed_append]
  exact Or.inl (mem_csDed_xPart hi)

theorem mem_csDed_sysUpto_x {n m p i : ℕ} (hi : i < n) :
    (⟨(), Var.x i⟩ : Sigma vars) ∈ csDed (sysUpto cls n m p) := by
  obtain ⟨Δ, hΔ⟩ := exists_append_framePart cls n m p
  rw [hΔ, csDed_append]
  exact Or.inl (mem_csDed_framePart cls hi)

theorem mem_csDed_sysUpto_y {n m : ℕ} :
    ∀ {p i : ℕ}, i < p → (⟨(), Var.y i⟩ : Sigma vars) ∈ csDed (sysUpto cls n m p)
  | 0, i, hi => absurd hi (by omega)
  | p + 1, i, hi => by
    rw [sysUpto, csDed_append, csDed_append, csDed_ded, csDed_eq]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · exact Or.inl (Or.inl (mem_csDed_sysUpto_y hi'))
    · exact Or.inl (Or.inr (by simp))

/-! ### The parameters the frame publishes -/

theorem mem_csPars_base_w0 : (⟨(), Var.w0⟩ : Sigma vars) ∈ csPars base := by
  simp [base, csPars, Item.par]

theorem mem_csPars_base_w1 : (⟨(), Var.w1⟩ : Sigma vars) ∈ csPars base := by
  simp [base, csPars, Item.par]

theorem mem_csPars_xPart_of_base {n : ℕ} {p : Sigma vars} (h : p ∈ csPars base) :
    p ∈ csPars (xPart n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [xPart, csPars_append, csPars_ded]
    exact Or.inl ih

theorem mem_csPars_framePart_of_xPart {n p : ℕ} {q : Sigma vars} (h : q ∈ csPars (xPart n)) :
    q ∈ csPars (framePart cls n p) := by
  obtain ⟨Δ, hΔ⟩ := exists_append_xPart cls n p
  rw [hΔ, csPars_append]
  exact Or.inl h

theorem mem_csPars_framePart_wc {n : ℕ} :
    ∀ {p i k : ℕ}, i < p → k < 3 →
      (⟨(), Var.wc i k⟩ : Sigma vars) ∈ csPars (framePart cls n p)
  | 0, i, k, hi, _ => absurd hi (by omega)
  | p + 1, i, k, hi, hk => by
    rw [framePart, csPars_append, csPars_append, csPars_append, csPars_pub, csPars_pub,
      csPars_pub]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · exact Or.inl (Or.inl (Or.inl (mem_csPars_framePart_wc hi' hk)))
    · rcases k with _ | _ | _ | k
      · exact Or.inl (Or.inl (Or.inr rfl))
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl
      · omega

theorem mem_csPars_sysUpto_of_framePart {n m p : ℕ} {q : Sigma vars}
    (h : q ∈ csPars (framePart cls n m)) : q ∈ csPars (sysUpto cls n m p) := by
  obtain ⟨Δ, hΔ⟩ := exists_append_framePart cls n m p
  rw [hΔ, csPars_append]
  exact Or.inl h

/-! ## The system is well formed -/

/-- The instance mentions only the `n` propositional variables the system declares. -/
def Bounded (cls : ℕ → Clause) (n m : ℕ) : Prop := ∀ i < m, ∀ l < 3, lit cls i l < n

theorem sysWF_base : SysWF (base : CSystem sig vars Unit) := by
  rw [base]
  refine (SysWF.nil.snoc (fun q hq => ?_) ?_).snoc (fun q hq => ?_) ?_
  · simp
  · simp [Item.varSet]
  · simp only [Item.bound, Option.some.injEq] at hq
    subst hq
    simp [csBound, Item.bound]
  · simp [Item.varSet]

theorem sysWF_xPart (n : ℕ) : SysWF (xPart n : CSystem sig vars Unit) := by
  induction n with
  | zero => rw [xPart]; exact sysWF_base
  | succ n ih =>
    rw [xPart]
    refine ih.snoc (fun q hq => ?_) ?_
    · simp only [Item.bound, Option.some.injEq] at hq
      subst hq
      rw [mem_csBound_xPart]
      rintro (h | h | ⟨i, hi, h⟩)
      · exact absurd h (by simp)
      · exact absurd h (by simp)
      · exact absurd (Var.x.inj h) (by omega)
    · simp [Item.varSet]

theorem sysWF_framePart {n m : ℕ} (hb : Bounded cls n m) :
    ∀ {p : ℕ}, p ≤ m → SysWF (framePart cls n p)
  | 0, _ => by rw [framePart]; exact sysWF_xPart n
  | p + 1, hp => by
    have hprev : SysWF (framePart cls n p) := sysWF_framePart hb (by omega)
    have hjs := hb p (by omega)
    rw [framePart]
    refine ((hprev.snoc (fun q hq => ?_) ?_).snoc (fun q hq => ?_) ?_).snoc (fun q hq => ?_) ?_
    · simp only [Item.bound, Option.some.injEq] at hq
      subst hq
      rw [mem_csBound_framePart]
      rintro ((h | h | ⟨i, hi, h⟩) | ⟨i, hi, k, hk, h⟩)
      · exact absurd h (by simp)
      · exact absurd h (by simp)
      · exact absurd h (by simp)
      · obtain ⟨rfl, -⟩ := Var.wc.inj h
        omega
    · rw [Item.varSet, vars_val, varFinset_msg, Finset.coe_singleton]
      intro q hq
      rw [Set.mem_singleton_iff] at hq
      subst hq
      exact mem_csDed_framePart cls (hjs 0 (by omega))
    · simp only [Item.bound, Option.some.injEq] at hq
      subst hq
      rw [csBound_append, csBound_pub]
      rintro (h | h)
      · rw [mem_csBound_framePart] at h
        rcases h with (h | h | ⟨i, hi, h⟩) | ⟨i, hi, k, hk, h⟩
        · exact absurd h (by simp)
        · exact absurd h (by simp)
        · exact absurd h (by simp)
        · obtain ⟨rfl, -⟩ := Var.wc.inj h
          omega
      · rw [Set.mem_singleton_iff, Sigma.mk.injEq] at h
        exact absurd h.2 (by simp)
    · rw [Item.varSet, vars_val, varFinset_msg, Finset.coe_singleton]
      intro q hq
      rw [Set.mem_singleton_iff] at hq
      subst hq
      rw [csDed_append]
      exact Or.inl (mem_csDed_framePart cls (hjs 1 (by omega)))
    · simp only [Item.bound, Option.some.injEq] at hq
      subst hq
      rw [csBound_append, csBound_append, csBound_pub, csBound_pub]
      rintro ((h | h) | h)
      · rw [mem_csBound_framePart] at h
        rcases h with (h | h | ⟨i, hi, h⟩) | ⟨i, hi, k, hk, h⟩
        · exact absurd h (by simp)
        · exact absurd h (by simp)
        · exact absurd h (by simp)
        · obtain ⟨rfl, -⟩ := Var.wc.inj h
          omega
      · rw [Set.mem_singleton_iff, Sigma.mk.injEq] at h
        exact absurd h.2 (by simp)
      · rw [Set.mem_singleton_iff, Sigma.mk.injEq] at h
        exact absurd h.2 (by simp)
    · rw [Item.varSet, vars_val, varFinset_msg, Finset.coe_singleton]
      intro q hq
      rw [Set.mem_singleton_iff] at hq
      subst hq
      rw [csDed_append, csDed_append]
      exact Or.inl (Or.inl (mem_csDed_framePart cls (hjs 2 (by omega))))

theorem sysWF_sysUpto {n m : ℕ} (hb : Bounded cls n m) :
    ∀ {p : ℕ}, p ≤ m → SysWF (sysUpto cls n m p)
  | 0, _ => by rw [sysUpto]; exact sysWF_framePart cls hb le_rfl
  | p + 1, hp => by
    have hprev : SysWF (sysUpto cls n m p) := sysWF_sysUpto hb (by omega)
    rw [sysUpto]
    refine (hprev.snoc (fun q hq => ?_) ?_).snoc (fun q hq => ?_) ?_
    · simp only [Item.bound, Option.some.injEq] at hq
      subst hq
      rw [mem_csBound_sysUpto]
      rintro (((h | h | ⟨i, hi, h⟩) | ⟨i, hi, k, hk, h⟩) | ⟨i, hi, h⟩)
      · exact absurd h (by simp)
      · exact absurd h (by simp)
      · exact absurd h (by simp)
      · exact absurd h (by simp)
      · exact absurd (Var.y.inj h) (by omega)
    · simp [Item.varSet]
    · simp [Item.bound] at hq
    · rw [Item.varSet]
      intro q hq
      rcases hq with hq | hq
      · rw [vars_val, Term.varFinset_var, Finset.coe_singleton, Set.mem_singleton_iff] at hq
        subst hq
        rw [csDed_append, csDed_ded]
        exact Or.inr rfl
      · rw [vars_val, varFinset_chain] at hq
        simp at hq

/-- **The system a 3-SAT instance becomes is well formed.** -/
theorem sysWF_sys {n m : ℕ} (hb : Bounded cls n m) : SysWF (sys cls n m) :=
  sysWF_sysUpto cls hb le_rfl

/-! ## What the attacker can build -/

/-- Substitution goes through `#`. -/
@[simp] theorem subst_hsh (σ : Subst sig vars vars) (a b : Tm) :
    (hsh a b).subst σ = hsh (a.subst σ) (b.subst σ) := by
  rw [hsh, hsh, Term.subst_app]
  refine congrArg _ (funext fun i => ?_)
  rw [args, args]
  by_cases h0 : i.val = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_right h0]

/-- The two arguments of a `#` read off a function on its indices. -/
theorem eq_args (g : (i : Fin (sig.arity Op.hash)) → Tm) :
    g = args (g ⟨0, Nat.zero_lt_two⟩) (g ⟨1, Nat.one_lt_two⟩) := by
  funext i
  have hlt : i.val < 2 := i.isLt
  rw [args]
  by_cases h0 : i.val = 0
  · rw [ite_eq_left h0]
    exact congrArg g (Fin.ext h0)
  · rw [ite_eq_right h0]
    have h1 : i.val = (⟨1, Nat.one_lt_two⟩ : Fin (sig.arity Op.hash)).val := by
      change i.val = 1
      omega
    exact congrArg g (Fin.ext h1)

/-- The first-order substitution a solution induces on terms: there is one component. -/
def tsubst (ρ : ∀ τ : sig.Srt, vars τ → Val sig vars Unit τ) : Subst sig vars vars :=
  fun υ y => ρ υ y ()

@[simp] theorem isubst_val (ρ : ∀ τ : sig.Srt, vars τ → Val sig vars Unit τ) (t : Tm) :
    Val.isubst ρ (val t) = val (t.subst (tsubst ρ)) := rfl

/-- Every value of this signature is the value of its only component. -/
theorem val_eta (u : Val sig vars Unit ()) : u = val (u ()) := funext fun i => by cases i; rfl

section Analysis

variable (cls : ℕ → Clause) {n m : ℕ}
  {ρ : ∀ τ : sig.Srt, vars τ → Val sig vars Unit τ}

/-- The value the `j`-th propositional variable takes. -/
def xv (ρ : ∀ τ : sig.Srt, vars τ → Val sig vars Unit τ) (j : ℕ) : Tm := ρ () (Var.x j) ()

@[simp] theorem subst_chain (σ : Subst sig vars vars) (i l : ℕ) :
    (chain cls i l).subst σ = chain cls i l :=
  subst_eq_self_of_varFinset_empty (varFinset_chain cls i l) σ

@[simp] theorem subst_msg (i l : ℕ) :
    (msg cls i l).subst (tsubst ρ) = hsh (chain cls i l) (xv ρ (lit cls i l)) := by
  rw [msg, subst_hsh, subst_chain, Term.subst_var]
  rfl

/-! ### The frame, item by item -/

theorem mem_base_w0 : Item.pub Var.w0 (val c0) ∈ (base : CSystem sig vars Unit) := by
  rw [base]; simp

theorem mem_base_w1 : Item.pub Var.w1 (val c1) ∈ (base : CSystem sig vars Unit) := by
  rw [base]; simp

theorem mem_xPart_of_base {n : ℕ} {it : Item sig vars Unit} (h : it ∈ base) : it ∈ xPart n := by
  induction n with
  | zero => rw [xPart]; exact h
  | succ n ih => rw [xPart]; exact List.mem_append.mpr (Or.inl ih)

theorem mem_framePart_of_xPart {n p : ℕ} {it : Item sig vars Unit} (h : it ∈ xPart n) :
    it ∈ framePart cls n p := by
  obtain ⟨Δ, hΔ⟩ := exists_append_xPart cls n p
  rw [hΔ]
  exact List.mem_append.mpr (Or.inl h)

theorem mem_sysUpto_of_framePart {n m p : ℕ} {it : Item sig vars Unit}
    (h : it ∈ framePart cls n m) : it ∈ sysUpto cls n m p := by
  obtain ⟨Δ, hΔ⟩ := exists_append_framePart cls n m p
  rw [hΔ]
  exact List.mem_append.mpr (Or.inl h)

theorem mem_framePart_msg {n : ℕ} :
    ∀ {p i l : ℕ}, i < p → l < 3 →
      Item.pub (Var.wc i l) (val (msg cls i l)) ∈ framePart cls n p
  | 0, i, l, hi, _ => absurd hi (by omega)
  | p + 1, i, l, hi, hl => by
    rw [framePart]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
        (List.mem_append.mpr (Or.inl (mem_framePart_msg hi' hl))))))
    · rcases l with _ | _ | _ | l
      · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
          (List.mem_append.mpr (Or.inr (by simp))))))
      · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (by simp))))
      · exact List.mem_append.mpr (Or.inr (by simp))
      · omega

/-- The two truth values are published. -/
theorem mem_frameKnows_c0 : (⟨(), val c0⟩ : Know sig vars Unit) ∈ frameKnows ρ (sys cls n m) :=
  ⟨(), Var.w0, val c0, mem_sysUpto_of_framePart cls (mem_framePart_of_xPart cls
    (mem_xPart_of_base mem_base_w0)), by rw [isubst_val_closed (by simp)]⟩

theorem mem_frameKnows_c1 : (⟨(), val c1⟩ : Know sig vars Unit) ∈ frameKnows ρ (sys cls n m) :=
  ⟨(), Var.w1, val c1, mem_sysUpto_of_framePart cls (mem_framePart_of_xPart cls
    (mem_xPart_of_base mem_base_w1)), by rw [isubst_val_closed (by simp)]⟩

/-- So is each message of each clause, with its propositional variable instantiated. -/
theorem mem_frameKnows_msg {i l : ℕ} (hi : i < m) (hl : l < 3) :
    (⟨(), val (hsh (chain cls i l) (xv ρ (lit cls i l)))⟩ : Know sig vars Unit)
      ∈ frameKnows ρ (sys cls n m) :=
  ⟨(), Var.wc i l, val (msg cls i l),
    mem_sysUpto_of_framePart cls (mem_framePart_msg cls hi hl), by rw [isubst_val, subst_msg]⟩

/-- And nothing else is. -/
theorem mem_frameKnows_xPart {n : ℕ} {k : Know sig vars Unit}
    (h : k ∈ frameKnows ρ (xPart n)) : k = ⟨(), val c0⟩ ∨ k = ⟨(), val c1⟩ := by
  induction n with
  | zero =>
    rw [xPart, base, frameKnows_append_pub, frameKnows_append_pub, frameKnows_nil,
      isubst_val_closed (by simp), isubst_val_closed (by simp)] at h
    rcases h with rfl | h
    · exact Or.inr rfl
    · rcases h with rfl | h
      · exact Or.inl rfl
      · exact absurd h (by simp)
  | succ n ih =>
    rw [xPart, frameKnows_append_ded] at h
    exact ih h

theorem mem_frameKnows_framePart {n : ℕ} :
    ∀ {p : ℕ} {k : Know sig vars Unit}, k ∈ frameKnows ρ (framePart cls n p) →
      (k = ⟨(), val c0⟩ ∨ k = ⟨(), val c1⟩) ∨
        ∃ i < p, ∃ l < 3, k = ⟨(), val (hsh (chain cls i l) (xv ρ (lit cls i l)))⟩
  | 0, k, h => by
    rw [framePart] at h
    exact Or.inl (mem_frameKnows_xPart h)
  | p + 1, k, h => by
    rw [framePart, frameKnows_append_pub, frameKnows_append_pub, frameKnows_append_pub] at h
    rcases h with rfl | h
    · exact Or.inr ⟨p, by omega, 2, by omega, by rw [isubst_val, subst_msg]⟩
    · rcases h with rfl | h
      · exact Or.inr ⟨p, by omega, 1, by omega, by rw [isubst_val, subst_msg]⟩
      · rcases h with rfl | h
        · exact Or.inr ⟨p, by omega, 0, by omega, by rw [isubst_val, subst_msg]⟩
        · rcases mem_frameKnows_framePart h with h' | ⟨i, hi, l, hl, h'⟩
          · exact Or.inl h'
          · exact Or.inr ⟨i, by omega, l, hl, h'⟩

theorem mem_frameKnows_sysUpto {n m : ℕ} :
    ∀ {p : ℕ} {k : Know sig vars Unit}, k ∈ frameKnows ρ (sysUpto cls n m p) →
      (k = ⟨(), val c0⟩ ∨ k = ⟨(), val c1⟩) ∨
        ∃ i < m, ∃ l < 3, k = ⟨(), val (hsh (chain cls i l) (xv ρ (lit cls i l)))⟩
  | 0, k, h => by
    rw [sysUpto] at h
    exact mem_frameKnows_framePart cls h
  | p + 1, k, h => by
    rw [sysUpto, frameKnows_append_eq, frameKnows_append_ded] at h
    exact mem_frameKnows_sysUpto h

/-! ### Deduction from the frame -/

/-- The two arguments of a `#`, at the level of values. -/
def vargs (u v : Val sig vars Unit ()) :
    (i : Fin (sig.arity Op.hash)) → Val sig vars Unit (sig.argSort Op.hash i) :=
  fun i => if i.val = 0 then u else v

/-- The terms the attacker can build out of the frame of the encoded system. -/
def Deduc (cls : ℕ → Clause) (n m : ℕ)
    (ρ : ∀ τ : sig.Srt, vars τ → Val sig vars Unit τ) (t : Tm) : Prop :=
  Deducible (frameKnows ρ (sys cls n m)) (val t)

theorem deduc_c0 : Deduc cls n m ρ c0 := Deducible.known (mem_frameKnows_c0 cls)

theorem deduc_c1 : Deduc cls n m ρ c1 := Deducible.known (mem_frameKnows_c1 cls)

theorem deduc_sgn (b : Bool) : Deduc cls n m ρ (sgn b) := by
  cases b
  · exact deduc_c0 cls
  · exact deduc_c1 cls

theorem deduc_msg {i l : ℕ} (hi : i < m) (hl : l < 3) :
    Deduc cls n m ρ (hsh (chain cls i l) (xv ρ (lit cls i l))) :=
  Deducible.known (mem_frameKnows_msg cls hi hl)

/-- The attacker composes with `#`, the only public symbol. -/
theorem deduc_hsh {a b : Tm} (ha : Deduc cls n m ρ a) (hb : Deduc cls n m ρ b) :
    Deduc cls n m ρ (hsh a b) := by
  have key : (fun j : Unit =>
      (Term.app Op.hash rfl fun i => vargs (val a) (val b) i j : Tm)) = val (hsh a b) := by
    funext j
    rw [hsh]
    refine congrArg _ (funext fun i => ?_)
    rw [vargs, args]
    by_cases h0 : i.val = 0
    · rw [ite_eq_left h0, ite_eq_left h0]
    · rw [ite_eq_right h0, ite_eq_right h0]
  rw [Deduc, ← key]
  refine Deducible.app rfl rfl _ fun i => ?_
  rw [vargs]
  by_cases h0 : i.val = 0
  · rw [ite_eq_left h0]
    exact ha
  · rw [ite_eq_right h0]
    exact hb

/-- **What is deducible is deducible in one of two ways**: it is known, or it is a `#` of two
deducible values — the inversion of `Deducible` for this signature, where `#` is the only public
symbol. -/
theorem deducible_inv {D : Set (Know sig vars Unit)} {τ : sig.Srt} {u : Val sig vars Unit τ}
    (h : Deducible D u) :
    (⟨τ, u⟩ : Know sig vars Unit) ∈ D ∨
      ∃ a b : Val sig vars Unit (),
        u () = hsh (a ()) (b ()) ∧ Deducible D a ∧ Deducible D b := by
  induction h with
  | known hk => exact Or.inl hk
  | app hf hpub us hus ih =>
    obtain rfl : _ = Op.hash := hpub
    refine Or.inr ⟨us ⟨0, Nat.zero_lt_two⟩, us ⟨1, Nat.one_lt_two⟩, ?_, hus _, hus _⟩
    rw [hsh]
    exact congrArg _ (eq_args fun i => us i ())

/-- The same, read off the encoded system's frame. -/
theorem deduc_inv {t : Tm} (h : Deduc cls n m ρ t) :
    ((t = c0 ∨ t = c1) ∨ ∃ i < m, ∃ l < 3, t = hsh (chain cls i l) (xv ρ (lit cls i l))) ∨
      ∃ a b, t = hsh a b ∧ Deduc cls n m ρ a ∧ Deduc cls n m ρ b := by
  rcases deducible_inv h with hk | ⟨a, b, ht, ha, hb⟩
  · refine Or.inl ?_
    rcases mem_frameKnows_sysUpto cls hk with (hk' | hk') | ⟨i, hi, l, hl, hk'⟩
    · exact Or.inl (Or.inl (congrFun (by simpa using hk') ()))
    · exact Or.inl (Or.inr (congrFun (by simpa using hk') ()))
    · exact Or.inr ⟨i, hi, l, hl, congrFun (by simpa using hk') ()⟩
  · refine Or.inr ⟨a (), b (), ht, ?_, ?_⟩
    · rw [Deduc, ← val_eta]
      exact ha
    · rw [Deduc, ← val_eta]
      exact hb

theorem kst_eq_tower : (kst : Tm) = tower 0 := rfl

theorem tag_eq_hsh (i : ℕ) : (tag i : Tm) = hsh (tower (i + 2)) kst := rfl

/-- The private constant is out of reach: the frame publishes only `#`s. -/
theorem not_deduc_kst : ¬ Deduc cls n m ρ kst := by
  intro h
  rcases deduc_inv cls h with ((h' | h') | ⟨a, -, l, -, h'⟩) | ⟨u, v, h', -, -⟩
  · rw [kst_eq_tower] at h'
    exact absurd (tower_inj h') (by omega)
  · rw [kst_eq_tower] at h'
    exact absurd (tower_inj h') (by omega)
  · exact hsh_ne_kst h'.symm
  · exact hsh_ne_kst h'.symm

/-- So is the tag of a clause: reaching it would need the constant, and no published message
ends in it — that is where the hypothesis on the propositional variables is used. -/
theorem not_deduc_tag (hxk : ∀ i < m, ∀ l < 3, xv ρ (lit cls i l) ≠ kst) (i : ℕ) :
    ¬ Deduc cls n m ρ (tag i) := by
  intro h
  rcases deduc_inv cls h with ((h' | h') | ⟨a, ha, l, hl, h'⟩) | ⟨u, v, h', -, hv⟩
  · exact absurd (tower_inj h') (by omega)
  · exact absurd (tower_inj h') (by omega)
  · rw [tag_eq_hsh, hsh_inj] at h'
    exact hxk a ha l hl h'.2.symm
  · rw [tag_eq_hsh, hsh_inj] at h'
    obtain ⟨-, rfl⟩ := h'
    exact not_deduc_kst cls hv

theorem chain_ne_tower {i l p : ℕ} : chain cls i (l + 1) ≠ tower p := by
  intro h
  cases p with
  | zero => exact hsh_ne_kst h
  | succ p =>
    rw [chain_succ, tower_succ, hsh_inj] at h
    exact sgn_ne_kst _ h.2

theorem chain_inj {i i' l : ℕ} :
    ∀ {l' : ℕ}, chain cls i l = chain cls i' l' → i = i' ∧ l = l' := by
  induction l with
  | zero =>
    intro l' h
    cases l' with
    | zero =>
      have := tower_inj h
      exact ⟨by omega, rfl⟩
    | succ l' => exact absurd h.symm (chain_ne_tower cls)
  | succ l ih =>
    intro l' h
    cases l' with
    | zero => exact absurd h (chain_ne_tower cls)
    | succ l' =>
      rw [chain_succ, chain_succ, hsh_inj] at h
      obtain ⟨hi, hl⟩ := ih h.1
      exact ⟨hi, by omega⟩

/-- **The gadget.** The attacker reaches the `k`-th link of the chain of clause `i` exactly when
one of the first `k` literals of the clause is satisfied: the tag is out of reach, so each link
must come from the published message ending in the propositional variable of that literal. -/
theorem deduc_chain_iff (hxk : ∀ i < m, ∀ l < 3, xv ρ (lit cls i l) ≠ kst) {i : ℕ}
    (hi : i < m) :
    ∀ {k : ℕ}, k ≤ 3 →
      (Deduc cls n m ρ (chain cls i k) ↔ ∃ l < k, xv ρ (lit cls i l) = sgn (sgnl cls i l)) := by
  intro k
  induction k with
  | zero =>
    intro _
    constructor
    · intro h
      exact absurd h (not_deduc_tag cls hxk i)
    · rintro ⟨l, hl, -⟩
      omega
  | succ k ih =>
    intro hk
    constructor
    · intro h
      rcases deduc_inv cls h with ((h' | h') | ⟨a, ha, l, hl, h'⟩) | ⟨u, v, h', hu, -⟩
      · exact absurd h' (chain_ne_tower cls)
      · exact absurd h' (chain_ne_tower cls)
      · rw [chain_succ, hsh_inj] at h'
        obtain ⟨hia, hla⟩ := chain_inj cls h'.1
        subst hia
        subst hla
        exact ⟨k, by omega, h'.2.symm⟩
      · rw [chain_succ, hsh_inj] at h'
        obtain ⟨rfl, -⟩ := h'
        obtain ⟨l, hl, hval⟩ := (ih (by omega)).mp hu
        exact ⟨l, by omega, hval⟩
    · rintro ⟨l, hl, hval⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl' | rfl
      · rw [chain_succ]
        exact deduc_hsh cls ((ih (by omega)).mpr ⟨l, hl', hval⟩) (deduc_sgn cls _)
      · have h1 : Deduc cls n m ρ (hsh (chain cls i l) (xv ρ (lit cls i l))) :=
          deduc_msg cls hi (by omega)
        rw [hval] at h1
        exact h1

/-- Everything the attacker builds is a `#`, the frame publishing no constant. -/
theorem deduc_hsh_of {t : Tm} (h : Deduc cls n m ρ t) : ∃ a b, t = hsh a b := by
  rcases deduc_inv cls h with ((rfl | rfl) | ⟨i, -, l, -, rfl⟩) | ⟨a, b, rfl, -, -⟩
  · exact ⟨kst, kst, rfl⟩
  · exact ⟨c0, kst, rfl⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨a, b, rfl⟩

/-- In particular it is never the private constant. -/
theorem deduc_ne_kst {t : Tm} (h : Deduc cls n m ρ t) : t ≠ kst := by
  obtain ⟨a, b, rfl⟩ := deduc_hsh_of cls h
  exact hsh_ne_kst

theorem mem_sysUpto_eq {n m : ℕ} : ∀ {p i : ℕ}, i < p →
    Item.eq (val (.var (Var.y i))) (val (target cls i)) ∈ sysUpto cls n m p
  | 0, i, hi => absurd hi (by omega)
  | p + 1, i, hi => by
    rw [sysUpto]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (mem_sysUpto_eq hi'))))
    · exact List.mem_append.mpr (Or.inr (by simp))

end Analysis

/-! ## The reduction is complete -/

section Complete

variable (cls : ℕ → Clause) (v : ℕ → Bool) {n m : ℕ}

/-- The recipe giving a truth value: one of the two parameters the frame starts with. -/
def rcpSgn (b : Bool) : Tm := .var (if b then Var.w1 else Var.w0)

/-- The recipe building the `k`-th link of the chain of clause `i`, given that its `l`-th
literal is satisfied: the message ending in that literal, then one truth value per later
literal. -/
def rcpChain (i l : ℕ) : ℕ → Tm
  | 0 => .var (Var.wc i l)
  | k + 1 => if k = l then .var (Var.wc i l) else hsh (rcpChain i l k) (rcpSgn (sgnl cls i k))

/-- The literal a valuation satisfies in a clause, when it satisfies one. -/
def satIdx (i : ℕ) : ℕ :=
  if v (cls i).j₁ = (cls i).s₁ then 0 else if v (cls i).j₂ = (cls i).s₂ then 1 else 2

theorem satIdx_lt (i : ℕ) : satIdx cls v i < 3 := by
  rw [satIdx]
  by_cases h1 : v (cls i).j₁ = (cls i).s₁
  · rw [ite_eq_left h1]; omega
  · rw [ite_eq_right h1]
    by_cases h2 : v (cls i).j₂ = (cls i).s₂
    · rw [ite_eq_left h2]; omega
    · rw [ite_eq_right h2]; omega

theorem satIdx_spec {i : ℕ}
    (h : v (cls i).j₁ = (cls i).s₁ ∨ v (cls i).j₂ = (cls i).s₂ ∨ v (cls i).j₃ = (cls i).s₃) :
    v (lit cls i (satIdx cls v i)) = sgnl cls i (satIdx cls v i) := by
  rw [satIdx]
  by_cases h1 : v (cls i).j₁ = (cls i).s₁
  · rw [ite_eq_left h1]
    exact h1
  · rw [ite_eq_right h1]
    by_cases h2 : v (cls i).j₂ = (cls i).s₂
    · rw [ite_eq_left h2]
      exact h2
    · rw [ite_eq_right h2]
      rcases h with h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact h

/-- The solution a valuation gives: each propositional variable is built as its truth value,
each witness by the chain of its clause. -/
def sol : Subst sig vars vars := fun _ w =>
  match w with
  | Var.x j => rcpSgn (v j)
  | Var.y i => rcpChain cls i (satIdx cls v i) 3
  | _ => Term.var w

@[simp] theorem sol_x (j : ℕ) : sol cls v () (Var.x j) = rcpSgn (v j) := rfl

@[simp] theorem sol_y (i : ℕ) :
    sol cls v () (Var.y i) = rcpChain cls i (satIdx cls v i) 3 := rfl

/-! ### The values the parameters take -/

/-- The two truth values, wherever the frame is complete. -/
theorem fo_w0 {θ : Subst sig vars vars} {Γ : CSystem sig vars Unit} (hwf : SysWF Γ)
    (hmem : Item.pub Var.w0 (val c0) ∈ Γ) : fo θ Γ () Var.w0 = val c0 := by
  rw [hwf.fo_pub hmem, isubst_val_closed (by simp)]

theorem fo_w1 {θ : Subst sig vars vars} {Γ : CSystem sig vars Unit} (hwf : SysWF Γ)
    (hmem : Item.pub Var.w1 (val c1) ∈ Γ) : fo θ Γ () Var.w1 = val c1 := by
  rw [hwf.fo_pub hmem, isubst_val_closed (by simp)]

/-- And the message of a clause, with its propositional variable instantiated. -/
theorem fo_wc {θ : Subst sig vars vars} {Γ : CSystem sig vars Unit} (hwf : SysWF Γ) {i l : ℕ}
    (hmem : Item.pub (Var.wc i l) (val (msg cls i l)) ∈ Γ) :
    fo θ Γ () (Var.wc i l) = val (hsh (chain cls i l) (xv (fo θ Γ) (lit cls i l))) := by
  rw [hwf.fo_pub hmem, isubst_val, subst_msg]

/-! ### The values the propositional variables take -/

theorem fo_xPart_x : ∀ {p j : ℕ}, j < p →
    fo (sol cls v) (xPart p) () (Var.x j) = val (sgn (v j))
  | 0, j, hj => absurd hj (by omega)
  | p + 1, j, hj => by
    rw [xPart]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
    · rw [fo_append_of_not_mem (by
        rw [csBound_ded, Set.mem_singleton_iff]
        intro hc
        exact absurd (Var.x.inj (sigma_snd_inj hc)) (by omega))]
      exact fo_xPart_x hj'
    · rw [fo_append_ded, updSubst_self, sol_x, rcpSgn, dsubst_var]
      cases v j
      · exact fo_w0 (sysWF_xPart j) (mem_xPart_of_base mem_base_w0)
      · exact fo_w1 (sysWF_xPart j) (mem_xPart_of_base mem_base_w1)

/-- The value of a variable the gadgets do not bind does not change as they are published. -/
theorem fo_framePart_of_ne {θ : Subst sig vars vars} {w : Var} (hw : ∀ a l, w ≠ Var.wc a l)
    {n : ℕ} : ∀ {p : ℕ}, fo θ (framePart cls n p) () w = fo θ (xPart n) () w
  | 0 => by rw [framePart]
  | p + 1 => by
    have h1 : ∀ (Γ : CSystem sig vars Unit) (a l : ℕ) (t : Val sig vars Unit ()),
        fo θ (Γ ++ [Item.pub (Var.wc a l) t]) () w = fo θ Γ () w := by
      intro Γ a l t
      exact fo_append_of_not_mem fun hc => hw a l (by simpa using hc)
    rw [framePart, h1, h1, h1]
    exact fo_framePart_of_ne hw

/-- Nor as the clauses are tested. -/
theorem fo_sysUpto_of_ne {θ : Subst sig vars vars} {w : Var} (hw : ∀ a, w ≠ Var.y a) {n m : ℕ} :
    ∀ {p : ℕ}, fo θ (sysUpto cls n m p) () w = fo θ (framePart cls n m) () w
  | 0 => by rw [sysUpto]
  | p + 1 => by
    rw [sysUpto, fo_append_eq,
      fo_append_of_not_mem (Δ := [dedV (Var.y p)]) (by
        rw [csBound_ded, Set.mem_singleton_iff]
        intro hc
        exact hw p (sigma_snd_inj hc))]
    exact fo_sysUpto_of_ne hw

/-- So the propositional variables keep the value the valuation gives them. -/
theorem xv_sysUpto (hb : Bounded cls n m) {p i l : ℕ} (hi : i < m) (hl : l < 3) :
    xv (fo (sol cls v) (sysUpto cls n m p)) (lit cls i l) = sgn (v (lit cls i l)) := by
  rw [xv, fo_sysUpto_of_ne cls (fun a => by simp), fo_framePart_of_ne cls (fun a l' => by simp),
    fo_xPart_x cls v (hb i hi l hl)]

/-! ### The recipes are recipes -/

theorem pubTerm_hsh {a b : Tm} (ha : PubTerm a) (hb : PubTerm b) : PubTerm (hsh a b) := by
  intro f hf
  rw [hsh] at hf
  rcases hf.app_inv with rfl | ⟨i, hi⟩
  · rfl
  · rw [args] at hi
    by_cases h0 : i.val = 0
    · rw [ite_eq_left h0] at hi
      exact ha f hi
    · rw [ite_eq_right h0] at hi
      exact hb f hi

theorem recipe_rcpSgn {Γ : CSystem sig vars Unit}
    (h0 : (⟨(), Var.w0⟩ : Sigma vars) ∈ csPars Γ)
    (h1 : (⟨(), Var.w1⟩ : Sigma vars) ∈ csPars Γ) (b : Bool) : Recipe Γ (rcpSgn b) := by
  refine ⟨pubTerm_var _, ?_⟩
  rw [rcpSgn, Term.varFinset_var, Finset.coe_singleton, Set.singleton_subset_iff]
  cases b
  · exact h0
  · exact h1

theorem recipe_rcpChain {Γ : CSystem sig vars Unit}
    (h0 : (⟨(), Var.w0⟩ : Sigma vars) ∈ csPars Γ)
    (h1 : (⟨(), Var.w1⟩ : Sigma vars) ∈ csPars Γ) {i l : ℕ}
    (hwc : (⟨(), Var.wc i l⟩ : Sigma vars) ∈ csPars Γ) :
    ∀ {k : ℕ}, Recipe Γ (rcpChain cls i l k)
  | 0 => by
    refine ⟨pubTerm_var _, ?_⟩
    rw [rcpChain, Term.varFinset_var, Finset.coe_singleton, Set.singleton_subset_iff]
    exact hwc
  | k + 1 => by
    rw [rcpChain]
    by_cases hkl : k = l
    · rw [ite_eq_left hkl]
      refine ⟨pubTerm_var _, ?_⟩
      rw [Term.varFinset_var, Finset.coe_singleton, Set.singleton_subset_iff]
      exact hwc
    · rw [ite_eq_right hkl]
      have ih : Recipe Γ (rcpChain cls i l k) := recipe_rcpChain h0 h1 hwc
      have hs := recipe_rcpSgn h0 h1 (sgnl cls i k)
      refine ⟨pubTerm_hsh ih.1 hs.1, ?_⟩
      rw [varFinset_hsh, Finset.coe_union, Set.union_subset_iff]
      exact ⟨ih.2, hs.2⟩

/-! ### What the recipes compute -/

theorem dsubst_hsh_val {ρ : ∀ τ : sig.Srt, vars τ → Val sig vars Unit τ} {A B s t : Tm}
    (hA : dsubst ρ A = val s) (hB : dsubst ρ B = val t) :
    dsubst ρ (hsh A B) = val (hsh s t) := by
  funext j
  change (hsh A B).subst (fun υ y => ρ υ y j) = hsh s t
  rw [subst_hsh]
  exact hsh_inj.mpr ⟨congrFun hA j, congrFun hB j⟩

theorem dsubst_rcpSgn {θ : Subst sig vars vars} {Γ : CSystem sig vars Unit} (hwf : SysWF Γ)
    (h0 : Item.pub Var.w0 (val c0) ∈ Γ) (h1 : Item.pub Var.w1 (val c1) ∈ Γ) (b : Bool) :
    dsubst (fo θ Γ) (rcpSgn b) = val (sgn b) := by
  rw [rcpSgn, dsubst_var]
  cases b
  · exact fo_w0 hwf h0
  · exact fo_w1 hwf h1

/-- **The recipe does build the chain**, one link at a time, from the message that ends in the
satisfied literal. -/
theorem dsubst_rcpChain (hb : Bounded cls n m) {p : ℕ} (hp : p ≤ m) {i : ℕ} (hi : i < m)
    {l : ℕ} (hl : l < 3) (hsat : v (lit cls i l) = sgnl cls i l) :
    ∀ {k : ℕ}, l < k → k ≤ 3 →
      dsubst (fo (sol cls v) (sysUpto cls n m p)) (rcpChain cls i l k)
        = val (chain cls i k) := by
  have hwf : SysWF (sysUpto cls n m p) := sysWF_sysUpto cls hb hp
  have hw0 : Item.pub Var.w0 (val c0) ∈ sysUpto cls n m p :=
    mem_sysUpto_of_framePart cls (mem_framePart_of_xPart cls (mem_xPart_of_base mem_base_w0))
  have hw1 : Item.pub Var.w1 (val c1) ∈ sysUpto cls n m p :=
    mem_sysUpto_of_framePart cls (mem_framePart_of_xPart cls (mem_xPart_of_base mem_base_w1))
  intro k
  induction k with
  | zero => intro hlk; omega
  | succ k ih =>
    intro hlk hk
    rw [rcpChain]
    by_cases hkl : k = l
    · subst hkl
      rw [ite_eq_left rfl, dsubst_var,
        fo_wc cls hwf (mem_sysUpto_of_framePart cls (mem_framePart_msg cls hi hl)),
        xv_sysUpto cls v hb hi hl, hsat, chain_succ]
    · rw [ite_eq_right hkl]
      refine dsubst_hsh_val (ih (by omega) (by omega)) ?_
      exact dsubst_rcpSgn hwf hw0 hw1 _

/-! ### The solution -/

theorem sol_base : Sol (∅ : Rules sig vars) (base : CSystem sig vars Unit) (sol cls v) := by
  rw [base]
  exact Sol_snoc.mpr ⟨Sol_snoc.mpr ⟨Sol_nil, trivial⟩, trivial⟩

theorem sol_xPart : ∀ p : ℕ, Sol (∅ : Rules sig vars) (xPart p) (sol cls v)
  | 0 => by rw [xPart]; exact sol_base cls v
  | p + 1 => by
    rw [xPart]
    refine Sol_snoc.mpr ⟨sol_xPart p, ?_⟩
    rw [ItemOk, sol_x]
    exact recipe_rcpSgn (mem_csPars_xPart_of_base mem_csPars_base_w0)
      (mem_csPars_xPart_of_base mem_csPars_base_w1) _

theorem sol_framePart {n : ℕ} :
    ∀ {p : ℕ}, Sol (∅ : Rules sig vars) (framePart cls n p) (sol cls v)
  | 0 => by rw [framePart]; exact sol_xPart cls v n
  | p + 1 => by
    rw [framePart]
    exact Sol_snoc.mpr ⟨Sol_snoc.mpr ⟨Sol_snoc.mpr ⟨sol_framePart, trivial⟩, trivial⟩, trivial⟩

theorem sol_sysUpto (hb : Bounded cls n m)
    (hsat : ∀ i < m, v (cls i).j₁ = (cls i).s₁ ∨ v (cls i).j₂ = (cls i).s₂ ∨
      v (cls i).j₃ = (cls i).s₃) :
    ∀ {p : ℕ}, p ≤ m → Sol (∅ : Rules sig vars) (sysUpto cls n m p) (sol cls v)
  | 0, _ => by rw [sysUpto]; exact sol_framePart cls v
  | p + 1, hp => by
    rw [sysUpto]
    refine Sol_snoc.mpr ⟨Sol_snoc.mpr ⟨sol_sysUpto hb hsat (by omega), ?_⟩, ?_⟩
    · rw [ItemOk, sol_y]
      exact recipe_rcpChain cls
        (mem_csPars_sysUpto_of_framePart cls (mem_csPars_framePart_of_xPart cls
          (mem_csPars_xPart_of_base mem_csPars_base_w0)))
        (mem_csPars_sysUpto_of_framePart cls (mem_csPars_framePart_of_xPart cls
          (mem_csPars_xPart_of_base mem_csPars_base_w1)))
        (mem_csPars_sysUpto_of_framePart cls
          (mem_csPars_framePart_wc cls (by omega) (satIdx_lt cls v p)))
    · have hval : fo (sol cls v) (sysUpto cls n m p ++ [dedV (Var.y p)]) () (Var.y p)
          = val (target cls p) := by
        rw [fo_append_ded, updSubst_self, sol_y]
        exact dsubst_rcpChain cls v hb (by omega) (by omega) (satIdx_lt cls v p)
          (satIdx_spec cls v (hsat p (by omega))) (satIdx_lt cls v p) (le_refl 3)
      rw [ItemOk, isubst_var, isubst_val_closed (by simp), hval]
      exact fun _ => .refl _

/-- **Proposition 3.21, the other direction**: a satisfying valuation gives a solution. -/
theorem satisfiable_of_sat3 (hb : Bounded cls n m) (h : Sat3 cls m) :
    Satisfiable (∅ : Rules sig vars) (sys cls n m) := by
  obtain ⟨w, hw⟩ := h
  exact ⟨sol cls w, sol_sysUpto cls w hb hw le_rfl⟩

end Complete

/-! ## The reduction is sound -/

section Sound

variable (cls : ℕ → Clause) {n m : ℕ}

/-- **Proposition 3.21, one direction**: a solution of the system satisfies the 3-SAT instance.
The valuation is read off the values the propositional variables take: a variable is *true* when
it takes the value `c₁`. -/
theorem sat3_of_satisfiable (hb : Bounded cls n m)
    (h : Satisfiable (∅ : Rules sig vars) (sys cls n m)) : Sat3 cls m := by
  classical
  obtain ⟨θ, hsol⟩ := h
  have hwf : SysWF (sys cls n m) := sysWF_sys cls hb
  -- the propositional variables take values the attacker can build, so never the constant `k`
  have hxk : ∀ i < m, ∀ l < 3, xv (fo θ (sys cls n m)) (lit cls i l) ≠ kst := by
    intro i hi l hl
    refine deduc_ne_kst cls (n := n) (m := m) (ρ := fo θ (sys cls n m)) ?_
    have h1 := hsol.deducible_fo hwf (mem_csDed_sysUpto_x cls (hb i hi l hl))
    have h2 : (val (xv (fo θ (sys cls n m)) (lit cls i l)) : Val sig vars Unit ())
        = fo θ (sys cls n m) () (Var.x (lit cls i l)) := (val_eta _).symm
    rw [Deduc, h2]
    exact h1
  refine ⟨fun j => if xv (fo θ (sys cls n m)) j = c1 then true else false, fun i hi => ?_⟩
  -- the constraint on the witness of clause `i` says its target is deducible
  have htarget : Deduc cls n m (fo θ (sys cls n m)) (target cls i) := by
    have h1 := hsol.deducible_fo hwf (mem_csDed_sysUpto_y cls hi)
    have h2 : Val.Eqv (∅ : Rules sig vars)
        (Val.isubst (fo θ (sys cls n m)) (val (.var (Var.y i))))
        (Val.isubst (fo θ (sys cls n m)) (val (target cls i))) :=
      hsol.eqv_of_mem hwf (mem_sysUpto_eq cls hi)
    rw [isubst_var, isubst_val_closed (by simp)] at h2
    have h3 : fo θ (sys cls n m) () (Var.y i) () = target cls i := conv_empty_iff.mp (h2 ())
    have h4 : (val (target cls i) : Val sig vars Unit ()) = fo θ (sys cls n m) () (Var.y i) := by
      rw [← h3, ← val_eta]
    rw [Deduc, h4]
    exact h1
  -- so one of its literals is satisfied
  obtain ⟨l, hl, hval⟩ := (deduc_chain_iff cls hxk hi (le_refl 3)).mp htarget
  have key : ∀ {j : ℕ} {b : Bool}, xv (fo θ (sys cls n m)) j = sgn b →
      (if xv (fo θ (sys cls n m)) j = c1 then true else false) = b := by
    intro j b hj
    cases b
    · rw [hj, sgn_false, ite_eq_right (tower_ne (by omega))]
    · rw [hj, sgn_true, ite_eq_left rfl]
  rcases l with _ | _ | _ | l
  · exact Or.inl (key hval)
  · exact Or.inr (Or.inl (key hval))
  · exact Or.inr (Or.inr (key hval))
  · omega

end Sound


end Encoding

/-! ## Proposition 3.21 -/

/-- **Proposition 3.21**: over the empty theory, in a signature with one binary public symbol
and one private constant, satisfiability of intruder constraint systems encodes 3-SAT.

The system is built from the instance in an obviously polynomial way — two items for the truth
values, one per propositional variable, three per clause for its gadget and two per clause for
its test, each carrying a term of size `O(m)` — so this is the NP-hardness the thesis concludes
§3.5.2 with: satisfiability does not reduce to `E`-unification in general, syntactic unification
being in P. -/
theorem satisfiable_sys_iff (cls : ℕ → Clause) {n m : ℕ} (hb : Bounded cls n m) :
    Satisfiable (∅ : Rules sig vars) (sys cls n m) ↔ Sat3 cls m :=
  ⟨sat3_of_satisfiable cls hb, satisfiable_of_sat3 cls hb⟩

/-! ## The reduction is polynomial

What "se réduit en temps polynomial" asks of the encoding is that the system it builds be small:
its items are `2 + n + 5m`, and its dag — the thesis' measure of a satisfiability problem, the
number of *distinct* subterms — has at most `9m + n + 3` nodes. Both are linear in the size of
the instance, and both are proved here; the machine model the word "time" needs is not available,
so this is the arithmetic the claim rests on. -/

section Size

variable (cls : ℕ → Clause) {n m : ℕ}

theorem length_xPart : ∀ p : ℕ, (xPart p).length = 2 + p
  | 0 => by rw [xPart, base]; simp
  | p + 1 => by
    rw [xPart, List.length_append, length_xPart p]
    simp only [List.length_singleton]
    omega

theorem length_framePart : ∀ p : ℕ, (framePart cls n p).length = 2 + n + 3 * p
  | 0 => by rw [framePart, length_xPart]; omega
  | p + 1 => by
    rw [framePart, List.length_append, List.length_append, List.length_append,
      length_framePart p]
    simp only [List.length_singleton]
    omega

theorem length_sysUpto : ∀ p : ℕ, (sysUpto cls n m p).length = 2 + n + 3 * m + 2 * p
  | 0 => by rw [sysUpto, length_framePart]; omega
  | p + 1 => by
    rw [sysUpto, List.length_append, List.length_append, length_sysUpto p]
    simp only [List.length_singleton]
    omega

/-- **The system has `2 + n + 5m` items.** -/
theorem length_sys : (sys cls n m).length = 2 + n + 5 * m := by
  rw [sys, length_sysUpto]
  omega

/-! ### The nodes the encoding uses -/

/-- The nodes of the tower, up to the tag of the last clause. -/
def towerNodes (m : ℕ) : Set ((υ : sig.Srt) × Term sig vars υ) :=
  (fun p : ℕ => (⟨(), tower p⟩ : (υ : sig.Srt) × Term sig vars υ)) '' ↑(Finset.range (m + 3))

/-- The links of the chains. -/
def chainNodes (m : ℕ) : Set ((υ : sig.Srt) × Term sig vars υ) :=
  (fun q : ℕ × ℕ => (⟨(), chain cls q.1 q.2⟩ : (υ : sig.Srt) × Term sig vars υ)) ''
    ↑(Finset.range m ×ˢ Finset.range 4)

/-- The messages the frame publishes. -/
def msgNodes (m : ℕ) : Set ((υ : sig.Srt) × Term sig vars υ) :=
  (fun q : ℕ × ℕ => (⟨(), msg cls q.1 q.2⟩ : (υ : sig.Srt) × Term sig vars υ)) ''
    ↑(Finset.range m ×ˢ Finset.range 3)

/-- The propositional variables. -/
def xNodes (n : ℕ) : Set ((υ : sig.Srt) × Term sig vars υ) :=
  (fun j : ℕ => (⟨(), Term.var (Var.x j)⟩ : (υ : sig.Srt) × Term sig vars υ)) ''
    ↑(Finset.range n)

/-- And the witnesses. -/
def yNodes (m : ℕ) : Set ((υ : sig.Srt) × Term sig vars υ) :=
  (fun i : ℕ => (⟨(), Term.var (Var.y i)⟩ : (υ : sig.Srt) × Term sig vars υ)) ''
    ↑(Finset.range m)

/-- All the nodes the encoded system can carry. -/
def dagOf (n m : ℕ) : Set ((υ : sig.Srt) × Term sig vars υ) :=
  towerNodes m ∪ chainNodes cls m ∪ msgNodes cls m ∪ xNodes n ∪ yNodes m

theorem mem_towerNodes {p m : ℕ} (hp : p < m + 3) :
    (⟨(), tower p⟩ : (υ : sig.Srt) × Term sig vars υ) ∈ towerNodes m :=
  ⟨p, Finset.mem_coe.mpr (Finset.mem_range.mpr hp), rfl⟩

theorem subterms_tower_subset : ∀ {p : ℕ}, p < m + 3 →
    (tower p : Tm).subterms ⊆ towerNodes m
  | 0, hp => by
    intro q hq
    obtain rfl : q = ⟨(), kst⟩ := by
      rw [tower_zero, kst, subterms_constTerm] at hq
      exact hq
    exact mem_towerNodes (m := m) (p := 0) (by omega)
  | p + 1, hp => by
    intro q hq
    rw [tower_succ, hsh, Term.subterms_app] at hq
    rcases hq with rfl | hq
    · exact mem_towerNodes (m := m) (p := p + 1) hp
    · rw [Set.mem_iUnion] at hq
      obtain ⟨i, hi⟩ := hq
      rw [args] at hi
      by_cases h0 : i.val = 0
      · rw [ite_eq_left h0] at hi
        exact subterms_tower_subset (by omega) hi
      · rw [ite_eq_right h0] at hi
        have h1 : q = ⟨(), kst⟩ := by
          rw [kst, subterms_constTerm] at hi
          exact hi
        rw [h1]
        exact mem_towerNodes (m := m) (p := 0) (by omega)

theorem subterms_sgn_subset (b : Bool) : (sgn b).subterms ⊆ towerNodes m := by
  cases b
  · exact subterms_tower_subset (m := m) (p := 1) (by omega)
  · exact subterms_tower_subset (m := m) (p := 2) (by omega)

theorem mem_chainNodes {i l : ℕ} (hi : i < m) (hl : l < 4) :
    (⟨(), chain cls i l⟩ : (υ : sig.Srt) × Term sig vars υ) ∈ chainNodes cls m :=
  ⟨(i, l), Finset.mem_coe.mpr (Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hl⟩), rfl⟩

theorem subterms_chain_subset {i : ℕ} (hi : i < m) : ∀ {l : ℕ}, l < 4 →
    (chain cls i l).subterms ⊆ towerNodes m ∪ chainNodes cls m
  | 0, _ => by
    rw [chain_zero]
    exact (subterms_tower_subset (m := m) (p := i + 3) (by omega)).trans Set.subset_union_left
  | l + 1, hl => by
    intro q hq
    rw [chain_succ, hsh, Term.subterms_app] at hq
    rcases hq with rfl | hq
    · exact Or.inr (mem_chainNodes cls hi hl)
    · rw [Set.mem_iUnion] at hq
      obtain ⟨i', hi'⟩ := hq
      rw [args] at hi'
      by_cases h0 : i'.val = 0
      · rw [ite_eq_left h0] at hi'
        exact subterms_chain_subset hi (by omega) hi'
      · rw [ite_eq_right h0] at hi'
        exact Or.inl (subterms_sgn_subset _ hi')

theorem mem_msgNodes {i l : ℕ} (hi : i < m) (hl : l < 3) :
    (⟨(), msg cls i l⟩ : (υ : sig.Srt) × Term sig vars υ) ∈ msgNodes cls m :=
  ⟨(i, l), Finset.mem_coe.mpr (Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hl⟩), rfl⟩

theorem subterms_msg_subset (hb : Bounded cls n m) {i l : ℕ} (hi : i < m) (hl : l < 3) :
    (msg cls i l).subterms ⊆ dagOf cls n m := by
  intro q hq
  rw [msg, hsh, Term.subterms_app] at hq
  rcases hq with rfl | hq
  · exact Or.inl (Or.inl (Or.inr (mem_msgNodes cls hi hl)))
  · rw [Set.mem_iUnion] at hq
    obtain ⟨i', hi'⟩ := hq
    rw [args] at hi'
    by_cases h0 : i'.val = 0
    · rw [ite_eq_left h0] at hi'
      rcases subterms_chain_subset cls hi (by omega) hi' with h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · rw [ite_eq_right h0] at hi'
      obtain rfl : q = ⟨(), Term.var (Var.x (lit cls i l))⟩ := hi'
      exact Or.inl (Or.inr ⟨lit cls i l,
        Finset.mem_coe.mpr (Finset.mem_range.mpr (hb i hi l hl)), rfl⟩)

/-! ### The values the system carries -/

theorem mem_csVals_xPart : ∀ {p : ℕ} {u : (υ : sig.Srt) × Val sig vars Unit υ},
    u ∈ csVals (xPart p) → u = ⟨(), val c0⟩ ∨ u = ⟨(), val c1⟩
  | 0, u, h => by
    rw [xPart, base, csVals_append, csVals_append, csVals_nil, csVals_singleton,
      csVals_singleton] at h
    rcases h with (h | h) | h
    · exact absurd h (by simp)
    · exact Or.inl (by simpa [Item.vals] using h)
    · exact Or.inr (by simpa [Item.vals] using h)
  | p + 1, u, h => by
    rw [xPart, csVals_append, csVals_singleton] at h
    rcases h with h | h
    · exact mem_csVals_xPart h
    · exact absurd h (by simp [Item.vals])

theorem mem_csVals_framePart {n : ℕ} :
    ∀ {p : ℕ} {u : (υ : sig.Srt) × Val sig vars Unit υ}, u ∈ csVals (framePart cls n p) →
      (u = ⟨(), val c0⟩ ∨ u = ⟨(), val c1⟩) ∨
        ∃ i < p, ∃ l < 3, u = ⟨(), val (msg cls i l)⟩
  | 0, u, h => by
    rw [framePart] at h
    exact Or.inl (mem_csVals_xPart h)
  | p + 1, u, h => by
    rw [framePart, csVals_append, csVals_append, csVals_append, csVals_singleton,
      csVals_singleton, csVals_singleton] at h
    rcases h with ((h | h) | h) | h
    · rcases mem_csVals_framePart h with h' | ⟨i, hi, l, hl, h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨i, by omega, l, hl, h'⟩
    · exact Or.inr ⟨p, by omega, 0, by omega, by simpa [Item.vals] using h⟩
    · exact Or.inr ⟨p, by omega, 1, by omega, by simpa [Item.vals] using h⟩
    · exact Or.inr ⟨p, by omega, 2, by omega, by simpa [Item.vals] using h⟩

theorem mem_csVals_sysUpto {n m : ℕ} :
    ∀ {p : ℕ} {u : (υ : sig.Srt) × Val sig vars Unit υ}, u ∈ csVals (sysUpto cls n m p) →
      ((u = ⟨(), val c0⟩ ∨ u = ⟨(), val c1⟩) ∨
          ∃ i < m, ∃ l < 3, u = ⟨(), val (msg cls i l)⟩) ∨
        ∃ i < p, (u = ⟨(), val (Term.var (Var.y i))⟩ ∨ u = ⟨(), val (target cls i)⟩)
  | 0, u, h => by
    rw [sysUpto] at h
    exact Or.inl (mem_csVals_framePart cls h)
  | p + 1, u, h => by
    rw [sysUpto, csVals_append, csVals_append, csVals_singleton, csVals_singleton] at h
    rcases h with (h | h) | h
    · rcases mem_csVals_sysUpto h with h' | ⟨i, hi, h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨i, by omega, h'⟩
    · exact absurd h (by simp [Item.vals])
    · refine Or.inr ⟨p, by omega, ?_⟩
      rcases (by simpa [Item.vals] using h : u = ⟨(), val (Term.var (Var.y p))⟩ ∨
          u = ⟨(), val (target cls p)⟩) with h' | h'
      · exact Or.inl h'
      · exact Or.inr h'

/-! ### The bound -/

theorem csSubterms_subset_dagOf (hb : Bounded cls n m) :
    csSubterms (sys cls n m) ⊆ dagOf cls n m := by
  intro q hq
  rw [csSubterms, Set.mem_iUnion] at hq
  obtain ⟨i, hi⟩ := hq
  rw [Set.mem_iUnion₂] at hi
  obtain ⟨u, hu, hq⟩ := hi
  rw [sys] at hu
  rcases mem_csVals_sysUpto cls hu with ((h | h) | ⟨a, ha, l, hl, h⟩) | ⟨a, ha, h | h⟩
  · subst h
    exact Or.inl (Or.inl (Or.inl (Or.inl
      (subterms_tower_subset (m := m) (p := 1) (by omega) hq))))
  · subst h
    exact Or.inl (Or.inl (Or.inl (Or.inl
      (subterms_tower_subset (m := m) (p := 2) (by omega) hq))))
  · subst h
    exact subterms_msg_subset cls hb ha hl hq
  · subst h
    obtain rfl : q = ⟨(), Term.var (Var.y a)⟩ := hq
    exact Or.inr ⟨a, Finset.mem_coe.mpr (Finset.mem_range.mpr ha), rfl⟩
  · subst h
    rcases subterms_chain_subset cls ha (by omega) hq with h' | h'
    · exact Or.inl (Or.inl (Or.inl (Or.inl h')))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h')))

theorem finite_dagOf : (dagOf cls n m).Finite := by
  refine (((((Finset.finite_toSet _).image _).union ((Finset.finite_toSet _).image _)).union
    ((Finset.finite_toSet _).image _)).union ((Finset.finite_toSet _).image _)).union
    ((Finset.finite_toSet _).image _)

theorem ncard_dagOf_le : (dagOf cls n m).ncard ≤ 9 * m + n + 3 := by
  have ht : (towerNodes m).ncard ≤ m + 3 := by
    refine le_trans (Set.ncard_image_le (Finset.finite_toSet _)) ?_
    rw [Set.ncard_coe_finset, Finset.card_range]
  have hc : (chainNodes cls m).ncard ≤ 4 * m := by
    refine le_trans (Set.ncard_image_le (Finset.finite_toSet _)) ?_
    rw [Set.ncard_coe_finset, Finset.card_product, Finset.card_range, Finset.card_range]
    omega
  have hm : (msgNodes cls m).ncard ≤ 3 * m := by
    refine le_trans (Set.ncard_image_le (Finset.finite_toSet _)) ?_
    rw [Set.ncard_coe_finset, Finset.card_product, Finset.card_range, Finset.card_range]
    omega
  have hx : (xNodes n).ncard ≤ n := by
    refine le_trans (Set.ncard_image_le (Finset.finite_toSet _)) ?_
    rw [Set.ncard_coe_finset, Finset.card_range]
  have hy : (yNodes m).ncard ≤ m := by
    refine le_trans (Set.ncard_image_le (Finset.finite_toSet _)) ?_
    rw [Set.ncard_coe_finset, Finset.card_range]
  have h1 := Set.ncard_union_le (towerNodes m) (chainNodes cls m)
  have h2 := Set.ncard_union_le (towerNodes m ∪ chainNodes cls m) (msgNodes cls m)
  have h3 := Set.ncard_union_le (towerNodes m ∪ chainNodes cls m ∪ msgNodes cls m) (xNodes n)
  have h4 := Set.ncard_union_le
    (towerNodes m ∪ chainNodes cls m ∪ msgNodes cls m ∪ xNodes n) (yNodes m)
  rw [dagOf]
  omega

/-- **The reduction is polynomial**: the dag of the encoded system — the thesis' measure of a
satisfiability problem — is linear in the size of the 3-SAT instance. -/
theorem csSize_sys_le (hb : Bounded cls n m) : csSize (sys cls n m) ≤ 9 * m + n + 3 :=
  le_trans (Set.ncard_le_ncard (csSubterms_subset_dagOf cls hb) (finite_dagOf cls))
    (ncard_dagOf_le cls)

end Size

end ThreeSat

end Specification
