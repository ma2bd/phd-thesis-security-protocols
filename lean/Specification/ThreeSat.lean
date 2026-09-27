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

end Encoding

end ThreeSat

end Specification
