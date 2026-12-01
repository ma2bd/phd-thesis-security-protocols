import Tool.Alpha
import Tool.Decide
import Tool.Equiv
import Compute.Strip
import Procedure.Backward
import Specification.SatReduce

/-!
# The second mode's positive verdict: inclusion

`Tool/Equiv.lean` refutes inclusion: an equation a resolved system has collected fails in the other
system's frame. This file is the other half — what a run of the pruned equivalence search
(`Compute/Leaves.lean`) that finds **no** failure says: every solution of the first system with
`def:step_inhand`'s test appended is a solution of the second with the test appended, which is one
of the two inclusions S-equivalence consists of (`Tool.sol_of_includeTest`, layer 7c of
`PLAN-TOOL.md`).

The leaf the verdict tests is the leaf the search reaches with its equations stripped (`xCore`), and
the stripped equations together with the pending ones appended back under the leaf's record
substitution, α-renamed into a block of fresh names (`leafSys`). At that system three things are
decided: §4.1's kinds (`kindsTest`), that the canonical solution read as a solution of the other
system solves it (`solTest?`), and that every equation holds under it in that system's frame
(`holdsTest?`). The backward half `sol_csRead_of_test` turns the three into the inclusion, its
remaining hypotheses being read off the search: completeness carries the input's own solution to a
leaf (`exists_leaf_carry`), the strip and the renaming transfer it (`CarryAt.strip`,
`CarryAt.toLeaf`), the legality of its recipes at the other system's constraints follows from the
two systems having the same **shape** — the same sequence of parameters and constraints, which the
tool checks (`shapeTest`) — through the positions a derivation keeps (`xKeepsSo_of_derivation`), and
the binders' freshness from the renaming's base lying above both systems.

The test is **stated** as `List.all` over the leaves (`includeTest`, which is what
`sol_of_includeTest` reads) and **computed** by running the leaf test inside the search's own
recursion (`inclFind?`, over `Compute.findSys?`), so the search stops at the first leaf the test
fails at instead of building every leaf before testing any — the same economy `Ver.joinOver` gives
the satisfiability decision. The two agree (`includeTest_of_includeFind`,
`exists_leafGood_of_includeFind`), and what the failing leaf carries is exactly what the
refutations of `Tool/Refute.lean` read, so nothing is lost by never building the others.
-/

namespace Tool

open Preliminaires Specification Procedure Compute

/-! ## A bound above a finite set of variables -/

/-- One more than the largest number among a finite set of variables. -/
def varBound (F : Finset (Sigma var)) : ℕ := (F.image fun p => p.2).sup id + 1

theorem lt_varBound {F : Finset (Sigma var)} {p : Sigma var} (hp : p ∈ F) : p.2 < varBound F := by
  have h : p.2 ∈ F.image fun p => p.2 := Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hle := Finset.le_sup (f := id) h
  simp only [id_eq] at hle
  exact Nat.lt_succ_of_le hle

/-! ## The shape of a system

Two systems are compared only when they bind the same variables in the same order: the parameters
and the constraints, read item by item. This is what makes a recipe legal at a constraint of the one
legal at the same constraint of the other, and it is a finite test.
-/

section Shape

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-- The shape of an item: the parameter it publishes and the variable it asks for. -/
def Item.shapeOf (it : Item S α ι) : Option (Sigma α) × Option (Sigma α) :=
  (Item.par it, Item.dedVar it)

/-- The shape of a system. -/
def csShape (Γ : CSystem S α ι) : List (Option (Sigma α) × Option (Sigma α)) :=
  Γ.map Item.shapeOf

theorem csShape_append (Γ Δ : CSystem S α ι) : csShape (Γ ++ Δ) = csShape Γ ++ csShape Δ :=
  List.map_append ..

theorem map_par_eq_of_csShape {Γ Γ' : CSystem S α ι} (h : csShape Γ = csShape Γ') :
    Γ.map Item.par = Γ'.map Item.par := by
  have h1 : ∀ Δ : CSystem S α ι, Δ.map Item.par = (csShape Δ).map Prod.fst := fun Δ => by
    rw [csShape, List.map_map]; rfl
  rw [h1, h1, h]

theorem map_dedVar_eq_of_csShape {Γ Γ' : CSystem S α ι} (h : csShape Γ = csShape Γ') :
    Γ.map Item.dedVar = Γ'.map Item.dedVar := by
  have h1 : ∀ Δ : CSystem S α ι, Δ.map Item.dedVar = (csShape Δ).map Prod.snd := fun Δ => by
    rw [csShape, List.map_map]; rfl
  rw [h1, h1, h]

theorem Item.bound_eq_or (it : Item S α ι) : Item.bound it = (Item.par it).or (Item.dedVar it) := by
  cases it <;> rfl

theorem map_bound_eq_of_csShape {Γ Γ' : CSystem S α ι} (h : csShape Γ = csShape Γ') :
    Γ.map Item.bound = Γ'.map Item.bound := by
  have h1 : ∀ Δ : CSystem S α ι, Δ.map Item.bound = (csShape Δ).map fun s => s.1.or s.2 :=
    fun Δ => by
      rw [csShape, List.map_map]
      exact List.map_congr_left fun it _ => Item.bound_eq_or it
  rw [h1, h1, h]

theorem csPars_eq_of_csShape {Γ Γ' : CSystem S α ι} (h : csShape Γ = csShape Γ') :
    csPars Γ = csPars Γ' := by
  rw [csPars, csPars, map_par_eq_of_csShape h]

theorem csDed_eq_of_csShape {Γ Γ' : CSystem S α ι} (h : csShape Γ = csShape Γ') :
    csDed Γ = csDed Γ' := by
  rw [csDed, csDed, map_dedVar_eq_of_csShape h]

theorem csBound_eq_of_csShape {Γ Γ' : CSystem S α ι} (h : csShape Γ = csShape Γ') :
    csBound Γ = csBound Γ' := by
  rw [csBound, csBound, map_bound_eq_of_csShape h]

/-- An item asking for a variable is that constraint. -/
theorem Item.eq_ded_of_dedVar {it : Item S α ι} {τ : S.Srt} {z : α τ}
    (h : Item.dedVar it = some ⟨τ, z⟩) : it = Item.ded z := by
  cases it with
  | ded x =>
    simp only [Item.dedVar, Option.some.injEq, Sigma.mk.inj_iff] at h
    obtain ⟨rfl, hx⟩ := h
    rw [eq_of_heq hx]
  | _ => simp [Item.dedVar] at h

/-- **A constraint of the one system sits at the same position in the other**, with a prefix of the
same shape before it. -/
theorem exists_dec_of_csShape {Γ : CSystem S α ι} {τ : S.Srt} {z : α τ} :
    ∀ {Γ₁' Γ₂' : CSystem S α ι}, csShape Γ = csShape (Γ₁' ++ Item.ded z :: Γ₂') →
      ∃ Γ₁ Γ₂ : CSystem S α ι, Γ = Γ₁ ++ Item.ded z :: Γ₂ ∧ csShape Γ₁ = csShape Γ₁' := by
  intro Γ₁'
  induction Γ₁' generalizing Γ with
  | nil =>
    intro Γ₂' h
    rw [List.nil_append, csShape, csShape, List.map_cons] at h
    obtain ⟨it, Γr, rfl, hit, -⟩ := List.map_eq_cons_iff.mp h
    have hded : Item.dedVar it = some ⟨τ, z⟩ := congrArg Prod.snd hit
    rw [Item.eq_ded_of_dedVar hded]
    exact ⟨[], Γr, rfl, rfl⟩
  | cons it' Γ₁'' ih =>
    intro Γ₂' h
    rw [List.cons_append, csShape, csShape, List.map_cons] at h
    obtain ⟨it, Γr, rfl, hit, hrest⟩ := List.map_eq_cons_iff.mp h
    obtain ⟨Γ₁, Γ₂, rfl, h₁⟩ := ih (Γ := Γr) hrest
    refine ⟨it :: Γ₁, Γ₂, rfl, ?_⟩
    rw [csShape, csShape, List.map_cons, List.map_cons, hit]
    exact congrArg _ h₁

end Shape

/-- **The shape test.** -/
def shapeTest (Γ₀ Γ₂ : CSystem sig var Unit) : Bool := decide (csShape Γ₀ = csShape Γ₂)

theorem csShape_eq_of_shapeTest {Γ₀ Γ₂ : CSystem sig var Unit} (h : shapeTest Γ₀ Γ₂ = true) :
    csShape Γ₀ = csShape Γ₂ := of_decide_eq_true h

/-! ## Positivity -/

/-- **The positivity test**: no disequality. -/
def positiveTest (Γ : CSystem sig var Unit) : Bool :=
  Γ.all fun it => match it with
    | .neq _ _ => false
    | _ => true

theorem positiveSys_of_test {Γ : CSystem sig var Unit} (h : positiveTest Γ = true) :
    PositiveSys Γ := by
  intro it hit τ u v heq
  have := List.all_eq_true.mp h it hit
  rw [heq] at this
  exact Bool.false_ne_true this

theorem positiveSys_append {S : Signature} {α : S.Srt → Type} {ι : Type} {Γ Δ : CSystem S α ι}
    (h₁ : PositiveSys Γ) (h₂ : PositiveSys Δ) : PositiveSys (Γ ++ Δ) := fun it hit =>
  (List.mem_append.mp hit).elim (h₁ it) (h₂ it)

theorem positiveSys_sTest {S : Signature} {α : S.Srt → Type} {ι : Type} {τ : S.Srt}
    (x y : α τ) : PositiveSys (sTest x y : CSystem S α ι) := by
  intro it hit υ u v heq
  simp only [sTest, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl <;> cases heq

/-! ## Chapter 3's solutions, decided

`Sol E Γ θ` is a conjunction along the system — each recipe legal where its constraint stands, each
equality holding in the frame built so far — and every clause is decidable at the tool's signature:
legality is a finite check (`recipeTestCS`), an equality is the oracle's business (`convDec?`).
-/

/-- **Legality at a chapter-3 system**: a public term over the parameters published so far. -/
def recipeTestCS (Γ : CSystem sig var Unit) (M : Term sig var ()) : Bool :=
  decide (PubTerm M) && decide (∀ p ∈ M.varFinset, some p ∈ Γ.map Item.par)

theorem recipe_of_recipeTestCS {Γ : CSystem sig var Unit} {M : Term sig var ()}
    (h : recipeTestCS Γ M = true) : Recipe Γ M := by
  rw [recipeTestCS, Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1, fun p hp => of_decide_eq_true h.2 p (Finset.mem_coe.mp hp)⟩

/-- **One item's clause, decided**, at the frame built from the prefix. -/
def itemTest (E : List (Rule sig var)) (hsub : SubtermProperty (RuleList.toRules E))
    (θ : Subst sig var var) (pre : CSystem sig var Unit) : Item sig var Unit → Bool
  | .pub _ _ => true
  | .ded x => recipeTestCS pre (θ () x)
  | .eq u v => convDec E hsub (Val.isubst (fo θ pre) u ()) (Val.isubst (fo θ pre) v ())
  | .neq u v => !convDec E hsub (Val.isubst (fo θ pre) u ()) (Val.isubst (fo θ pre) v ())

theorem itemOk_of_itemTest {E : List (Rule sig var)} {hsub : SubtermProperty (RuleList.toRules E)}
    (hconf : Confluent (RuleList.toRules E)) {θ : Subst sig var var} {pre : CSystem sig var Unit}
    {it : Item sig var Unit} (h : itemTest E hsub θ pre it = true) :
    ItemOk (RuleList.toRules E) θ pre it := by
  cases it with
  | pub w t => trivial
  | ded x => exact recipe_of_recipeTestCS h
  | eq u v =>
    intro i
    cases i
    exact (convDec_eq_true hconf).mp h
  | neq u v =>
    intro i hc
    cases i
    simp only [itemTest, Bool.not_eq_true'] at h
    exact (convDec_eq_false hconf).mp h hc

/-- **The clauses along the system**, the prefix growing. -/
def solTestFrom (E : List (Rule sig var)) (hsub : SubtermProperty (RuleList.toRules E))
    (θ : Subst sig var var) : CSystem sig var Unit → CSystem sig var Unit → Bool
  | _, [] => true
  | pre, it :: rest => itemTest E hsub θ pre it && solTestFrom E hsub θ (pre ++ [it]) rest

theorem sol_of_solTestFrom {E : List (Rule sig var)} {hsub : SubtermProperty (RuleList.toRules E)}
    (hconf : Confluent (RuleList.toRules E)) {θ : Subst sig var var} :
    ∀ (pre rest : CSystem sig var Unit),
      solTestFrom E hsub θ pre rest = true → Sol (RuleList.toRules E) pre θ →
        Sol (RuleList.toRules E) (pre ++ rest) θ
  | pre, [], _, hsol => by simpa using hsol
  | pre, it :: rest, h, hsol => by
    rw [solTestFrom, Bool.and_eq_true] at h
    rw [← List.singleton_append, ← List.append_assoc]
    exact sol_of_solTestFrom hconf (pre ++ [it]) rest h.2
      (Sol_snoc.mpr ⟨hsol, itemOk_of_itemTest hconf h.1⟩)

/-- **`θ ⊨ Σ`, decided.** -/
def solTest (E : List (Rule sig var)) (hsub : SubtermProperty (RuleList.toRules E))
    (θ : Subst sig var var) (Γ : CSystem sig var Unit) : Bool :=
  solTestFrom E hsub θ [] Γ

theorem sol_of_solTest {E : List (Rule sig var)} {hsub : SubtermProperty (RuleList.toRules E)}
    (hconf : Confluent (RuleList.toRules E))
    {θ : Subst sig var var} {Γ : CSystem sig var Unit} (h : solTest E hsub θ Γ = true) :
    Sol (RuleList.toRules E) Γ θ := by
  have := sol_of_solTestFrom hconf [] Γ h ⟨_, Runs.nil⟩
  simpa using this

/-! ## Eager frame and solution evaluation

`fo` builds a chain of `updSubst` closures whose values are unforced `Term.subst` thunks, and
`solTestFrom` rebuilds `fo θ pre` at every `.eq`/`.neq` item. Threading a flat association list of
materialized (`forceTerm`) values evaluates both `fo` and `solTest` in a single pass. -/

/-- The frame value map backed by a flat association list of materialized terms. -/
def foLookup (env : List (ℕ × Term sig var ())) :
    ∀ τ : sig.Srt, var τ → Val sig var Unit τ :=
  fun _ x _ => (env.lookup x).getD (.var x)

/-- The same map as a `Subst` on terms. -/
def foSubst (env : List (ℕ × Term sig var ())) : Subst sig var var :=
  fun _ x => (env.lookup x).getD (.var x)

/-- Single-pass materialized frame environment along a chapter-3 system. -/
def foEnv (θ : Subst sig var var) (env : List (ℕ × Term sig var ())) :
    CSystem sig var Unit → List (ℕ × Term sig var ())
  | [] => env
  | .pub w t :: rest =>
    foEnv θ ((w, forceTerm ((t ()).subst (foSubst env))) :: env) rest
  | .ded x :: rest =>
    foEnv θ ((x, forceTerm ((θ () x).subst (foSubst env))) :: env) rest
  | .eq _ _ :: rest => foEnv θ env rest
  | .neq _ _ :: rest => foEnv θ env rest

theorem val_isubst_foLookup (env : List (ℕ × Term sig var ())) (t : Val sig var Unit ()) :
    Val.isubst (foLookup env) t = fun _ => (t ()).subst (foSubst env) := by
  funext i; cases i; rfl

theorem dsubst_foLookup (env : List (ℕ × Term sig var ())) (M : Term sig var ()) :
    dsubst (foLookup env) M = fun _ => M.subst (foSubst env) := by
  funext i; cases i; rfl

theorem foLookup_cons (env : List (ℕ × Term sig var ())) (x : ℕ) (t : Term sig var ()) :
    foLookup ((x, t) :: env) = updSubst (foLookup env) (υ₀ := ()) x (fun _ => t) := by
  funext τ y i
  cases τ; cases i
  simp only [foLookup, List.lookup, updSubst]
  by_cases h : y = x
  · subst h; simp
  · have h' : (y == x) = false := beq_false_of_ne h
    simp [h, h', foLookup]

theorem foLookup_foEnv (θ : Subst sig var var) :
    ∀ (Γ : CSystem sig var Unit) (env : List (ℕ × Term sig var ())),
      foLookup (foEnv θ env Γ) = foFrom θ (foLookup env) Γ
  | [], _ => rfl
  | .pub w t :: rest, env => by
    simp only [foEnv, foFrom]
    rw [foLookup_foEnv θ rest, foLookup_cons, forceTerm_eq, val_isubst_foLookup]
  | .ded x :: rest, env => by
    simp only [foEnv, foFrom]
    rw [foLookup_foEnv θ rest, foLookup_cons, forceTerm_eq, dsubst_foLookup]
  | .eq _ _ :: rest, env => foLookup_foEnv θ rest env
  | .neq _ _ :: rest, env => foLookup_foEnv θ rest env

theorem foLookup_foEnv_nil (θ : Subst sig var var) (Γ : CSystem sig var Unit) :
    foLookup (foEnv θ [] Γ) = fo θ Γ := by
  rw [foLookup_foEnv, fo]
  rfl

/-- Single-pass `solTest` threading the prefix's parameter list and materialized frame. -/
def solTestFastFrom (E : List (Rule sig var)) (hsub : SubtermProperty (RuleList.toRules E))
    (θ : Subst sig var var) (pars : List ℕ) (env : List (ℕ × Term sig var ())) :
    CSystem sig var Unit → Bool
  | [] => true
  | .pub w t :: rest =>
    let val := forceTerm ((t ()).subst (foSubst env))
    solTestFastFrom E hsub θ (w :: pars) ((w, val) :: env) rest
  | .ded x :: rest =>
    let M := forceTerm (θ () x)
    decide (PubTerm M) && decide (∀ p ∈ M.varFinset, p.2 ∈ pars) &&
      let val := forceTerm (M.subst (foSubst env))
      solTestFastFrom E hsub θ pars ((x, val) :: env) rest
  | .eq u v :: rest =>
    let lu := forceTerm ((u ()).subst (foSubst env))
    let lv := forceTerm ((v ()).subst (foSubst env))
    convDec E hsub lu lv && solTestFastFrom E hsub θ pars env rest
  | .neq u v :: rest =>
    let lu := forceTerm ((u ()).subst (foSubst env))
    let lv := forceTerm ((v ()).subst (foSubst env))
    !convDec E hsub lu lv && solTestFastFrom E hsub θ pars env rest

def solTestFast (E : List (Rule sig var)) (hsub : SubtermProperty (RuleList.toRules E))
    (θ : Subst sig var var) (Γ : CSystem sig var Unit) : Bool :=
  solTestFastFrom E hsub θ [] [] Γ

theorem solTestFastFrom_eq (E : List (Rule sig var)) (hsub : SubtermProperty (RuleList.toRules E))
    (θ : Subst sig var var) :
    ∀ (rest pre : CSystem sig var Unit) (pars : List ℕ) (env : List (ℕ × Term sig var ())),
      (∀ p : Sigma var, p.2 ∈ pars ↔ some p ∈ pre.map Item.par) →
      foLookup env = fo θ pre →
      solTestFastFrom E hsub θ pars env rest = solTestFrom E hsub θ pre rest
  | [], _, _, _, _, _ => rfl
  | .pub w t :: rest, pre, pars, env, hpars, hfo => by
    simp only [solTestFastFrom, solTestFrom, itemTest, Bool.true_and]
    refine solTestFastFrom_eq E hsub θ rest (pre ++ [.pub w t]) (w :: pars) _ (fun p => ?_) ?_
    · rcases p with ⟨⟨⟩, n⟩
      simp only [List.mem_cons, List.map_append, List.map_cons, List.map_nil, List.mem_append,
        Item.par, Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and, List.not_mem_nil,
        or_false]
      rw [hpars ⟨(), n⟩, or_comm, eq_comm]
    · rw [foLookup_cons, forceTerm_eq, hfo, fo_append_pub, ← hfo, val_isubst_foLookup]
  | .ded x :: rest, pre, pars, env, hpars, hfo => by
    simp only [solTestFastFrom, solTestFrom, itemTest, recipeTestCS, forceTerm_eq, Bool.and_assoc]
    refine congrArg₂ (· && ·) rfl (congrArg₂ (· && ·) ?_ ?_)
    · refine decide_eq_decide.mpr ⟨fun h p hp => (hpars p).mp (h p hp),
        fun h p hp => (hpars p).mpr (h p hp)⟩
    · refine solTestFastFrom_eq E hsub θ rest (pre ++ [.ded x]) pars _ (fun p => ?_) ?_
      · simp [List.map_append, Item.par, hpars p]
      · rw [foLookup_cons, hfo, fo_append_ded, ← hfo, dsubst_foLookup]
  | .eq u v :: rest, pre, pars, env, hpars, hfo => by
    simp only [solTestFastFrom, solTestFrom, itemTest, forceTerm_eq]
    have hu : (u ()).subst (foSubst env) = Val.isubst (fo θ pre) u () := by
      rw [← hfo, val_isubst_foLookup]
    have hv : (v ()).subst (foSubst env) = Val.isubst (fo θ pre) v () := by
      rw [← hfo, val_isubst_foLookup]
    rw [hu, hv]
    congr 1
    exact solTestFastFrom_eq E hsub θ rest (pre ++ [.eq u v]) pars env
      (fun p => by simp [List.map_append, Item.par, hpars p]) (by rw [fo_append_eq, hfo])
  | .neq u v :: rest, pre, pars, env, hpars, hfo => by
    simp only [solTestFastFrom, solTestFrom, itemTest, forceTerm_eq]
    have hu : (u ()).subst (foSubst env) = Val.isubst (fo θ pre) u () := by
      rw [← hfo, val_isubst_foLookup]
    have hv : (v ()).subst (foSubst env) = Val.isubst (fo θ pre) v () := by
      rw [← hfo, val_isubst_foLookup]
    rw [hu, hv]
    congr 1
    exact solTestFastFrom_eq E hsub θ rest (pre ++ [.neq u v]) pars env
      (fun p => by simp [List.map_append, Item.par, hpars p]) (by rw [fo_append_neq, hfo])

theorem solTestFast_eq (E : List (Rule sig var)) (hsub : SubtermProperty (RuleList.toRules E))
    (θ : Subst sig var var) (Γ : CSystem sig var Unit) :
    solTestFast E hsub θ Γ = solTest E hsub θ Γ :=
  solTestFastFrom_eq E hsub θ Γ [] [] [] (by simp) (by funext τ x i; cases τ; cases i; rfl)

/-- Fast materialized record substitution equal to `recSubst`. -/
def recSubstFast (Λ : XSystem sig var Unit) : Subst sig var var :=
  let base : Subst sig var var := fun _ x => .var x
  rcLookup base (canonRcEnv base [] Λ)

theorem recSubstFast_eq (Λ : XSystem sig var Unit) : recSubstFast Λ = recSubst Λ := by
  simp only [recSubstFast, recSubst]
  rw [rcLookup_canonRcEnv _ Λ [] (dsubstVars sig var Unit)]
  have h0 : rcLookup (fun _ x => Term.var x) [] = fun _ x => Term.var x := by
    funext τ x; cases τ; rfl
  rw [h0]

/-! ## Every equation, decided -/

/-- **A conjunction that fails names a failing member.** -/
theorem exists_eq_false_of_all_eq_false {β : Type} {L : List β} {f : β → Bool}
    (h : L.all f = false) : ∃ x ∈ L, f x = false := by
  obtain ⟨x, hx, hfx⟩ := List.all_eq_false.mp h
  exact ⟨x, hx, Bool.eq_false_iff.mpr hfx⟩

/-- **Every equation of a system is among its pairs.** -/
theorem mem_eqnPairs_of_mem : ∀ {Λ : XSystem sig var Unit} {Zs : List (Sigma var)}
    {M N : Term sig var ()}, XItem.eqn Zs M N ∈ Λ → (Zs, M, N) ∈ eqnPairs Λ
  | [], _, _, _, h => absurd h List.not_mem_nil
  | it :: rest, Zs, M, N, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · rw [eqnPairs]
      exact List.mem_cons_self ..
    · clear h
      cases it with
      | eqn Zs' M' N' => exact List.mem_cons_of_mem _ (mem_eqnPairs_of_mem h')
      | _ => exact mem_eqnPairs_of_mem (Λ := rest) h'

/-- **The equations of the leaf, instantiated by an assignment, in the frame of that assignment read
as a solution of the other system**: the backward half's `hvalid₀`, decided. The binders are left as
they are, the frame not mentioning them. -/
def holdsTest (E : List (Rule sig var)) (hsub : SubtermProperty (RuleList.toRules E))
    (Γ' : CSystem sig var Unit) (W : ∀ τ : sig.Srt, var τ → var τ) (σ : Subst sig var var)
    (Λ : XSystem sig var Unit) : Bool :=
  (eqnPairs Λ).all fun q =>
    convDec E hsub (dsubst (fo (csRead W Γ' σ) Γ') (q.2.1.subst σ) ())
      (dsubst (fo (csRead W Γ' σ) Γ') (q.2.2.subst σ) ())

/-- **And the equation it fails at**, when it fails: the first pair of `eqnPairs` whose two sides
the oracle separates in the other system's frame. This is what the verdict prints, and
`eqnFail?_sound` is what lets it say that the equation *fails there*. -/
def eqnFail? (E : List (Rule sig var)) (hsub : SubtermProperty (RuleList.toRules E))
    (Γ' : CSystem sig var Unit) (W : ∀ τ : sig.Srt, var τ → var τ) (σ : Subst sig var var)
    (Λ : XSystem sig var Unit) :
    Option (List (Sigma var) × Term sig var () × Term sig var ()) :=
  (eqnPairs Λ).find? fun q =>
    !convDec E hsub (dsubst (fo (csRead W Γ' σ) Γ') (q.2.1.subst σ) ())
      (dsubst (fo (csRead W Γ' σ) Γ') (q.2.2.subst σ) ())

/-- Eagerly materialized `holdsTest`, reading a precomputed frame environment `env`. -/
def holdsTestEnv (E : List (Rule sig var)) (hsub : SubtermProperty (RuleList.toRules E))
    (σ : Subst sig var var) (env : List (ℕ × Term sig var ()))
    (Λ : XSystem sig var Unit) : Bool :=
  let f := foSubst env
  (eqnPairs Λ).all fun q =>
    convDec E hsub (forceTerm ((q.2.1.subst σ).subst f)) (forceTerm ((q.2.2.subst σ).subst f))

theorem holdsTestEnv_eq (E : List (Rule sig var)) (hsub : SubtermProperty (RuleList.toRules E))
    (Γ' : CSystem sig var Unit) (W : ∀ τ : sig.Srt, var τ → var τ) (σ : Subst sig var var)
    (Λ : XSystem sig var Unit) :
    holdsTestEnv E hsub σ (foEnv (csRead W Γ' σ) [] Γ') Λ = holdsTest E hsub Γ' W σ Λ := by
  simp only [holdsTestEnv, holdsTest, forceTerm_eq]
  congr 1
  funext q
  have hfo := foLookup_foEnv_nil (csRead W Γ' σ) Γ'
  have h1 : (q.2.1.subst σ).subst (foSubst (foEnv (csRead W Γ' σ) [] Γ')) =
      dsubst (fo (csRead W Γ' σ) Γ') (q.2.1.subst σ) () := by
    rw [← hfo, dsubst_foLookup]
  have h2 : (q.2.2.subst σ).subst (foSubst (foEnv (csRead W Γ' σ) [] Γ')) =
      dsubst (fo (csRead W Γ' σ) Γ') (q.2.2.subst σ) () := by
    rw [← hfo, dsubst_foLookup]
  rw [h1, h2]

/-- Eagerly materialized `eqnFail?`, reading a precomputed frame environment `env`. -/
def eqnFailEnv? (E : List (Rule sig var)) (hsub : SubtermProperty (RuleList.toRules E))
    (σ : Subst sig var var) (env : List (ℕ × Term sig var ()))
    (Λ : XSystem sig var Unit) :
    Option (List (Sigma var) × Term sig var () × Term sig var ()) :=
  let f := foSubst env
  (eqnPairs Λ).find? fun q =>
    !convDec E hsub (forceTerm ((q.2.1.subst σ).subst f)) (forceTerm ((q.2.2.subst σ).subst f))

theorem eqnFailEnv?_eq (E : List (Rule sig var)) (hsub : SubtermProperty (RuleList.toRules E))
    (Γ' : CSystem sig var Unit) (W : ∀ τ : sig.Srt, var τ → var τ) (σ : Subst sig var var)
    (Λ : XSystem sig var Unit) :
    eqnFailEnv? E hsub σ (foEnv (csRead W Γ' σ) [] Γ') Λ = eqnFail? E hsub Γ' W σ Λ := by
  simp only [eqnFailEnv?, eqnFail?, forceTerm_eq]
  congr 1
  funext q
  have hfo := foLookup_foEnv_nil (csRead W Γ' σ) Γ'
  have h1 : (q.2.1.subst σ).subst (foSubst (foEnv (csRead W Γ' σ) [] Γ')) =
      dsubst (fo (csRead W Γ' σ) Γ') (q.2.1.subst σ) () := by
    rw [← hfo, dsubst_foLookup]
  have h2 : (q.2.2.subst σ).subst (foSubst (foEnv (csRead W Γ' σ) [] Γ')) =
      dsubst (fo (csRead W Γ' σ) Γ') (q.2.2.subst σ) () := by
    rw [← hfo, dsubst_foLookup]
  rw [h1, h2]

theorem eqnFail?_sound {E : List (Rule sig var)} {hsub : SubtermProperty (RuleList.toRules E)}
    (hconf : Confluent (RuleList.toRules E))
    {Γ' : CSystem sig var Unit} {W : ∀ τ : sig.Srt, var τ → var τ} {σ : Subst sig var var}
    {Λ : XSystem sig var Unit} {Zs : List (Sigma var)} {M N : Term sig var ()}
    (h : eqnFail? E hsub Γ' W σ Λ = some (Zs, M, N)) :
    XItem.eqn Zs M N ∈ Λ ∧
      ¬ Val.Eqv (RuleList.toRules E) (dsubst (fo (csRead W Γ' σ) Γ') (M.subst σ))
        (dsubst (fo (csRead W Γ' σ) Γ') (N.subst σ)) := by
  have hmem := List.mem_of_find?_eq_some h
  have hfail := List.find?_some h
  refine ⟨mem_eqnPairs hmem, fun hc => ?_⟩
  rw [Bool.not_eq_true'] at hfail
  exact (convDec_eq_false hconf).mp hfail (hc ())

theorem valid_of_holdsTest {E : List (Rule sig var)} {hsub : SubtermProperty (RuleList.toRules E)}
    (hconf : Confluent (RuleList.toRules E))
    {Γ' : CSystem sig var Unit} {W : ∀ τ : sig.Srt, var τ → var τ} {σ : Subst sig var var}
    {Λ : XSystem sig var Unit} (h : holdsTest E hsub Γ' W σ Λ = true) :
    ∀ (Zs : List (Sigma var)) (τ : sig.Srt) (M N : Term sig var τ), XItem.eqn Zs M N ∈ Λ →
      Val.Eqv (RuleList.toRules E) (dsubst (fo (csRead W Γ' σ) Γ') (M.subst σ))
        (dsubst (fo (csRead W Γ' σ) Γ') (N.subst σ)) := by
  intro Zs τ M N hmem i
  cases i
  cases τ
  exact (convDec_eq_true hconf).mp (List.all_eq_true.mp h _ (mem_eqnPairs_of_mem hmem))

/-! ## The variables of a frame

A frame's values mention the variables of the system's own values, those of the recipes at its
constraints, and — at a variable the system does not bind — the variable itself. This is what makes
a fresh binder absent from the frame (`FrameFresh`).
-/

/-- A `know` item of the encoding of a chapter-3 system carries one of its published values. -/
theorem exists_pub_of_mem_ofCSystem_know {S : Signature} {α : S.Srt → Type} {ι : Type}
    {Γ : CSystem S α ι} {τ : S.Srt} {M : Term S α τ}
    {t : Val S α ι τ} (h : XItem.know M t ∈ ofCSystem Γ) : ∃ w : α τ, Item.pub w t ∈ Γ := by
  obtain ⟨it, hit, hmem⟩ := List.mem_flatMap.mp h
  cases it with
  | pub w u =>
    simp only [ofItem, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with heq | heq
    · cases heq
    · rw [XItem.know.injEq] at heq
      obtain ⟨rfl, -, ht⟩ := heq
      exact ⟨w, by rw [eq_of_heq ht]; exact hit⟩
  | ded x => simp [ofItem] at hmem
  | eq u v => simp [ofItem] at hmem
  | neq u v => simp [ofItem] at hmem

section FrameVars

variable {S : Signature} {α : S.Srt → Type} {ι : Type} [DecidableEq (Sigma α)]

theorem fo_vars_cases {P : Sigma α → Prop} (θ : Subst S α α) : ∀ (Γ : CSystem S α ι),
    (∀ (τ : S.Srt) (w : α τ) (t : Val S α ι τ), Item.pub w t ∈ Γ →
      ∀ i : ι, ∀ q ∈ (t i).varFinset, P q) →
    (∀ (τ : S.Srt) (z : α τ), (⟨τ, z⟩ : Sigma α) ∈ csDed Γ → ∀ q ∈ (θ τ z).varFinset, P q) →
    ∀ (τ : S.Srt) (y : α τ) (i : ι), ∀ q ∈ (fo θ Γ τ y i).varFinset, P q ∨ q = ⟨τ, y⟩ := by
  intro Γ
  induction Γ using List.reverseRecOn with
  | nil =>
    intro _ _ τ y i q hq
    rw [fo_nil] at hq
    simp only [dsubstVars, Term.varFinset_var, Finset.mem_singleton] at hq
    exact Or.inr hq
  | append_singleton Γ it ih =>
    intro hpub hded τ y i q hq
    have hpub' : ∀ (τ : S.Srt) (w : α τ) (t : Val S α ι τ), Item.pub w t ∈ Γ →
        ∀ i : ι, ∀ q ∈ (t i).varFinset, P q :=
      fun τ w t ht => hpub τ w t (List.mem_append_left _ ht)
    have hded' : ∀ (τ : S.Srt) (z : α τ), (⟨τ, z⟩ : Sigma α) ∈ csDed Γ →
        ∀ q ∈ (θ τ z).varFinset, P q :=
      fun τ z hz => hded τ z (by rw [csDed_append]; exact Or.inl hz)
    have ih' := ih hpub' hded'
    cases it with
    | pub w t =>
      rw [fo_append_pub] at hq
      by_cases hy : (⟨τ, y⟩ : Sigma α) = ⟨_, w⟩
      · obtain ⟨rfl, hyw⟩ := Sigma.mk.inj_iff.mp hy
        rw [eq_of_heq hyw, updSubst_self] at hq
        simp only [Val.isubst, Term.varFinset_subst, Finset.mem_biUnion] at hq
        obtain ⟨r, hr, hq⟩ := hq
        rcases ih' r.1 r.2 i q hq with h | rfl
        · exact Or.inl h
        · exact Or.inl (hpub _ w t (List.mem_append_right _ (List.mem_singleton_self _)) i r hr)
      · rw [updSubst_of_ne _ _ _ _ hy] at hq
        exact ih' τ y i q hq
    | ded x =>
      rw [fo_append_ded] at hq
      by_cases hy : (⟨τ, y⟩ : Sigma α) = ⟨_, x⟩
      · obtain ⟨rfl, hyx⟩ := Sigma.mk.inj_iff.mp hy
        rw [eq_of_heq hyx, updSubst_self] at hq
        simp only [dsubst, Term.varFinset_subst, Finset.mem_biUnion] at hq
        obtain ⟨r, hr, hq⟩ := hq
        rcases ih' r.1 r.2 i q hq with h | rfl
        · exact Or.inl h
        · exact Or.inl (hded _ x (by rw [csDed_append, csDed_ded]; exact Or.inr rfl) r hr)
      · rw [updSubst_of_ne _ _ _ _ hy] at hq
        exact ih' τ y i q hq
    | eq u v =>
      rw [fo_append_eq] at hq
      exact ih' τ y i q hq
    | neq u v =>
      rw [fo_append_neq] at hq
      exact ih' τ y i q hq

end FrameVars

/-! ## Renamed equations under the record substitution

The equations appended to the leaf are its own and the pending ones, α-renamed and read under the
leaf's record substitution. Each is legal at the end of the stripped leaf: a free variable of the
equation is a parameter, a constraint's variable or a resolved one (`PendOk`), and the renaming
fixes it, so the records substitute a recipe over the parameters and constraints for it; a binder
is fresh, so the records leave it alone.
-/

section Positions

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-- A member of the right-hand list of a `Forall₂` is related to some member of the left. -/
theorem forall₂_mem_right {β γ : Type} {Rel : β → γ → Prop} :
    ∀ {l₁ : List β} {l₂ : List γ}, List.Forall₂ Rel l₁ l₂ → ∀ b ∈ l₂, ∃ a ∈ l₁, Rel a b
  | _, _, .nil, _, hb => absurd hb List.not_mem_nil
  | _, _, .cons hab htl, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨a, ha, h⟩ := forall₂_mem_right htl b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

/-- A second-order variable named by an item of the system is a constraint's or a resolved one. -/
theorem mem_xSoDom_of_soVar {Λ : XSystem S α ι} {it : XItem S α ι} (hit : it ∈ Λ) {p : Sigma α}
    (h : XItem.soVar it = some p) : p ∈ xSoDom Λ := by
  cases it with
  | ded X t => exact Or.inl (List.mem_map.mpr ⟨_, hit, h⟩)
  | solSo X M => exact Or.inr (List.mem_map.mpr ⟨_, hit, h⟩)
  | _ => cases h

/-- A position in the system is a position in its strip, the item not being an equation. -/
theorem xSoAt_xCore {Λ : XSystem S α ι} {V : Set (Sigma α)} {p : Sigma α} (h : XSoAt V p Λ) :
    XSoAt V p (xCore Λ) := by
  obtain ⟨Λ₁, jt, Λ₂, rfl, hso, hsub⟩ := xSoAt_dec h
  have hne : ¬ XItem.IsEqn jt := fun he => by
    obtain ⟨Zs, τ, M, N, rfl⟩ := he.exists
    cases hso
  rw [xCore_append, xCore_cons_of_not_eqn hne]
  exact xSoAt_of_dec hso (by rw [xPars_xCore]; exact hsub)

/-- The records of `σ` resolve bound variables. -/
theorem xSolvedSo_subset_xBound (Λ : XSystem S α ι) : xSolvedSo Λ ⊆ xBound Λ := fun p hp => by
  obtain ⟨it, hit, hs⟩ := List.mem_map.mp hp
  exact List.mem_map.mpr ⟨it, hit, Compute.XItem.bound_of_solvedSo hs⟩

end Positions

section Renamed

variable {S : Signature} {α : S.Srt → Type} {ι : Type} [Kinds S] [DecidableEq (Sigma α)]

theorem recipeIn_ren_recSubst {Λ : XSystem S α ι} (hwf : XSysWF Λ) {Zs : List (Sigma α)}
    {ζ : Ren S α} {τ : S.Srt} {T : Term S α τ} (hT : RecipeIn (xKeep Λ ∪ {p | p ∈ Zs}) T)
    (hfix : ∀ p ∈ T.varFinset, p ∉ Zs → ζ p.1 p.2 = p.2)
    (hfresh : ∀ p ∈ Zs, (⟨p.1, ζ p.1 p.2⟩ : Sigma α) ∉ xVars Λ) :
    RecipeIn (xPars Λ ∪ xDed Λ ∪ {q | q ∈ Zs.map fun p : Sigma α => (⟨p.1, ζ p.1 p.2⟩ : Sigma α)})
      ((T.subst ζ.toSubst).subst (recSubst Λ)) := by
  refine ⟨(pubTerm_ren ζ hT.1).subst fun υ w => ?_, fun q hq => ?_⟩
  · by_cases hw : (⟨υ, w⟩ : Sigma α) ∈ xSolvedSo Λ
    · exact (recSubst_recipeIn hwf υ w (Or.inr hw)).1
    · rw [recSubst_of_not_mem hw]
      exact Specification.pubTerm_var w
  · rw [Finset.mem_coe, Term.varFinset_subst, Finset.mem_biUnion] at hq
    obtain ⟨y, hy, hq⟩ := hq
    rw [Term.varFinset_subst, Finset.mem_biUnion] at hy
    obtain ⟨p, hp, hy⟩ := hy
    rw [Ren.toSubst_apply, Term.varFinset_var, Finset.mem_singleton] at hy
    subst hy
    by_cases hpZ : p ∈ Zs
    · have hnot : (⟨p.1, ζ p.1 p.2⟩ : Sigma α) ∉ xSolvedSo Λ :=
        fun hc => hfresh p hpZ (xSoDom_subset_xVars Λ (Or.inr hc))
      rw [recSubst_of_not_mem hnot, Term.varFinset_var, Finset.mem_singleton] at hq
      subst hq
      exact Or.inr (List.mem_map.mpr ⟨p, hpZ, rfl⟩)
    · rw [hfix p hp hpZ] at hq
      have hkeep : p ∈ xKeep Λ := (hT.2 (Finset.mem_coe.mpr hp)).resolve_right hpZ
      have hkeep' : (⟨p.1, p.2⟩ : Sigma α) ∈ xPars Λ ∪ xDed Λ ∪ xSolvedSo Λ := by
        rcases hkeep with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      exact Or.inl ((recSubst_recipeIn hwf p.1 p.2 hkeep').2 (Finset.mem_coe.mpr hq))

/-- **A pending-legal equation's fresh α-variant, under the records, is legal at the end of the
system**, and its binders are new. -/
theorem recipesOk_alpha_recSubst {Λ : XSystem S α ι} (hwf : XSysWF Λ) {e₀ e' : XItem S α ι}
    (hpend : PendOk Λ e₀) (hα : AlphaEqn e₀ e')
    (hfresh : ∀ Zs' : List (Sigma α), e'.binderList = some Zs' → ∀ z ∈ Zs', z ∉ xVars Λ) :
    ∃ (Zs' : List (Sigma α)) (τ : S.Srt) (M' N' : Term S α τ),
      XItem.substSo (recSubst Λ) e' = XItem.eqn Zs' M' N' ∧
      RecipeIn (xPars Λ ∪ xDed Λ ∪ {p | p ∈ Zs'}) M' ∧
      RecipeIn (xPars Λ ∪ xDed Λ ∪ {p | p ∈ Zs'}) N' ∧ ∀ z ∈ Zs', z ∉ xIntro Λ := by
  obtain ⟨Zs, τ, M, N, rfl, hM, hN⟩ := hpend
  obtain ⟨Zs₁, τ₁, M₁, N₁, ζ, ζ', heq, -, hfix, rfl⟩ := hα
  cases heq
  have hfr : ∀ p ∈ Zs, (⟨p.1, ζ p.1 p.2⟩ : Sigma α) ∉ xVars Λ := fun p hp =>
    hfresh _ rfl _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  refine ⟨_, τ, _, _, rfl, recipeIn_ren_recSubst hwf hM (fun p hp hpZ => ?_) hfr,
    recipeIn_ren_recSubst hwf hN (fun p hp hpZ => ?_) hfr, fun z hz hc => ?_⟩
  · exact hfix p ⟨Or.inl (Finset.mem_coe.mpr hp), hpZ⟩
  · exact hfix p ⟨Or.inr (Finset.mem_coe.mpr hp), hpZ⟩
  · exact hfresh _ rfl z hz (mem_xVars_of_mem_xIntro hc)

end Renamed

/-! ## The leaf the verdict tests -/

section LeafSys

variable {Λ P : XSystem sig var Unit} {Γ' : CSystem sig var Unit}

/-- **The base of the renaming**: above the leaf, the pending equations and the other system. -/
def leafBase (Λ P : XSystem sig var Unit) (Γ' : CSystem sig var Unit) : ℕ :=
  varBound (xVarsFinset Λ ∪ xVarsFinset P ∪ xVarsFinset (ofCSystem Γ'))

theorem lt_leafBase_of_mem_leaf {p : Sigma var} (hp : p ∈ xVars Λ) : p.2 < leafBase Λ P Γ' :=
  lt_varBound (Finset.mem_union_left _ (Finset.mem_union_left _ (mem_xVarsFinset.mpr hp)))

theorem lt_leafBase_of_mem_pending {p : Sigma var} (hp : p ∈ xVars P) : p.2 < leafBase Λ P Γ' :=
  lt_varBound (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_xVarsFinset.mpr hp)))

theorem lt_leafBase_of_mem_other {p : Sigma var} (hp : p ∈ xVars (ofCSystem Γ')) :
    p.2 < leafBase Λ P Γ' :=
  lt_varBound (Finset.mem_union_right _ (mem_xVarsFinset.mpr hp))

/-- **The equations the verdict reads**: the leaf's own and the pending ones, α-renamed — the
leaf's own into the blocks at the base, the pending ones into the blocks after them, so that the
two parts can be told apart: a failure at either is a refutation (`Tool/Refute.lean`), read at the
leaf for one of its own equations and at the pruned twin for a pending one. -/
def leafEqns (Λ P : XSystem sig var Unit) (Γ' : CSystem sig var Unit) : XSystem sig var Unit :=
  alphaListFrom (leafBase Λ P Γ') (xEqns Λ) ++
    alphaListFrom (leafBase Λ P Γ' + widthSum (xEqns Λ)) P

/-- **The system the verdict tests**: the stripped leaf with the renamed equations appended under
its record substitution. -/
def leafSys (Λ P : XSystem sig var Unit) (Γ' : CSystem sig var Unit) : XSystem sig var Unit :=
  xCore Λ ++ xSubstSo (recSubst (xCore Λ)) (leafEqns Λ P Γ')

/-- The leaf's own equations as the verdict reads them. -/
def leafOwn (Λ P : XSystem sig var Unit) (Γ' : CSystem sig var Unit) : XSystem sig var Unit :=
  xSubstSo (recSubst (xCore Λ)) (alphaListFrom (leafBase Λ P Γ') (xEqns Λ))

/-- And the pending ones. -/
def leafPend (Λ P : XSystem sig var Unit) (Γ' : CSystem sig var Unit) : XSystem sig var Unit :=
  xSubstSo (recSubst (xCore Λ)) (alphaListFrom (leafBase Λ P Γ' + widthSum (xEqns Λ)) P)

theorem leafSys_eq (Λ P : XSystem sig var Unit) (Γ' : CSystem sig var Unit) :
    leafSys Λ P Γ' = xCore Λ ++ (leafOwn Λ P Γ' ++ leafPend Λ P Γ') := by
  rw [leafSys, leafEqns, leafOwn, leafPend, xSubstSo, List.map_append]
  rfl

/-- Every variable of the equations to rename lies below the base. -/
theorem belowBase_leaf : BelowBase (leafBase Λ P Γ') (xEqns Λ ++ P) := by
  intro e he Zs M N heq
  subst heq
  have hmem : ∀ q ∈ xVars [XItem.eqn Zs M N], q.2 < leafBase Λ P Γ' := fun q hq => by
    have hsub : xVars [(XItem.eqn Zs M N : XItem sig var Unit)] ⊆ xVars Λ ∪ xVars P := by
      intro r hr
      rcases List.mem_append.mp he with he | he
      · exact Or.inl (xVars_mono (fun it hit => by
          rw [List.mem_singleton] at hit; rw [hit]; exact (mem_xEqns.mp he).1) hr)
      · exact Or.inr (xVars_mono (fun it hit => by
          rw [List.mem_singleton] at hit; rw [hit]; exact he) hr)
    rcases hsub hq with h | h
    · exact lt_leafBase_of_mem_leaf h
    · exact lt_leafBase_of_mem_pending h
  refine ⟨fun z hz => hmem z ?_, fun p hp => hmem p ?_, fun p hp => hmem p ?_⟩
  · exact mem_xVars_of_mem_xIntro (mem_xIntro_of_mem (List.mem_singleton_self _)
      (by rw [XItem.intro_eqn]; exact hz))
  · exact mem_xVars_of_mem_recipeVars (List.mem_singleton_self _) (Or.inl (Finset.mem_coe.mpr hp))
  · exact mem_xVars_of_mem_recipeVars (List.mem_singleton_self _) (Or.inr (Finset.mem_coe.mpr hp))

theorem belowBase_own : BelowBase (leafBase Λ P Γ') (xEqns Λ) :=
  fun e he => belowBase_leaf (P := P) e (List.mem_append_left _ he)

theorem belowBase_pend : BelowBase (leafBase Λ P Γ' + widthSum (xEqns Λ)) P :=
  BelowBase.mono (Nat.le_add_right _ _)
    (fun e he => belowBase_leaf (Λ := Λ) e (List.mem_append_right _ he))

variable (hP : ∀ e ∈ P, XItem.IsEqn e)
include hP

theorem isEqn_of_mem_eqnsAll {e : XItem sig var Unit} (he : e ∈ xEqns Λ ++ P) : XItem.IsEqn e :=
  (List.mem_append.mp he).elim isEqn_of_mem_xEqns (hP e)

theorem forall₂_leafEqns : List.Forall₂ AlphaEqn (xEqns Λ ++ P) (leafEqns Λ P Γ') :=
  forall₂_append (forall₂_alphaListFrom _ (fun _ he => isEqn_of_mem_xEqns he) belowBase_own)
    (forall₂_alphaListFrom _ hP belowBase_pend)

theorem isEqn_of_mem_leafEqns {e : XItem sig var Unit} (he : e ∈ leafEqns Λ P Γ') :
    XItem.IsEqn e := by
  rcases List.mem_append.mp he with he | he
  · exact isEqn_of_mem_alphaListFrom _ (fun _ he => isEqn_of_mem_xEqns he) e he
  · exact isEqn_of_mem_alphaListFrom _ hP e he

theorem leafEqns_binders_ge {e : XItem sig var Unit} (he : e ∈ leafEqns Λ P Γ')
    {Zs : List (Sigma var)} (hZs : e.binderList = some Zs) : ∀ z ∈ Zs, leafBase Λ P Γ' ≤ z.2 := by
  rcases List.mem_append.mp he with he | he
  · exact alphaListFrom_binders_ge _ (fun _ he => isEqn_of_mem_xEqns he) e he Zs hZs
  · exact fun z hz => le_trans (Nat.le_add_right _ _)
      (alphaListFrom_binders_ge _ hP e he Zs hZs z hz)

/-- **The renamed equations have pairwise disjoint binders**: within each part by the renaming,
across the two parts by the blocks of the second lying past those of the first. -/
theorem leafEqns_pairwise : (leafEqns Λ P Γ').Pairwise (fun e e' =>
    ∀ Zs Zs' : List (Sigma var), e.binderList = some Zs → e'.binderList = some Zs' →
      ∀ z ∈ Zs', z ∉ Zs) := by
  refine List.pairwise_append.mpr ⟨alphaListFrom_pairwise _ fun _ he => isEqn_of_mem_xEqns he,
    alphaListFrom_pairwise _ hP, fun a ha b hb Zs Zs' hZs hZs' z hz hzZs => ?_⟩
  have h1 := alphaListFrom_binders_lt _ (fun _ he => isEqn_of_mem_xEqns he) a ha Zs hZs z hzZs
  have h2 := alphaListFrom_binders_ge _ hP b hb Zs' hZs' z hz
  exact absurd h1 (Nat.not_lt.mpr h2)

/-- **The renamed binders are fresh for the leaf.** -/
theorem leafEqns_binders_not_mem {e : XItem sig var Unit} (he : e ∈ leafEqns Λ P Γ')
    {Zs : List (Sigma var)} (hZs : e.binderList = some Zs) : ∀ z ∈ Zs, z ∉ xVars (xCore Λ) :=
  fun z hz hc => absurd (lt_leafBase_of_mem_leaf (P := P) (Γ' := Γ') (xVars_xCore_subset Λ hc))
    (Nat.not_lt.mpr (leafEqns_binders_ge hP he hZs z hz))

theorem isEqn_of_mem_leafSys_eqns {e : XItem sig var Unit}
    (he : e ∈ xSubstSo (recSubst (xCore Λ)) (leafEqns Λ P Γ')) : XItem.IsEqn e := by
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  exact XItem.IsEqn.substSo (isEqn_of_mem_leafEqns hP he')

/-- **The tested system records what the leaf records and nothing more**: it is the leaf stripped
of its equations, with those equations put back, and an equation records no value. This is why the
bound on the leaf's dag is a bound on the assignment the verdict tests. -/
theorem xSolVals_leafSys_subset : xSolVals (leafSys Λ P Γ') ⊆ xSolVals Λ := by
  rintro q ⟨y, hy⟩
  rw [leafSys, List.mem_append] at hy
  rcases hy with h | h
  · exact ⟨y, (mem_xCore.mp h).1⟩
  · exact absurd (isEqn_of_mem_leafSys_eqns hP h) (by simp [XItem.IsEqn])

/-- **And its values' symbols are the leaf's**, by the same reading: an equation carries no value,
so a symbol of a value of the tested system is a symbol of a value of the leaf. -/
theorem xValOccursOp_leafSys {f : sig.Op} (h : xValOccursOp f (leafSys Λ P Γ')) :
    xValOccursOp f Λ := by
  obtain ⟨it, hit, hf⟩ := h
  rw [leafSys, List.mem_append] at hit
  rcases hit with hit | hit
  · exact ⟨it, (mem_xCore.mp hit).1, hf⟩
  · obtain ⟨Zs, υ, M, N, rfl⟩ := (isEqn_of_mem_leafSys_eqns hP hit).exists
    exact absurd hf (by simp [XItem.ValOccursOp])

/-- **An equation of the tested system has binders at or above the base.** -/
theorem binders_ge_of_mem_leafSys {Zs : List (Sigma var)} {M N : Term sig var ()}
    (h : XItem.eqn Zs M N ∈ leafSys Λ P Γ') : ∀ z ∈ Zs, leafBase Λ P Γ' ≤ z.2 := by
  rcases List.mem_append.mp h with h | h
  · exact absurd (mem_xCore.mp h).2 fun hc => hc trivial
  · obtain ⟨M₁, N₁, hmem, -, -⟩ := exists_eqn_of_mem_xSubstSo h
    exact leafEqns_binders_ge hP hmem rfl

theorem xPars_leafSys : xPars (leafSys Λ P Γ') = xPars Λ := by
  rw [leafSys, xPars_append, xPars_eqns (fun _ he => isEqn_of_mem_leafSys_eqns hP he),
    Set.union_empty, xPars_xCore]

/-- **The tested system is well formed.** -/
theorem xSysWF_leafSys (hwf : XSysWF Λ) (hPok : ∀ e ∈ P, PendOk Λ e) :
    XSysWF (leafSys Λ P Γ') := by
  refine xSysWF_append_eqns (xSysWF_xCore hwf) _ (fun e he => ?_) ?_
  · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    obtain ⟨e₀, he₀, hα⟩ := forall₂_mem_right (forall₂_leafEqns hP) e' he'
    have hpend : PendOk (xCore Λ) e₀ := by
      rcases List.mem_append.mp he₀ with h | h
      · exact pendOk_xCore_of_mem_xEqns hwf h
      · exact (hPok e₀ h).mono (by rw [xKeep_xCore])
    exact recipesOk_alpha_recSubst (xSysWF_xCore hwf) hpend hα
      fun Zs' hZs' => leafEqns_binders_not_mem hP he' hZs'
  · refine List.Pairwise.map _ (fun a b hab Zs Zs' h1 h2 => hab Zs Zs' ?_ ?_)
      (leafEqns_pairwise hP)
    · rwa [XItem.binderList_substSo] at h1
    · rwa [XItem.binderList_substSo] at h2

/-- **And resolved**, if the leaf is. -/
theorem xResolved_leafSys {E R : Rules sig var} (hres : XResolved E R Λ) :
    XResolved E R (leafSys Λ P Γ') :=
  xResolved_append_eqns (xResolved_xCore hres) fun _ he => isEqn_of_mem_leafSys_eqns hP he

/-- **And its kinds are separated**, the new binders lying above the leaf's variables. -/
theorem sep_leafSys (hsep : ∀ p ∈ xValVars Λ, p ∉ xIntro Λ) :
    ∀ p ∈ xValVars (leafSys Λ P Γ'), p ∉ xIntro (leafSys Λ P Γ') := by
  intro p hp hc
  rw [leafSys, xValVars_append, xValVars_eqns (fun _ he => isEqn_of_mem_leafSys_eqns hP he),
    Set.union_empty, xValVars_xCore] at hp
  rw [leafSys, xIntro_append] at hc
  rcases hc with hc | hc
  · exact sep_xCore hsep p (by rwa [xValVars_xCore]) hc
  · obtain ⟨e, he, hpe⟩ := Set.mem_iUnion₂.mp hc
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    obtain ⟨Zs, τ, M, N, rfl⟩ := (isEqn_of_mem_leafEqns hP he').exists
    change p ∈ XItem.intro (XItem.eqn Zs (M.subst _) (N.subst _)) at hpe
    rw [XItem.intro_eqn] at hpe
    exact absurd (lt_leafBase_of_mem_leaf (P := P) (Γ' := Γ') (mem_xVars_of_mem_xValVars hp))
      (Nat.not_lt.mpr (leafEqns_binders_ge hP he' rfl p hpe))

/-- **The kinds test holds at the tested system**: it is well formed, pre-resolved, and its kinds
are separated (`kindsTest_of_wf`). So the leaf test never stops there. -/
theorem kindsTest_leafSys {E R : Rules sig var} (hwf : XSysWF Λ) (hPok : ∀ e ∈ P, PendOk Λ e)
    (hres : XResolved E R Λ) (hsep : ∀ p ∈ xValVars Λ, p ∉ xIntro Λ) :
    kindsTest (leafSys Λ P Γ') = true :=
  kindsTest_of_wf (xSysWF_leafSys hP hwf hPok) (xResolved_leafSys hP hres).pre
    (sep_leafSys hP hsep)

/-- **A constraint's or resolved variable of the leaf is a second-order variable of the tested
system.** -/
theorem mem_xSoVars_leafSys (hsep : ∀ p ∈ xValVars Λ, p ∉ xIntro Λ) {p : Sigma var}
    (hp : p ∈ xSoDom Λ) : p ∈ xSoVars (leafSys Λ P Γ') := by
  refine xSoVars_subset_append_eqns (fun _ he => isEqn_of_mem_leafSys_eqns hP he) ⟨?_, ?_⟩
  · rcases hp with hp | hp
    · exact Or.inl (by rwa [xDed_xCore])
    · exact Or.inr (Or.inl (by rwa [xSolvedSo_xCore]))
  · rw [xValVars_xCore]
    intro hval
    refine hsep p hval (xBound_subset_xIntro Λ ?_)
    rcases hp with hp | hp
    · exact xDed_subset_xBound Λ hp
    · exact xSolvedSo_subset_xBound Λ hp

end LeafSys

/-! ## The encoding of a chapter-3 system, three more readings -/

section Encoding

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

theorem mem_ofCSystem_know_of_pub {Γ : CSystem S α ι} {τ : S.Srt} {w : α τ} {t : Val S α ι τ}
    (h : Item.pub w t ∈ Γ) : XItem.know (Term.var w) t ∈ ofCSystem Γ :=
  List.mem_flatMap.mpr ⟨_, h, by simp [ofItem]⟩

theorem mem_ofCSystem_eq {Γ : CSystem S α ι} {τ : S.Srt} {u v : Val S α ι τ}
    (h : Item.eq u v ∈ Γ) : XItem.eq u v ∈ ofCSystem Γ :=
  List.mem_flatMap.mpr ⟨_, h, by simp [ofItem]⟩

theorem mem_xValVars_ofCSystem_of_pub [DecidableEq (Sigma α)] {Γ : CSystem S α ι} {τ : S.Srt}
    {w : α τ} {t : Val S α ι τ} (h : Item.pub w t ∈ Γ) (i : ι) {r : Sigma α}
    (hr : r ∈ (t i).varFinset) : r ∈ xValVars (ofCSystem Γ) :=
  Set.mem_biUnion (mem_ofCSystem_know_of_pub h)
    (show r ∈ Val.vars t from Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hr⟩)

/-- **The encoding resolves nothing.** -/
theorem xSolvedSo_ofCSystemW {W : ∀ τ : S.Srt, α τ → α τ} (Γ : CSystem S α ι) :
    xSolvedSo (ofCSystemW W Γ) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
  obtain ⟨it, hit, hs⟩ := List.mem_map.mp hp
  obtain ⟨jt, -, hmem⟩ := List.mem_flatMap.mp hit
  cases jt with
  | pub w t =>
    simp only [ofItemW, ofItem, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> cases hs
  | ded x =>
    simp only [ofItemW, List.mem_singleton] at hmem
    subst hmem
    cases hs
  | eq u v =>
    simp only [ofItemW, ofItem, List.mem_singleton] at hmem
    subst hmem
    cases hs
  | neq u v =>
    simp only [ofItemW, ofItem, List.mem_singleton] at hmem
    subst hmem
    cases hs

end Encoding

/-! ## The verdict at one leaf -/

/-- **The leaf test**: §4.1's kinds separated at the tested system, its canonical solution — with
constants new in the other system too — read as a solution of the other system solving it, and every
equation holding under it in that system's frame, the leaf's own equations and the pending ones
tested apart. `false` records a failure of the solution test or at one of the equations, the leaf's
own or a pending one — a refutation either way (`Tool/Refute.lean`). The kinds test never fails at
a leaf of the search (`kindsTest_leaf`). -/
def leafIncl (E : List (Rule sig var)) (hsub : SubtermProperty (RuleList.toRules E))
    (Γ' : CSystem sig var Unit) (W : ∀ τ : sig.Srt, var τ → var τ) (Λ P : XSystem sig var Unit) :
    Bool :=
  let core := xCore Λ
  let eqns := xEqns Λ
  let base := leafBase Λ P Γ'
  let rEnv := canonRcEnv (fun _ x => .var x) [] core
  let rsub := rcLookup (fun _ x => .var x) rEnv
  let own := xSubstSo rsub (alphaListFrom base eqns)
  let pend := xSubstSo rsub (alphaListFrom (base + widthSum eqns) P)
  let sys := core ++ (own ++ pend)
  if _hk : kindsTest sys = true then
    let tbl := mkCanonRcTable sys E (xOpFinset (ofCSystem Γ'))
    let σ := tbl.apply
    let θ := csRead W Γ' σ
    let env := foEnv θ [] Γ'
    solTestFast E hsub θ Γ' &&
      holdsTestEnv E hsub σ env own &&
      holdsTestEnv E hsub σ env pend
  else false

theorem leafIncl_eq_true {E : List (Rule sig var)} {hsub : SubtermProperty (RuleList.toRules E)}
    {Γ' : CSystem sig var Unit} {W : ∀ τ : sig.Srt, var τ → var τ} {Λ P : XSystem sig var Unit}
    (h : leafIncl E hsub Γ' W Λ P = true) :
    ∃ hk : kindsTest (leafSys Λ P Γ') = true,
      solTest E hsub
        (csRead W Γ' (canonSol (leafSys Λ P Γ') E hk (xOpFinset (ofCSystem Γ'))).1) Γ' = true ∧
      holdsTest E hsub Γ' W (canonSol (leafSys Λ P Γ') E hk (xOpFinset (ofCSystem Γ'))).1
        (leafOwn Λ P Γ') = true ∧
      holdsTest E hsub Γ' W (canonSol (leafSys Λ P Γ') E hk (xOpFinset (ofCSystem Γ'))).1
        (leafPend Λ P Γ') = true := by
  unfold leafIncl at h
  dsimp only at h
  have hr : rcLookup (fun _ x => Term.var x) (canonRcEnv (fun _ x => Term.var x) [] (xCore Λ)) =
      recSubst (xCore Λ) := recSubstFast_eq (xCore Λ)
  rw [hr] at h
  have hown : xSubstSo (recSubst (xCore Λ)) (alphaListFrom (leafBase Λ P Γ') (xEqns Λ)) =
      leafOwn Λ P Γ' := rfl
  have hpend : xSubstSo (recSubst (xCore Λ))
      (alphaListFrom (leafBase Λ P Γ' + widthSum (xEqns Λ)) P) = leafPend Λ P Γ' := rfl
  rw [hown, hpend, ← leafSys_eq] at h
  split at h
  case isTrue hk =>
    rw [mkCanonRcTable_apply_eq _ E hk (xOpFinset (ofCSystem Γ')), solTestFast_eq, holdsTestEnv_eq,
      holdsTestEnv_eq, Bool.and_eq_true, Bool.and_eq_true] at h
    exact ⟨hk, h.1.1, h.1.2, h.2⟩
  case isFalse => exact absurd h (by simp)

/-- **A negative answer at a leaf whose kinds test passes is a failure of the solution test, at
one of the leaf's own equations or at a pending one.** -/
theorem leafIncl_eq_false {E : List (Rule sig var)} {hsub : SubtermProperty (RuleList.toRules E)}
    {Γ' : CSystem sig var Unit} {W : ∀ τ : sig.Srt, var τ → var τ} {Λ P : XSystem sig var Unit}
    (hk : kindsTest (leafSys Λ P Γ') = true) (h : leafIncl E hsub Γ' W Λ P = false) :
    solTest E hsub
        (csRead W Γ' (canonSol (leafSys Λ P Γ') E hk (xOpFinset (ofCSystem Γ'))).1) Γ' = false ∨
      holdsTest E hsub Γ' W (canonSol (leafSys Λ P Γ') E hk (xOpFinset (ofCSystem Γ'))).1
        (leafOwn Λ P Γ') = false ∨
      holdsTest E hsub Γ' W (canonSol (leafSys Λ P Γ') E hk (xOpFinset (ofCSystem Γ'))).1
        (leafPend Λ P Γ') = false := by
  unfold leafIncl at h
  dsimp only at h
  have hr : rcLookup (fun _ x => Term.var x) (canonRcEnv (fun _ x => Term.var x) [] (xCore Λ)) =
      recSubst (xCore Λ) := recSubstFast_eq (xCore Λ)
  rw [hr] at h
  have hown : xSubstSo (recSubst (xCore Λ)) (alphaListFrom (leafBase Λ P Γ') (xEqns Λ)) =
      leafOwn Λ P Γ' := rfl
  have hpend : xSubstSo (recSubst (xCore Λ))
      (alphaListFrom (leafBase Λ P Γ' + widthSum (xEqns Λ)) P) = leafPend Λ P Γ' := rfl
  rw [hown, hpend, ← leafSys_eq] at h
  split at h
  case isTrue =>
    rw [mkCanonRcTable_apply_eq _ E hk (xOpFinset (ofCSystem Γ')), solTestFast_eq, holdsTestEnv_eq,
      holdsTestEnv_eq, Bool.and_eq_false_iff, Bool.and_eq_false_iff] at h
    rcases h with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  case isFalse hk' => exact absurd hk hk'

/-! ## The search, and the verdict -/

section Search

variable (R₀ : List (Rule sig var)) (Γ₀ Γ₂ : CSystem sig var Unit)

/-- The bound the test pair is taken above: both systems. -/
def inclN : ℕ := max (maxVar Γ₀) (maxVar Γ₂)

theorem inclWF (hwf : sysWFTest Γ₀ = true) : SysWF (withTestCS (inclN Γ₀ Γ₂) Γ₀) :=
  sysWF_withTestCS (sysWF_of_test hwf) (le_max_left _ _)

theorem inclOk (hwf : sysWFTest Γ₀ = true) : XSysOk (encodedTest (inclN Γ₀ Γ₂) Γ₀) :=
  xSysOk_ofCSystemW (wfresh_Wof _) (inclWF Γ₀ Γ₂ hwf)

theorem inclPre (hwf : sysWFTest Γ₀ = true) : XPreResolved (encodedTest (inclN Γ₀ Γ₂) Γ₀) :=
  xPreResolved_ofCSystemW (wfresh_Wof _) (inclWF Γ₀ Γ₂ hwf)

theorem inclTot (hwf : sysWFTest Γ₀ = true) : XTotStratSys (encodedTest (inclN Γ₀ Γ₂) Γ₀) :=
  xTotStratSys_ofCSystemW (inclOk Γ₀ Γ₂ hwf).wf

/-- **The search invariant at the root.** -/
theorem inclInv (hwf : sysWFTest Γ₀ = true) :
    SearchInv R₀ (avoided R₀ (withTestCS (inclN Γ₀ Γ₂) Γ₀)) (encodedTest (inclN Γ₀ Γ₂) Γ₀) :=
  ⟨inclOk Γ₀ Γ₂ hwf, inclPre Γ₀ Γ₂ hwf, xAvoids_encoded R₀ _, inclTot Γ₀ Γ₂ hwf,
    xParFreePub_ofCSystemW _⟩

/-- Whether every variable occurring in `t` belongs to `allowed`. -/
def termVarsIn (allowed : List ℕ) : {τ : sig.Srt} → Term sig var τ → Bool
  | _, .var x => allowed.elem x
  | _, .app f _ args => (List.finRange (sig.arity f)).all fun i => termVarsIn allowed (args i)

/-- Partial first-order evaluation of the target system `Γ'` using second-order recipes already
resolved by `rsub` over parameters published so far. Returns `(pars, env, conflict)` where
`conflict = true` flags an immediate `pairEqTest` (or closed `neq`) failure against `Γ'`. -/
def partialEvalOther (E : List (Rule sig var)) (hsub : SubtermProperty (RuleList.toRules E))
    (W : ∀ τ : sig.Srt, var τ → var τ) (rsub : Subst sig var var) :
    List ℕ → List (ℕ × Term sig var ()) → CSystem sig var Unit →
    List ℕ × List (ℕ × Term sig var ()) × Bool
  | pars, env, [] => (pars, env, false)
  | pars, env, it :: rest =>
    match it with
    | .pub w t =>
      let tv := forceTerm ((t ()).subst (foSubst env))
      partialEvalOther E hsub W rsub (w :: pars) ((w, tv) :: env) rest
    | .ded x =>
      let r := rsub () (W () x)
      let env' :=
        if termVarsIn pars r then
          (x, forceTerm (r.subst (foSubst env))) :: env
        else env
      partialEvalOther E hsub W rsub pars env' rest
    | .eq u v =>
      let u' := forceTerm ((u ()).subst (foSubst env))
      let v' := forceTerm ((v ()).subst (foSubst env))
      if !pairEqTest E hsub u' v' then (pars, env, true)
      else partialEvalOther E hsub W rsub pars env rest
    | .neq u v =>
      let u' := forceTerm ((u ()).subst (foSubst env))
      let v' := forceTerm ((v ()).subst (foSubst env))
      if termIsClosed u' && termIsClosed v' && convDec E hsub u' v' then (pars, env, true)
      else partialEvalOther E hsub W rsub pars env rest

/-- Close binder variables in `Zs` to fresh public constants above `pcB` inside `t`. -/
def closeBinders (pcB : ℕ) (Zs : List (Sigma var)) (t : Term sig var ()) : Term sig var () :=
  let bmap := (Zs.zipIdx pcB).map fun (p, k) => (p.2, pcT k)
  t.subst (foSubst bmap)

/-- Whether an equation item `eqn Zs M N` already fails `pairEqTest` in the partial evaluation
`env` of the target system `Γ'`. -/
def eqnConflictsOther (E : List (Rule sig var)) (hsub : SubtermProperty (RuleList.toRules E))
    (pcB : ℕ) (pars : List ℕ) (env : List (ℕ × Term sig var ())) (rsub : Subst sig var var) :
    XItem sig var Unit → Bool
  | .eqn Zs M N =>
    let M' := M.subst rsub
    let N' := N.subst rsub
    let allowed := Zs.map (fun p => p.2) ++ pars
    if termVarsIn allowed M' && termVarsIn allowed N' then
      let u := forceTerm ((closeBinders pcB Zs M').subst (foSubst env))
      let v := forceTerm ((closeBinders pcB Zs N').subst (foSubst env))
      !pairEqTest E hsub u v
    else false
  | _ => false

/-- Pre-evaluate leading `pub` items of `Γ'` once, returning `(pars₀, env₀, rest)`. -/
def evalPubPrefix : List ℕ → List (ℕ × Term sig var ()) → CSystem sig var Unit →
    List ℕ × List (ℕ × Term sig var ()) × CSystem sig var Unit
  | pars, env, .pub w t :: rest =>
    let tv := forceTerm ((t ()).subst (foSubst env))
    evalPubPrefix (w :: pars) ((w, tv) :: env) rest
  | pars, env, rest => (pars, env, rest)

/-- **Fast `O(size)` `Σ₂`-conflict trigger for S-inclusion pruning**: detects whether an
intermediate node `(Γ, P)` already conflicts with the target system `Γ'` (via its partial
second-order recipe substitution `σ₂(Γ)` on `Γ'`'s constraints, or via a collected/pending
equation failing in `Γ'`'s frame). When `true`, `findLeaf?` invokes the 3-rule `decideSys` on `Γ`
for immediate refutation (if `found` fails `leafIncl`) or 3-rule pruning (if `unsat`). -/
def conflictTrigger (E : List (Rule sig var)) (hsub : SubtermProperty (RuleList.toRules E))
    (Γ' : CSystem sig var Unit) (W : ∀ τ : sig.Srt, var τ → var τ) :
    XSystem sig var Unit → XSystem sig var Unit → Bool :=
  let pcB := pcBound (xOpFinset (ofCSystem Γ') ∪
    E.foldr (fun (p : Rule sig var) acc => opFinset p.lhs ∪ opFinset p.rhs ∪ acc) ∅)
  let (pars₀, env₀, rest₀) := evalPubPrefix [] [] Γ'
  fun Γ P =>
    let hasSolSo := Γ.any fun it => match it with | .solSo _ _ => true | _ => false
    let hasEqn := !P.isEmpty || Γ.any XItem.isEqn
    if !hasSolSo && !hasEqn then false
    else
      let rEnv := if hasSolSo then canonRcEnv (fun _ x => .var x) [] Γ else []
      let rsub := rcLookup (fun _ x => .var x) rEnv
      let (pars, env, hit) :=
        if hasSolSo then partialEvalOther E hsub W rsub pars₀ env₀ rest₀
        else (pars₀, env₀, false)
      if hit then true
      else if !hasEqn then false
      else
        Γ.any (eqnConflictsOther E hsub pcB pars env rsub) ||
          P.any (eqnConflictsOther E hsub pcB pars env rsub)

/-- **The leaves of the pruned search from the first system with the test appended**, each with its
pending equations, under the supply above the reserved block. -/
def inclLeaves (hwf : sysWFTest Γ₀ = true) (hsub : subtermPropertyTest R₀ = true) :
    letI : Fresh sig var := freshNatAbove (reserved R₀ (withTestCS (inclN Γ₀ Γ₂) Γ₀))
    Leaves R₀ R₀ (subtermProperty_of_test hsub) (encodedTest (inclN Γ₀ Γ₂) Γ₀) [] :=
  letI : Fresh sig var := freshNatAbove (reserved R₀ (withTestCS (inclN Γ₀ Γ₂) Γ₀))
  leavesSys (toolData R₀ (withTestCS (inclN Γ₀ Γ₂) Γ₀) (subtermProperty_of_test hsub)) R₀
    (subtermProperty_of_test hsub)
    (conflictTrigger R₀ (subtermProperty_of_test hsub) (withTestCS (inclN Γ₀ Γ₂) Γ₂)
      (testW (inclN Γ₀ Γ₂) Γ₀))
    (encodedTest (inclN Γ₀ Γ₂) Γ₀) (inclOk Γ₀ Γ₂ hwf)
    (xAvoids_encoded R₀ _) (inclPre Γ₀ Γ₂ hwf) (inclTot Γ₀ Γ₂ hwf) (xParFreePub_ofCSystemW _)

/-- **The size bound at a leaf of the equivalence search, as a polynomial in the input's size.** The
leaves carry the derivation as §4.6's count reads it (`LeafGood` over `GoodT`), so the bound applies
to every one of them, and with the size bounds of `Procedure/Resume.lean` it reads as the polynomial
`prop:resume` names — in the size of the first system **with the test appended**, which is what the
search is run on. -/
theorem ncard_xStSys_le_poly_of_leafGood [Fresh sig var]
    {hsubR : SubtermProperty (RuleList.toRules R₀)}
    {x : XSystem sig var Unit × XSystem sig var Unit}
    (hwf : sysWFTest Γ₀ = true)
    (hgood : LeafGood R₀ R₀ hsubR (encodedTest (inclN Γ₀ Γ₂) Γ₀) [] x) :
    (xStSys x.1 default).ncard
      ≤ resumeBound (2 * cSize (withTestCS (inclN Γ₀ Γ₂) Γ₀))
          (xStRules (RuleList.toRules R₀)).ncard := by
  set Γ := encodedTest (inclN Γ₀ Γ₂) Γ₀ with hΓ
  set R := RuleList.toRules R₀ with hR
  set n := xSize Γ (default : Unit) with hn
  set r := (xStRules R).ncard with hr
  have hnarr : xNarr R Γ default ≤ n := xNarr_le_xSize Γ default
  have hpars : nPars Γ ≤ n := nPars_le_xSize Γ default
  have hc : cCount Γ ≤ n := cCount_le_xSize Γ default
  have hknow : xKnowSize Γ ≤ n := xKnowSize_le_xSize Γ default
  have hnres : xNres Γ ≤ n := xNres_le_xSize Γ default
  have hlev : xLevelSum R Γ ≤ (n + 1) * n := xLevelSum_le_xSize Γ default
  have hB : (r + 2 * xNarr R Γ default) * (nPars Γ + 1) ≤ resumeB n r :=
    Nat.mul_le_mul (by omega) (by omega)
  have hσ : xNarr R Γ default + cCount Γ + xLevelSum R Γ + xNarr R Γ default * resumeB n r
      ≤ resumeSigma n r := by
    rw [resumeSigma]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hnarr hc) hlev)
      (Nat.mul_le_mul_right _ hnarr)
  have hPb : (xKnowSize Γ + resumeSigma n r + 1) * r ≤ resumeP n r :=
    Nat.mul_le_mul_right _ (by omega)
  have hQb : xNres Γ + ((resumeSigma n r + 1) * resumeP n r + resumeSigma n r) * r + r
      ≤ resumeQ n r := by
    rw [resumeQ]
    omega
  have hsize := ncard_xStSys_le_of_goodT (inclOk Γ₀ Γ₂ hwf) hgood.1 hB hσ hPb hQb
  refine le_trans (le_trans hsize ?_)
    (resumeBound_mono (xSize_ofCSystemW_le (testW (inclN Γ₀ Γ₂) Γ₀)
      (withTestCS (inclN Γ₀ Γ₂) Γ₀) default))
  rw [resumeBound]
  exact Nat.add_le_add (ncard_xStSys_le_xSize Γ default)
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right hnarr _))

/-- **A leaf of the equivalence search carries a small solution of the first system** —
`prop:resume`(2)'s first three bullets at that leaf: the assignment is a weak solution of `Σ₁` with
the test appended, its dag is at most the polynomial of finding 170 in that system's size plus one
vertex per variable read, and its symbols are the input's, the rules' or public constants. It is the
size bound at the leaf (`ncard_xStSys_le_poly_of_leafGood`, which the leaves' own claim now
supports) and §4.1.1's construction there (`exists_xSatBy_small_of_derivation`). -/
theorem small_sol_of_leafGood [Fresh sig var] {hsubR : SubtermProperty (RuleList.toRules R₀)}
    {x : XSystem sig var Unit × XSystem sig var Unit} (hwf : sysWFTest Γ₀ = true)
    (hconf : Confluent (RuleList.toRules R₀))
    (hpc : noPcTest R₀ = true)
    (hRfree : ∀ p ∈ R₀, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs →
      ¬ FreeSem (RuleList.toRules R₀) f)
    (hgood : LeafGood R₀ R₀ hsubR (encodedTest (inclN Γ₀ Γ₂) Γ₀) [] x) :
    ∃ (rc : Subst sig var var) (lv : ∀ τ : sig.Srt, var τ → Val sig var Unit τ),
      RcOk rc (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₀)) ∧
      XSatBy (RuleList.toRules R₀) (renClosureInj (RuleList.toRules R₀)) true rc lv
        (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₀)) ∧
      (∀ f : sig.Op, (∃ (τ : sig.Srt) (y : var τ) (i : Unit), Occurs f (lv τ y i)) →
        xValOccursOp f (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₀)) ∨
        (∃ rule ∈ RuleList.toRules R₀, Occurs f rule.lhs ∨ Occurs f rule.rhs) ∨
        (Kinds.Pub f ∧ sig.arity f = 0)) ∧
      ∀ V : Set (Sigma var), V.Finite →
        (xLvSt lv V default).ncard
          ≤ resumeBound (2 * cSize (withTestCS (inclN Γ₀ Γ₂) Γ₀))
              (xStRules (RuleList.toRules R₀)).ncard + V.ncard := by
  have hRfree' : ∀ p ∈ RuleList.toRules R₀, ∀ f,
      Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem (RuleList.toRules R₀) f :=
    fun p hp f hf => hRfree p (RuleList.mem_toRules.mp hp) f hf
  have hres : XResolved (RuleList.toRules R₀) (renClosureInj (RuleList.toRules R₀)) x.1 :=
    xResolved_renClosureInj (resolved_of_test hconf hgood.1.2)
  obtain ⟨rc, lv, hrc, hsat, hsym, hsize⟩ :=
    exists_xSatBy_small_of_derivation (E := RuleList.toRules R₀) (R := RuleList.toRules R₀)
      (freeConstsInfinite_sig (noPc_of_test hpc)) renClosureInj_subset_renClosure
      (fun p hp => Relation.EqvGen.rel _ _ (Step.of_mem (RuleList.mem_toRules.mp hp)))
      hRfree' (wfresh_Wof (withTestCS (inclN Γ₀ Γ₂) Γ₀)) (inclWF Γ₀ Γ₂ hwf)
      hgood.1.toGood.1 hres
  exact ⟨rc, lv, hrc, hsat, hsym, fun V hV => le_trans (hsize V hV default)
    (Nat.add_le_add_right (ncard_xStSys_le_poly_of_leafGood R₀ Γ₀ Γ₂ hwf hgood) _)⟩

/-- **The inclusion test**: every leaf of the search passes the leaf test. -/
def includeTest (hwf : sysWFTest Γ₀ = true) (hsub : subtermPropertyTest R₀ = true) : Bool :=
  List.all (inclLeaves R₀ Γ₀ Γ₂ hwf hsub) fun x =>
    leafIncl R₀ (subtermProperty_of_test hsub) (withTestCS (inclN Γ₀ Γ₂) Γ₂)
      (testW (inclN Γ₀ Γ₂) Γ₀) x.1.1 x.1.2

/-- **The inclusion test, fused with the search**: the same leaves and the same test at each, but
the test is run *inside* the recursion (`Compute.findSys?`), so the search stops at the first leaf
it fails at instead of building every leaf before testing any. This is the form the verdict is
**computed** in; `includeTest` above is the form it is **stated** in, and the two agree — a fused
`none` is every leaf passing (`includeTest_of_inclFind?`), a fused `some` is a leaf failing, with
its claim (`exists_leafGood_of_includeFind`). -/
def inclFind? (hwf : sysWFTest Γ₀ = true) (hsub : subtermPropertyTest R₀ = true) :
    letI : Fresh sig var := freshNatAbove (reserved R₀ (withTestCS (inclN Γ₀ Γ₂) Γ₀))
    Option {x // LeafGood R₀ R₀ (subtermProperty_of_test hsub)
      (encodedTest (inclN Γ₀ Γ₂) Γ₀) [] x} :=
  letI : Fresh sig var := freshNatAbove (reserved R₀ (withTestCS (inclN Γ₀ Γ₂) Γ₀))
  findSys? (toolData R₀ (withTestCS (inclN Γ₀ Γ₂) Γ₀) (subtermProperty_of_test hsub)) R₀
    (subtermProperty_of_test hsub)
    (conflictTrigger R₀ (subtermProperty_of_test hsub) (withTestCS (inclN Γ₀ Γ₂) Γ₂)
      (testW (inclN Γ₀ Γ₂) Γ₀))
    (fun Λ P => leafIncl R₀ (subtermProperty_of_test hsub) (withTestCS (inclN Γ₀ Γ₂) Γ₂)
      (testW (inclN Γ₀ Γ₂) Γ₀) Λ P)
    (encodedTest (inclN Γ₀ Γ₂) Γ₀) (inclOk Γ₀ Γ₂ hwf)
    (xAvoids_encoded R₀ _) (inclPre Γ₀ Γ₂ hwf) (inclTot Γ₀ Γ₂ hwf) (xParFreePub_ofCSystemW _)

/-- **The inclusion verdict as the tool computes it**: the fused search finding no failing leaf. -/
def includeFind (hwf : sysWFTest Γ₀ = true) (hsub : subtermPropertyTest R₀ = true) : Bool :=
  (inclFind? R₀ Γ₀ Γ₂ hwf hsub).isNone

/-- **A fused `none` is the test passing at every leaf**, which is what the positive verdict rests
on (`sol_of_includeTest` reads `includeTest`). -/
theorem includeTest_of_inclFind? (hwf : sysWFTest Γ₀ = true)
    (hsub : subtermPropertyTest R₀ = true) (h : inclFind? R₀ Γ₀ Γ₂ hwf hsub = none) :
    includeTest R₀ Γ₀ Γ₂ hwf hsub = true := by
  let _ : Fresh sig var := freshNatAbove (reserved R₀ (withTestCS (inclN Γ₀ Γ₂) Γ₀))
  rw [includeTest, List.all_eq_true]
  intro x hx
  exact findSys?_eq_none h x hx

/-- The same from the verdict. -/
theorem includeTest_of_includeFind (hwf : sysWFTest Γ₀ = true)
    (hsub : subtermPropertyTest R₀ = true) (h : includeFind R₀ Γ₀ Γ₂ hwf hsub = true) :
    includeTest R₀ Γ₀ Γ₂ hwf hsub = true :=
  includeTest_of_inclFind? R₀ Γ₀ Γ₂ hwf hsub (Option.isNone_iff_eq_none.mp h)

/-- **A negative verdict names a leaf the test fails at, with its claim** — which is the witness
every refutation of `Tool/Refute.lean` reads, so nothing is lost by never building the other
leaves. -/
theorem exists_leafGood_of_includeFind (hwf : sysWFTest Γ₀ = true)
    (hsub : subtermPropertyTest R₀ = true) (h : includeFind R₀ Γ₀ Γ₂ hwf hsub = false) :
    letI : Fresh sig var := freshNatAbove (reserved R₀ (withTestCS (inclN Γ₀ Γ₂) Γ₀))
    ∃ x : XSystem sig var Unit × XSystem sig var Unit,
      LeafGood R₀ R₀ (subtermProperty_of_test hsub) (encodedTest (inclN Γ₀ Γ₂) Γ₀) [] x ∧
      leafIncl R₀ (subtermProperty_of_test hsub) (withTestCS (inclN Γ₀ Γ₂) Γ₂)
        (testW (inclN Γ₀ Γ₂) Γ₀) x.1 x.2 = false := by
  let _ : Fresh sig var := freshNatAbove (reserved R₀ (withTestCS (inclN Γ₀ Γ₂) Γ₀))
  rw [includeFind] at h
  rcases hf : inclFind? R₀ Γ₀ Γ₂ hwf hsub with _ | y
  · rw [hf] at h
    exact absurd h (by simp)
  · exact ⟨y.1, y.2, findSys?_eq_some hf⟩

/-- **What fails at one leaf**: the equation the oracle separates in the other system's frame — the
leaf's own equations first, then the pending ones — or `none` when it is the solution test that
fails. The kinds test is a hypothesis rather than a branch, since it holds at every leaf of the
search (`kindsTest_leaf`). -/
def leafFail? (E : List (Rule sig var)) (hsub : SubtermProperty (RuleList.toRules E))
    (Γ' : CSystem sig var Unit) (W : ∀ τ : sig.Srt, var τ → var τ) (Λ P : XSystem sig var Unit)
    (_hk : kindsTest (leafSys Λ P Γ') = true) :
    Option (List (Sigma var) × Term sig var () × Term sig var ()) :=
  let core := xCore Λ
  let eqns := xEqns Λ
  let base := leafBase Λ P Γ'
  let rEnv := canonRcEnv (fun _ x => .var x) [] core
  let rsub := rcLookup (fun _ x => .var x) rEnv
  let own := xSubstSo rsub (alphaListFrom base eqns)
  let pend := xSubstSo rsub (alphaListFrom (base + widthSum eqns) P)
  let sys := core ++ (own ++ pend)
  let tbl := mkCanonRcTable sys E (xOpFinset (ofCSystem Γ'))
  let σ := tbl.apply
  let env := foEnv (csRead W Γ' σ) [] Γ'
  match eqnFailEnv? E hsub σ env own with
  | some q => some q
  | none => eqnFailEnv? E hsub σ env pend

/-- **And the equation it names does fail there**, which is what the verdict says of it. -/
theorem leafFail?_sound {E : List (Rule sig var)} {hsub : SubtermProperty (RuleList.toRules E)}
    (hconf : Confluent (RuleList.toRules E)) {Γ' : CSystem sig var Unit}
    {W : ∀ τ : sig.Srt, var τ → var τ} {Λ P : XSystem sig var Unit} {Zs : List (Sigma var)}
    {M N : Term sig var ()} {hk : kindsTest (leafSys Λ P Γ') = true}
    (h : leafFail? E hsub Γ' W Λ P hk = some (Zs, M, N)) :
    ¬ Val.Eqv (RuleList.toRules E)
      (dsubst (fo (csRead W Γ' (canonSol (leafSys Λ P Γ') E hk
          (xOpFinset (ofCSystem Γ'))).1) Γ')
        (M.subst (canonSol (leafSys Λ P Γ') E hk (xOpFinset (ofCSystem Γ'))).1))
      (dsubst (fo (csRead W Γ' (canonSol (leafSys Λ P Γ') E hk
          (xOpFinset (ofCSystem Γ'))).1) Γ')
        (N.subst (canonSol (leafSys Λ P Γ') E hk (xOpFinset (ofCSystem Γ'))).1)) := by
  unfold leafFail? at h
  dsimp only at h
  have hr : rcLookup (fun _ x => Term.var x) (canonRcEnv (fun _ x => Term.var x) [] (xCore Λ)) =
      recSubst (xCore Λ) := recSubstFast_eq (xCore Λ)
  rw [hr] at h
  have hown : xSubstSo (recSubst (xCore Λ)) (alphaListFrom (leafBase Λ P Γ') (xEqns Λ)) =
      leafOwn Λ P Γ' := rfl
  have hpend : xSubstSo (recSubst (xCore Λ))
      (alphaListFrom (leafBase Λ P Γ' + widthSum (xEqns Λ)) P) = leafPend Λ P Γ' := rfl
  rw [hown, hpend, ← leafSys_eq, mkCanonRcTable_apply_eq _ E hk (xOpFinset (ofCSystem Γ')),
    eqnFailEnv?_eq, eqnFailEnv?_eq] at h
  split at h
  case h_1 q hq =>
    obtain rfl : q = (Zs, M, N) := by simpa using h
    exact (eqnFail?_sound hconf hq).2
  case h_2 => exact (eqnFail?_sound hconf h).2

/-- **The leaf the fused search stopped at, with what fails there.** This is what the verdict
reports: the leaf the **rules** reached and the test that failed at it, rather than a
distinguishing equation found under a bound. It reads the fused search, so the leaves beyond the
first failing one are never built. -/
def inclFail? (hwf : sysWFTest Γ₀ = true) (hsub : subtermPropertyTest R₀ = true) :
    Option (XSystem sig var Unit × XSystem sig var Unit ×
      Option (List (Sigma var) × Term sig var () × Term sig var ())) :=
  ((inclFind? R₀ Γ₀ Γ₂ hwf hsub).map Subtype.val).map
    fun y : XSystem sig var Unit × XSystem sig var Unit =>
      if hk : kindsTest (leafSys y.1 y.2 (withTestCS (inclN Γ₀ Γ₂) Γ₂)) = true then
        (y.1, y.2,
          leafFail? R₀ (subtermProperty_of_test hsub) (withTestCS (inclN Γ₀ Γ₂) Γ₂)
            (testW (inclN Γ₀ Γ₂) Γ₀) y.1 y.2 hk)
      else (y.1, y.2, none)

/-- **A negative verdict names a leaf and a positive one names none**, which is what lets the
verdict branch on `inclFail?` alone and run each search once. -/
theorem inclFail?_isSome (hwf : sysWFTest Γ₀ = true) (hsub : subtermPropertyTest R₀ = true) :
    (inclFail? R₀ Γ₀ Γ₂ hwf hsub).isSome = ! includeFind R₀ Γ₀ Γ₂ hwf hsub := by
  rw [inclFail?, Option.isSome_map, Option.isSome_map, includeFind, Option.not_isNone]

/-- So a verdict may read `inclFail?` alone: nothing to report is the test passing. -/
theorem includeFind_of_inclFail?_eq_none (hwf : sysWFTest Γ₀ = true)
    (hsub : subtermPropertyTest R₀ = true) (h : inclFail? R₀ Γ₀ Γ₂ hwf hsub = none) :
    includeFind R₀ Γ₀ Γ₂ hwf hsub = true := by
  have hs := inclFail?_isSome R₀ Γ₀ Γ₂ hwf hsub
  rw [h] at hs
  simpa using hs.symm

/-- And something to report is the test failing. -/
theorem not_includeFind_of_inclFail?_isSome (hwf : sysWFTest Γ₀ = true)
    (hsub : subtermPropertyTest R₀ = true) (h : (inclFail? R₀ Γ₀ Γ₂ hwf hsub).isSome = true) :
    includeFind R₀ Γ₀ Γ₂ hwf hsub = false := by
  rw [inclFail?_isSome] at h
  simpa using h

/-- **At every leaf of the search the kinds test passes**, the leaf being reached by a standard
derivation from a well-formed encoding. -/
theorem kindsTest_leaf (hwf : sysWFTest Γ₀ = true) (hconf : Confluent (RuleList.toRules R₀))
    {hsubR : SubtermProperty (RuleList.toRules R₀)} {Λ P : XSystem sig var Unit}
    (hder : XStdStar (renClosureInj (RuleList.toRules R₀)) (encodedTest (inclN Γ₀ Γ₂) Γ₀) Λ)
    (htest : resolvedTest R₀ R₀ hsubR Λ = true) (hPok : ∀ e ∈ P, PendOk Λ e) :
    kindsTest (leafSys Λ P (withTestCS (inclN Γ₀ Γ₂) Γ₂)) = true :=
  have hokΛ : XSysOk Λ := (inclOk Γ₀ Γ₂ hwf).stdStar hder
  kindsTest_leafSys (fun e he => (hPok e he).isEqn) hokΛ.wf hPok
    (resolved_of_test hconf htest) hokΛ.sep

end Search

/-- A number below a bound is not that bound's shift of anything. -/
theorem not_lt_of_eq_shift {a x M : ℕ} (hx : a = x + (3 * M + 1)) (hlt : a < M) : False := by
  omega

/-! ## What a positive answer means -/

/-- **The tool's central claim for the positive verdict of the second mode**: when every leaf of
the search passes, every solution of the first system with the test appended solves the second with
the test appended — under the one hypothesis on `ℛ` that is not tested, confluence, the two
systems being well formed, of the same shape, the second positive, and the input's two tests
passed; the rules' shape follows from the subterm property the second test decides. -/
theorem sol_of_includeTest {R₀ : List (Rule sig var)} {Γ₀ Γ₂ : CSystem sig var Unit}
    {hwf : sysWFTest Γ₀ = true} {hsub : subtermPropertyTest R₀ = true}
    (hconf : Confluent (RuleList.toRules R₀))
    (hwf₂ : sysWFTest Γ₂ = true) (hshape : shapeTest Γ₀ Γ₂ = true)
    (hpos : positiveTest Γ₂ = true)
    (h : includeTest R₀ Γ₀ Γ₂ hwf hsub = true) {θ : Subst sig var var}
    (hsol : Sol (RuleList.toRules R₀) (withTestCS (inclN Γ₀ Γ₂) Γ₀) θ) :
    Sol (RuleList.toRules R₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂) θ := by
  -- the two conditions on the rules' shape are `def:theorie_st`'s, which `hsub` decides
  have hRvar := lhs_ne_var_of_subtermProperty (subtermProperty_of_test hsub)
  have hvars : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset := fun p hp =>
    rhs_varFinset_subset_of_subtermProperty (subtermProperty_of_test hsub) p
      (RuleList.mem_toRules.mpr hp)
  have hn₂ : maxVar Γ₂ ≤ inclN Γ₀ Γ₂ := le_max_right _ _
  have hwfS : SysWF (withTestCS (inclN Γ₀ Γ₂) Γ₀) := inclWF Γ₀ Γ₂ hwf
  have hwfΓ' : SysWF (withTestCS (inclN Γ₀ Γ₂) Γ₂) := sysWF_withTestCS (sysWF_of_test hwf₂) hn₂
  have hWinj : ∀ (τ : sig.Srt) (x y : var τ),
      testW (inclN Γ₀ Γ₂) Γ₀ τ x = testW (inclN Γ₀ Γ₂) Γ₀ τ y → x = y :=
    (wfresh_Wof (withTestCS (inclN Γ₀ Γ₂) Γ₀)).inj
  have hshape' : csShape (withTestCS (inclN Γ₀ Γ₂) Γ₀) = csShape (withTestCS (inclN Γ₀ Γ₂) Γ₂) := by
    rw [withTestCS, withTestCS, csShape_append, csShape_append, csShape_eq_of_shapeTest hshape]
  have hpars' := csPars_eq_of_csShape hshape'
  have hded' := csDed_eq_of_csShape hshape'
  let _ : Fresh sig var := freshNatAbove (reserved R₀ (withTestCS (inclN Γ₀ Γ₂) Γ₀))
  rw [includeTest, List.all_eq_true] at h
  -- completeness carries the solution to a resolved system the enumerators reach
  have hRE : ∀ p ∈ RuleList.toRules R₀, Conv (RuleList.toRules R₀) p.lhs p.rhs :=
    fun p hp => Relation.EqvGen.rel _ _ (Step.of_mem hp)
  obtain ⟨Λ, rc', lv', hstd, hres', hrc', hsat', hlk, hpok⟩ :=
    exists_resolved_enum (E := RuleList.toRules R₀) (i₀ := ()) hvars
      (subtermProperty_of_test hsub) hRE hRE hconf hRvar
      (fun _ => pubTerm_cstTerm trivial) (wfresh_Wof _) hwfS hsol
  have hparsΛ' : xPars Λ = csPars (withTestCS (inclN Γ₀ Γ₂) Γ₀) := by
    rw [xPars_eq_of_derivation' hstd.toStdStar.toTransStar, xPars_ofCSystemW]
  -- the input's solution, read at the second-order names, mentions the kept variables only
  have hθ : ∀ p ∈ xKeep (encodedTest (inclN Γ₀ Γ₂) Γ₀),
      ∀ q ∈ (rcW (testW (inclN Γ₀ Γ₂) Γ₀) (rcOfSol (withTestCS (inclN Γ₀ Γ₂) Γ₀) θ)
        p.1 p.2).varFinset, q ∈ xKeep (encodedTest (inclN Γ₀ Γ₂) Γ₀) := by
    intro p hp q hq
    rcases hp with hp | hp | hp
    · have hp' : p ∈ csPars (withTestCS (inclN Γ₀ Γ₂) Γ₀) := by
        rwa [encodedTest, xPars_ofCSystemW] at hp
      have hlt : (p.2 : ℕ) < maxVar (withTestCS (inclN Γ₀ Γ₂) Γ₀) :=
        lt_maxVar (csPars_subset_xVars hp')
      have hnr : ¬ ∃ x, p.2 = testW (inclN Γ₀ Γ₂) Γ₀ p.1 x := by
        rintro ⟨x, hx⟩
        exact not_lt_of_eq_shift (a := p.2) (x := x) hx hlt
      rw [rcW_of_not_mem_range hnr, Term.varFinset_var, Finset.mem_singleton] at hq
      rw [hq]
      exact Or.inl hp
    · rw [encodedTest, xDed_ofCSystemW] at hp
      obtain ⟨⟨υ, z⟩, hz, rfl⟩ := hp
      dsimp only at hq
      rw [rcW_apply hWinj, rcOfSol_of_mem_csDed hwfS hz] at hq
      have := Sol.recipe_varFinset hsol hz (Finset.mem_coe.mpr hq)
      exact Or.inl (by rwa [encodedTest, xPars_ofCSystemW])
    · rw [encodedTest, xSolvedSo_ofCSystemW] at hp
      exact absurd hp (Set.notMem_empty _)
  -- and is linked to the assignment at the end on every kept variable
  have hlink : XLinked (xKeep (encodedTest (inclN Γ₀ Γ₂) Γ₀))
      (rcW (testW (inclN Γ₀ Γ₂) Γ₀) (rcOfSol (withTestCS (inclN Γ₀ Γ₂) Γ₀) θ)) rc' Λ := by
    intro p hp
    rcases hp with hp | hp
    · have hp' : p ∈ csPars (withTestCS (inclN Γ₀ Γ₂) Γ₀) := by
        rwa [encodedTest, xPars_ofCSystemW] at hp
      have hlt : (p.2 : ℕ) < maxVar (withTestCS (inclN Γ₀ Γ₂) Γ₀) :=
        lt_maxVar (csPars_subset_xVars hp')
      have hnr : ¬ ∃ x, p.2 = testW (inclN Γ₀ Γ₂) Γ₀ p.1 x := by
        rintro ⟨x, hx⟩
        exact not_lt_of_eq_shift (a := p.2) (x := x) hx hlt
      rw [rcW_of_not_mem_range hnr, hrc' p (by rwa [hparsΛ'])]
      exact XEqv.refl _
    · exact hlk.linked (Y := xSoDom _) subset_rfl (xLinked_self _ _ _) p hp
  -- the walk through the pruned search
  obtain ⟨x, hx, hcarry⟩ := exists_leaf_carry
    (toolData R₀ (withTestCS (inclN Γ₀ Γ₂) Γ₀) (subtermProperty_of_test hsub))
    (conflictTrigger R₀ (subtermProperty_of_test hsub) (withTestCS (inclN Γ₀ Γ₂) Γ₂)
      (testW (inclN Γ₀ Γ₂) Γ₀))
    hvars (subtermProperty_of_test hsub) hRE hRE hconf hconf hRvar
    (fun _ => pubTerm_cstTerm trivial) (inclOk Γ₀ Γ₂ hwf) (xValsOk_ofCSystemW _)
    (xAvoids_encoded R₀ _) (inclPre Γ₀ Γ₂ hwf)
    (inclTot Γ₀ Γ₂ hwf) (xParFreePub_ofCSystemW _) hstd hres' hθ hsat' hrc' hpok.avoids hlink
  obtain ⟨hgood, hPc⟩ := x.2
  obtain ⟨hder, htest⟩ := hgood.toGood
  have hPok : ∀ e ∈ x.1.2, PendOk x.1.1 e := fun e he => (hPc e he).1
  have hokΛ : XSysOk x.1.1 := (inclOk Γ₀ Γ₂ hwf).stdStar hder
  have hwfΛ : XSysWF x.1.1 := hokΛ.wf
  have hsepΛ := hokΛ.sep
  have hPeqn : ∀ e ∈ x.1.2, XItem.IsEqn e := fun e he => (hPok e he).isEqn
  obtain ⟨hk, hsolT, hown, hpend⟩ := leafIncl_eq_true (h x hx)
  have hkeeps : XKeepsSo (encodedTest (inclN Γ₀ Γ₂) Γ₀) x.1.1 :=
    xKeepsSo_of_derivation hder.toTransStar
  have hparsΛ : xPars x.1.1 = csPars (withTestCS (inclN Γ₀ Γ₂) Γ₀) := by
    rw [xPars_eq_of_derivation' hder.toTransStar, encodedTest, xPars_ofCSystemW]
  -- a constraint of the input is a constraint or a resolved variable of the leaf
  have hkeepΛ : ∀ p ∈ xDed (encodedTest (inclN Γ₀ Γ₂) Γ₀), p ∈ xSoDom x.1.1 := by
    intro p hp
    obtain ⟨it, hit, hdv⟩ := List.mem_map.mp hp
    obtain ⟨Γ₁, Γ₂', hdec⟩ := List.append_of_mem hit
    have hat : XSoAt (xPars Γ₁) p (encodedTest (inclN Γ₀ Γ₂) Γ₀) := by
      rw [hdec]
      exact xSoAt_of_dec (XItem.soVar_of_dedVar hdv) subset_rfl
    obtain ⟨Λ₁, jt, Λ₂, hdecΛ, hso, -⟩ := xSoAt_dec (hkeeps _ _ hat)
    exact mem_xSoDom_of_soVar (by rw [hdecΛ]; exact List.mem_append_right _ (List.mem_cons_self ..))
      hso
  -- the carried solution, at the stripped leaf with the renamed equations appended
  have hV : xKeep (encodedTest (inclN Γ₀ Γ₂) Γ₀) ⊆ XRcDom (xCore x.1.1) := by
    intro p hp
    rcases hp with hp | hp | hp
    · refine mem_xRcDom_of_mem_xPars ?_
      rw [xPars_xCore, hparsΛ]
      rwa [encodedTest, xPars_ofCSystemW] at hp
    · rcases hkeepΛ p hp with h | h
      · exact Or.inl (Or.inl (Or.inr (by rwa [xDed_xCore])))
      · exact Or.inl (Or.inr (by rwa [xSolvedSo_xCore]))
    · rw [encodedTest, xSolvedSo_ofCSystemW] at hp
      exact absurd hp (Set.notMem_empty _)
  have hPc : ∀ e ∈ xEqns x.1.1 ++ x.1.2, PendOk (xCore x.1.1) e := fun e he =>
    (List.mem_append.mp he).elim (pendOk_xCore_of_mem_xEqns hwfΛ)
      fun h' => (hPok e h').mono fun q hq => by rwa [xKeep_xCore]
  obtain ⟨rc, lv, hsat, hrcOk, havoid, hlinked, hrcvars₀⟩ :=
    CarryAt.toLeaf hcarry.strip (xSysWF_xCore hwfΛ) hV hPc (forall₂_leafEqns hPeqn)
      fun _ he Zs hZs => leafEqns_binders_not_mem hPeqn he hZs
  change XSatBy _ _ false rc lv (leafSys x.1.1 x.1.2 (withTestCS (inclN Γ₀ Γ₂) Γ₂)) at hsat
  change RcOk rc (leafSys x.1.1 x.1.2 (withTestCS (inclN Γ₀ Γ₂) Γ₂)) at hrcOk
  change ∀ (Zs : List (Sigma var)) (υ : sig.Srt) (A B : Term sig var υ),
    XItem.eqn Zs A B ∈ leafSys x.1.1 x.1.2 (withTestCS (inclN Γ₀ Γ₂) Γ₂) → SoAvoids rc Zs at havoid
  change XLinked _ _ rc (leafSys x.1.1 x.1.2 (withTestCS (inclN Γ₀ Γ₂) Γ₂)) at hlinked
  -- the tested system
  have hwfΛf := xSysWF_leafSys (Γ' := withTestCS (inclN Γ₀ Γ₂) Γ₂) hPeqn hwfΛ hPok
  have hsepΛf := sep_leafSys (Γ' := withTestCS (inclN Γ₀ Γ₂) Γ₂) hPeqn hsepΛ
  have hparsΛf : xPars (leafSys x.1.1 x.1.2 (withTestCS (inclN Γ₀ Γ₂) Γ₂)) =
      csPars (withTestCS (inclN Γ₀ Γ₂) Γ₂) := by
    rw [xPars_leafSys hPeqn, hparsΛ, hpars']
  have hΓ'pos : PositiveSys (withTestCS (inclN Γ₀ Γ₂) Γ₂) :=
    positiveSys_append (positiveSys_of_test hpos) (positiveSys_sTest _ _)
  -- the backward half at the test
  have hmain := sol_csRead_of_test (R := renClosureInj (RuleList.toRules R₀)) (weak := false)
    (W := testW (inclN Γ₀ Γ₂) Γ₀) (V := xKeep (encodedTest (inclN Γ₀ Γ₂) Γ₀))
    (θ := rcW (testW (inclN Γ₀ Γ₂) Γ₀) (rcOfSol (withTestCS (inclN Γ₀ Γ₂) Γ₀) θ))
    (freshConstsOf (leafSys x.1.1 x.1.2 (withTestCS (inclN Γ₀ Γ₂) Γ₂)) R₀ hk
      (xOpFinset (ofCSystem (withTestCS (inclN Γ₀ Γ₂) Γ₂))))
    () hwfΛf hsepΛf hsat hrcOk ?_ havoid hlinked hwfΓ' hΓ'pos (hparsΛf ▸ subset_rfl) ?_ ?_
    (sol_of_solTest hconf hsolT) (fun Zs τ M N hmem => ?_) ?_ ?_ ?_ ?_ ?_
  · refine (Sol_congr fun τ z hz => ?_).mp hmain
    rw [csRead_of_not_mem (hwfΓ'.csDed_not_csPars _ hz), rcW_apply hWinj,
      rcOfSol_of_mem_csDed hwfS (by rwa [hded'])]
  · -- the recipes at the constraints are over the parameters
    intro p hp q hq
    obtain ⟨it, hit, hdv⟩ := List.mem_map.mp hp
    obtain ⟨Λ₁, Λ₂, hdec⟩ := List.append_of_mem hit
    have hrec := xRecipe_of_soVar hwfΛf hrcOk hsat hdec (XItem.soVar_of_dedVar hdv)
    refine Or.inl ?_
    rw [← hparsΛf, hdec, xPars_append]
    exact Or.inl (hrec.2 (Finset.mem_coe.mpr hq))
  · -- the binders are unbound in the other system
    rintro Zs ⟨τ, M, N, hmem⟩ z hz hc
    exact absurd (lt_leafBase_of_mem_other (csBound_subset_xVars hc))
      (Nat.not_lt.mpr (binders_ge_of_mem_leafSys hPeqn hmem z hz))
  · -- and absent from its frame
    rintro Zs ⟨τ, M, N, hmem⟩
    obtain ⟨M₁, N₁, hmem', -, -⟩ := exists_eqn_of_mem_xSubstSo hmem
    have hge := binders_ge_of_mem_leafSys hPeqn hmem'
    refine ⟨fun p hp hc => ?_, fun υ M' t hkn i q hq hqZ => ?_⟩
    · rw [xPars_ofCSystem] at hc
      exact absurd (lt_leafBase_of_mem_other (csPars_subset_xVars hc)) (Nat.not_lt.mpr (hge p hp))
    · obtain ⟨w, hpub'⟩ := exists_pub_of_mem_ofCSystem_know hkn
      simp only [Val.isubst, Term.varFinset_subst, Finset.mem_biUnion] at hq
      obtain ⟨r, hr, hq⟩ := hq
      have hr' : r.2 < leafBase x.1.1 x.1.2 (withTestCS (inclN Γ₀ Γ₂) Γ₂) :=
        lt_leafBase_of_mem_other
          (mem_xVars_of_mem_xValVars (mem_xValVars_ofCSystem_of_pub hpub' i hr))
      have hA : ∀ (υ' : sig.Srt) (w' : var υ') (t' : Val sig var Unit υ'),
          Item.pub w' t' ∈ withTestCS (inclN Γ₀ Γ₂) Γ₂ → ∀ (i' : Unit), ∀ q' ∈ (t' i').varFinset,
            q'.2 < leafBase x.1.1 x.1.2 (withTestCS (inclN Γ₀ Γ₂) Γ₂) :=
        fun _ _ _ hpub'' i' _ hq' => lt_leafBase_of_mem_other
          (mem_xVars_of_mem_xValVars (mem_xValVars_ofCSystem_of_pub hpub'' i' hq'))
      have hB : ∀ (υ' : sig.Srt) (z : var υ'), (⟨υ', z⟩ : Sigma var) ∈
          csDed (withTestCS (inclN Γ₀ Γ₂) Γ₂) →
          ∀ q' ∈ (csRead (testW (inclN Γ₀ Γ₂) Γ₀) (withTestCS (inclN Γ₀ Γ₂) Γ₂) rc υ' z).varFinset,
            q'.2 < leafBase x.1.1 x.1.2 (withTestCS (inclN Γ₀ Γ₂) Γ₂) := by
        intro υ' z hz q' hq'
        rw [csRead_of_not_mem (hwfΓ'.csDed_not_csPars _ hz)] at hq'
        rcases hrcvars₀ ⟨υ', testW (inclN Γ₀ Γ₂) Γ₀ υ' z⟩ q' hq' with h' | rfl
        · exact lt_leafBase_of_mem_leaf (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _
            (xPars_subset_xBound _ (by rwa [xPars_xCore] at h'))))
        · have hz' : (⟨υ', z⟩ : Sigma var) ∈ csDed (withTestCS (inclN Γ₀ Γ₂) Γ₀) := by
            rwa [hded']
          have hded : (⟨υ', testW (inclN Γ₀ Γ₂) Γ₀ υ' z⟩ : Sigma var) ∈
              xDed (encodedTest (inclN Γ₀ Γ₂) Γ₀) := by
            rw [encodedTest, xDed_ofCSystemW]
            exact ⟨⟨υ', z⟩, hz', rfl⟩
          exact lt_leafBase_of_mem_leaf (xSoDom_subset_xVars _ (hkeepΛ _ hded))
      rcases fo_vars_cases (P := fun q : Sigma var =>
          q.2 < leafBase x.1.1 x.1.2 (withTestCS (inclN Γ₀ Γ₂) Γ₂)) _ _ hA hB r.1 r.2 i q hq
        with hlt | rfl
      · exact absurd hlt (Nat.not_lt.mpr (hge q hqZ))
      · exact absurd hr' (Nat.not_lt.mpr (hge _ hqZ))
  · -- every equation of the tested system holds under the canonical solution, in the other frame
    rw [leafSys_eq] at hmem
    rcases List.mem_append.mp hmem with h' | h'
    · exact absurd (mem_xCore.mp h').2 fun hc => hc trivial
    · rcases List.mem_append.mp h' with h' | h'
      · exact valid_of_holdsTest hconf hown Zs τ M N h'
      · exact valid_of_holdsTest hconf hpend Zs τ M N h'
  · -- the constants are new in the other system's values
    rintro υ w t hmem i ⟨f, hf, hocc⟩
    exact freshConsts_backSo_not_mem_extra hf (mem_xOpFinset_of_occursOp
      ⟨XItem.know (Term.var w) t, mem_ofCSystem_know_of_pub hmem, Or.inr ⟨i, hocc⟩⟩)
  · rintro υ u v hmem i
    refine ⟨fun ⟨f, hf, hocc⟩ => ?_, fun ⟨f, hf, hocc⟩ => ?_⟩
    · exact freshConsts_backSo_not_mem_extra hf (mem_xOpFinset_of_occursOp
        ⟨XItem.eq u v, mem_ofCSystem_eq hmem, Or.inl ⟨i, hocc⟩⟩)
    · exact freshConsts_backSo_not_mem_extra hf (mem_xOpFinset_of_occursOp
        ⟨XItem.eq u v, mem_ofCSystem_eq hmem, Or.inr ⟨i, hocc⟩⟩)
  · -- the recipe at a constraint of the other system is legal at its position there
    intro Γ₁' Γ₂' υ z hdec' p hp
    obtain ⟨Γ₁, Γ₂'', hdecS, hsh⟩ := exists_dec_of_csShape (Γ := withTestCS (inclN Γ₀ Γ₂) Γ₀)
      (by rw [hshape', hdec'])
    have hat : XSoAt (xPars (ofCSystemW (testW (inclN Γ₀ Γ₂) Γ₀) Γ₁))
        ⟨υ, testW (inclN Γ₀ Γ₂) Γ₀ υ z⟩ (encodedTest (inclN Γ₀ Γ₂) Γ₀) := by
      rw [encodedTest, hdecS, ofCSystemW_append, ofCSystemW_cons]
      change XSoAt _ _ (_ ++ XItem.ded (testW (inclN Γ₀ Γ₂) Γ₀ υ z)
        (fun _ : Unit => (Term.var z : Term sig var υ)) :: _)
      exact xSoAt_of_dec rfl subset_rfl
    have hatΛf : XSoAt (xPars (ofCSystemW (testW (inclN Γ₀ Γ₂) Γ₀) Γ₁))
        ⟨υ, testW (inclN Γ₀ Γ₂) Γ₀ υ z⟩ (leafSys x.1.1 x.1.2 (withTestCS (inclN Γ₀ Γ₂) Γ₂)) :=
      xSoAt_append.mpr (Or.inl (xSoAt_xCore (hkeeps _ _ hat)))
    have hrec := recipeIn_of_xSoAt hwfΛf hrcOk hsat hatΛf
    have hpΓ₁ := hrec.2 (Finset.mem_coe.mpr hp)
    rw [xPars_ofCSystemW] at hpΓ₁
    exact Or.inl (by rwa [← csPars_eq_of_csShape hsh])
  · -- the input's recipe at that constraint is legal there too
    intro Γ₁' Γ₂' υ z hdec'
    obtain ⟨Γ₁, Γ₂'', hdecS, hsh⟩ := exists_dec_of_csShape (Γ := withTestCS (inclN Γ₀ Γ₂) Γ₀)
      (by rw [hshape', hdec'])
    have hz : (⟨υ, z⟩ : Sigma var) ∈ csDed (withTestCS (inclN Γ₀ Γ₂) Γ₀) :=
      List.mem_map.mpr ⟨Item.ded z, by
        rw [hdecS]; exact List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
    rw [rcW_apply hWinj, rcOfSol_of_mem_csDed hwfS hz]
    have hsol' : Sol (RuleList.toRules R₀) ((Γ₁ ++ [Item.ded z]) ++ Γ₂'') θ := by
      rw [List.append_assoc, List.singleton_append, ← hdecS]
      exact hsol
    have hrec : Recipe Γ₁ (θ υ z) := (Sol_snoc.mp (Sol_of_append hsol')).2
    exact ⟨hrec.1, by rw [← csPars_eq_of_csShape hsh]; exact hrec.2⟩
  · -- the constraint's name is a second-order variable of the leaf, and a kept one
    intro Γ₁' Γ₂' υ z hdec'
    have hz : (⟨υ, z⟩ : Sigma var) ∈ csDed (withTestCS (inclN Γ₀ Γ₂) Γ₂) :=
      List.mem_map.mpr ⟨Item.ded z, by
        rw [hdec']; exact List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
    have hded : (⟨υ, testW (inclN Γ₀ Γ₂) Γ₀ υ z⟩ : Sigma var) ∈
        xDed (encodedTest (inclN Γ₀ Γ₂) Γ₀) := by
      rw [encodedTest, xDed_ofCSystemW]
      exact ⟨⟨υ, z⟩, by rwa [hded'], rfl⟩
    exact ⟨mem_xSoVars_leafSys hPeqn hsepΛ (hkeepΛ _ hded), Or.inr (Or.inl hded)⟩


/-- **And S-equivalence**: the inclusion test passed both ways is the two inclusions at the tool's
test pair, which is fresh for both systems, and one fresh pair is all S-equivalence asks
(`sEquivAt_of_cEquiv_sTest`). The two systems are then S-equivalent in chapter 3's sense, at every
sort — the tool's signature has one. -/
theorem sEquiv_of_includeTest {R₀ : List (Rule sig var)} {Γ₀ Γ₂ : CSystem sig var Unit}
    {hwf : sysWFTest Γ₀ = true} {hwf₂ : sysWFTest Γ₂ = true} {hsub : subtermPropertyTest R₀ = true}
    (hconf : Confluent (RuleList.toRules R₀))
    (hshape : shapeTest Γ₀ Γ₂ = true) (hpos₀ : positiveTest Γ₀ = true)
    (hpos₂ : positiveTest Γ₂ = true)
    (h₁ : includeTest R₀ Γ₀ Γ₂ hwf hsub = true)
    (h₂ : includeTest R₀ Γ₂ Γ₀ hwf₂ hsub = true) :
    SEquiv (RuleList.toRules R₀) Γ₀ Γ₂ := by
  intro τ
  cases τ
  have hn : inclN Γ₂ Γ₀ = inclN Γ₀ Γ₂ := max_comm _ _
  have hshape' : shapeTest Γ₂ Γ₀ = true :=
    decide_eq_true (csShape_eq_of_shapeTest hshape).symm
  have hn₀ : maxVar Γ₀ ≤ inclN Γ₀ Γ₂ := le_max_left _ _
  have hn₂ : maxVar Γ₂ ≤ inclN Γ₀ Γ₂ := le_max_right _ _
  refine sEquivAt_of_cEquiv_sTest (x := (testFo (inclN Γ₀ Γ₂)).1) (y := (testFo (inclN Γ₀ Γ₂)).2)
    ?_ ?_ ?_ ?_ ?_ fun θ => ⟨fun hs => ?_, fun hs => ?_⟩
  · simp only [ne_eq, Sigma.mk.injEq, heq_eq_eq, true_and]
    exact testFo_ne _
  · exact fun hc => absurd (lt_maxVar (csBound_subset_xVars hc))
      (by simpa using not_lt_testFo_fst hn₀)
  · exact fun hc => absurd (lt_maxVar (csBound_subset_xVars hc))
      (by simpa using not_lt_testFo_snd hn₀)
  · exact fun hc => absurd (lt_maxVar (csBound_subset_xVars hc))
      (by simpa using not_lt_testFo_fst hn₂)
  · exact fun hc => absurd (lt_maxVar (csBound_subset_xVars hc))
      (by simpa using not_lt_testFo_snd hn₂)
  · exact sol_of_includeTest hconf hwf₂ hshape hpos₂ h₁ hs
  · have h := sol_of_includeTest hconf hwf hshape' hpos₀ h₂ (θ := θ)
    rw [hn] at h
    exact h hs

end Tool
