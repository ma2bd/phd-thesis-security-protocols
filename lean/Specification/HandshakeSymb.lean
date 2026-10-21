import Specification.Handshake
import Specification.Symbolic

/-!
# The constraint systems of `ex:handshake_sys`, `ex:handshake_equiv` and `ex:handshake_passive`

The three examples of §3.4.1 are about the *same* protocol as `ex:handshake0` — the Handshake
protocol over a deterministic surjective cipher — so they are carried out here in the concrete
signature and theory of `Specification.Handshake`.

* **`ex:handshake_sys`.** The main session of the protocol, written "à la main" as a constraint
  system `Σ = Φ; 𝒞`, is feasible: `satisfiable_sysMain`. The thesis' arities `ar(X₁) = 1` and
  `ar(X₂) = 2` are the *positions* of the two `ded` items here, the arity of a second-order
  variable being the number of messages published before it, so the system is the chronological
  list `w₁ ▷ {N}ₖ`, `X₁ ▷? x₁`, `w₂ ▷ {f(dec(x₁,k))}ₖ`, `X₂ ▷? x₂`, `dec(x₂,k) =ᴱ? f(N)`. The
  solution is the normal run, `X₁ ↦ w₁` and `X₂ ↦ w₂`.

* **`ex:handshake_equiv`.** Publishing the true key and publishing another private constant give two
  systems that are *equivalent* but not *S-equivalent* (`cEquiv_sysKey`, `not_sEquiv_sysKey`).
  Equivalence is immediate here: the extra item is a publication, and a publication asks nothing of
  a solution. S-equivalence fails on the test `f(dec(w₁,w₃)) =ᴱ? dec(w₂,w₃)`, which the two recipes
  of arity 3 the definition allows can write: with the true key both sides convert to `f(N)`, and
  with the other constant the model of `Specification.Handshake` separates them — they are `κ · φ`
  and `φ · κ`, exactly the two terms of the dictionary attack of `ex:handshake_guessing`, as the
  thesis remarks.

* **`ex:handshake_passive`.** On a *closed* frame with no constraints, S-equivalence is static
  equivalence: `sEquiv_iff_static`, stated for an arbitrary signature since nothing of the protocol
  is used.
-/

namespace Specification

namespace Handshake

open Preliminaires

/-! ## The parameters and variables the systems use -/

/-- The parameter naming the first message. -/
def w₁ : var () := 0

/-- The variable of the message the attacker sends first. -/
def x₁ : var () := 1

/-- The parameter naming the second message. -/
def w₂ : var () := 2

/-- The variable of the message it sends next. -/
def x₂ : var () := 3

/-- The parameter naming the key that `ex:handshake_equiv` publishes. -/
def w₃ : var () := 4

/-- The variables of the test of `ex:handshake_equiv`. -/
def vt₁ : var () := 5

/-- … and its second variable. -/
def vt₂ : var () := 6

/-- The other private constant of `ex:handshake_equiv`. -/
def key' : Term sig var () := nmT 2

/-! ## `ex:handshake_sys`: the main session is feasible -/

/-- The frame after the first message. -/
def frame₁ : CSystem sig var Unit := [] ++ [Item.pub (τ := ()) w₁ (constVal msg₁)]

/-- … and the constraint that the attacker builds the message `B` receives. -/
def sys₂ : CSystem sig var Unit := frame₁ ++ [Item.ded (τ := ()) x₁]

/-- … then `B` answers, its message depending on what it received. -/
def sys₃ : CSystem sig var Unit :=
  sys₂ ++ [Item.pub (τ := ()) w₂ (constVal (encT (fT (decT (.var x₁) key)) key))]

/-- … and the attacker builds the message `A` receives. -/
def sys₄ : CSystem sig var Unit := sys₃ ++ [Item.ded (τ := ()) x₂]

/-- **The system of `ex:handshake_sys`**: the run succeeds when `A`'s test does. -/
def sysMain : CSystem sig var Unit :=
  sys₄ ++ [Item.eq (constVal (decT (.var x₂) key)) (constVal (fT nonce))]

/-- The recipes of the normal run: the attacker forwards the two messages. -/
noncomputable def θmain : Subst sig var var := fun _ i =>
  if i = x₁ then .var w₁ else if i = x₂ then .var w₂ else .var i

@[simp] theorem θmain_x₁ : θmain () x₁ = .var w₁ := by simp [θmain]

@[simp] theorem θmain_x₂ : θmain () x₂ = .var w₂ := by
  simp only [θmain, x₂, x₁]
  norm_num

/-- The value the first parameter names. -/
theorem fo_frame₁_w₁ : fo θmain frame₁ () w₁ = constVal msg₁ := by
  rw [frame₁, fo_append_pub, fo_nil, Val.isubst_dsubstVars, updSubst_self]

theorem fo_sys₂_w₁ : fo θmain sys₂ () w₁ = constVal msg₁ := by
  rw [sys₂, fo_append_ded, updSubst_of_ne _ _ _ _ (by simp [w₁, x₁]), fo_frame₁_w₁]

theorem fo_sys₂_x₁ : fo θmain sys₂ () x₁ = constVal msg₁ := by
  rw [sys₂, fo_append_ded, updSubst_self, θmain_x₁]
  funext i
  rw [dsubst_var, fo_frame₁_w₁]

/-- The value the second parameter names: what `B` answers to the first message. -/
theorem fo_sys₃_w₂ : fo θmain sys₃ () w₂ = constVal (encT (fT (decT msg₁ key)) key) := by
  rw [sys₃, fo_append_pub, updSubst_self]
  funext i
  simp only [Val.isubst, constVal, subst_encT, subst_fT, subst_decT, subst_key, Term.subst_var]
  rw [show fo θmain sys₂ () x₁ i = msg₁ from congrFun fo_sys₂_x₁ i]

theorem fo_sys₄_x₂ : fo θmain sys₄ () x₂ = constVal (encT (fT (decT msg₁ key)) key) := by
  rw [sys₄, fo_append_ded, updSubst_self, θmain_x₂]
  funext i
  rw [dsubst_var, fo_sys₃_w₂]

/-- The normal run solves the system of `ex:handshake_sys`. -/
theorem sol_sysMain : Sol E sysMain θmain := by
  rw [sysMain, Sol_snoc]
  refine ⟨?_, ?_⟩
  · rw [sys₄, Sol_snoc]
    refine ⟨?_, ?_⟩
    · rw [sys₃, Sol_snoc]
      refine ⟨?_, trivial⟩
      rw [sys₂, Sol_snoc]
      refine ⟨?_, ?_⟩
      · rw [frame₁, Sol_snoc]
        exact ⟨Sol_nil, trivial⟩
      · rw [ItemOk, θmain_x₁]
        refine ⟨pubTerm_var _, ?_⟩
        rw [Term.varFinset_var, Finset.coe_singleton, Set.singleton_subset_iff, frame₁]
        simp [csPars, Item.par]
    · rw [ItemOk, θmain_x₂]
      refine ⟨pubTerm_var _, ?_⟩
      rw [Term.varFinset_var, Finset.coe_singleton, Set.singleton_subset_iff, sys₃, sys₂, frame₁]
      simp [csPars, Item.par]
  · rw [ItemOk]
    intro i
    simp only [Val.isubst, constVal, subst_decT, subst_fT, subst_key, nonce, subst_nmT,
      Term.subst_var]
    rw [show fo θmain sys₄ () x₂ i = encT (fT (decT msg₁ key)) key from congrFun fo_sys₄_x₂ i]
    exact .trans _ _ _ (.rel _ _ (step_dec (fT (decT msg₁ key)) key))
      (conv_fT (.rel _ _ (step_dec nonce key)))

/-- **`ex:handshake_sys`**: the system of the main session is satisfiable, the solution being the
normal run of the protocol. -/
theorem satisfiable_sysMain : Satisfiable E sysMain := ⟨θmain, sol_sysMain⟩

/-! ## `ex:handshake_equiv`: equivalent but not S-equivalent -/

/-- The system of `ex:handshake_sys` with a third message published. -/
def sysKey (t : Term sig var ()) : CSystem sig var Unit :=
  sysMain ++ [Item.pub (τ := ()) w₃ (constVal t)]

/-- **The two systems of `ex:handshake_equiv` are equivalent**: the item they differ by is a
publication, and a publication asks nothing of a solution. -/
theorem cEquiv_sysKey (t t' : Term sig var ()) : CEquiv E (sysKey t) (sysKey t') := by
  intro θ
  rw [sysKey, sysKey, Sol_snoc, Sol_snoc]
  exact Iff.rfl

/-- The first recipe of the test: `f(dec(w₁,w₃))`. -/
def testM : Term sig var () := fT (decT (.var w₁) (.var w₃))

/-- The second: `dec(w₂,w₃)`. -/
def testN : Term sig var () := decT (.var w₂) (.var w₃)

theorem fo_sysMain_w₁ : fo θmain sysMain () w₁ = constVal msg₁ := by
  rw [sysMain, fo_append_eq, sys₄, fo_append_ded,
    updSubst_of_ne _ _ _ _ (by simp [w₁, x₂]), sys₃, fo_append_pub,
    updSubst_of_ne _ _ _ _ (by simp [w₁, w₂]), fo_sys₂_w₁]

theorem fo_sysMain_w₂ : fo θmain sysMain () w₂ = constVal (encT (fT (decT msg₁ key)) key) := by
  rw [sysMain, fo_append_eq, sys₄, fo_append_ded,
    updSubst_of_ne _ _ _ _ (by simp [w₂, x₂]), fo_sys₃_w₂]

theorem fo_sysKey_w₁ (t : Term sig var ()) : fo θmain (sysKey t) () w₁ = constVal msg₁ := by
  rw [sysKey, fo_append_pub, updSubst_of_ne _ _ _ _ (by simp [w₁, w₃]), fo_sysMain_w₁]

theorem fo_sysKey_w₂ (t : Term sig var ()) :
    fo θmain (sysKey t) () w₂ = constVal (encT (fT (decT msg₁ key)) key) := by
  rw [sysKey, fo_append_pub, updSubst_of_ne _ _ _ _ (by simp [w₂, w₃]), fo_sysMain_w₂]

theorem fo_sysKey_w₃ {t : Term sig var ()} (ht : t.varFinset = ∅) :
    fo θmain (sysKey t) () w₃ = constVal t := by
  rw [sysKey, fo_append_pub, updSubst_self]
  exact Val.isubst_closed (u := constVal t) fun _ => ht

/-- What the first recipe computes. -/
theorem dsubst_testM {t : Term sig var ()} (ht : t.varFinset = ∅) :
    dsubst (fo θmain (sysKey t)) testM = constVal (fT (decT msg₁ t)) := by
  funext i
  simp only [dsubst, testM, constVal, subst_fT, subst_decT, Term.subst_var]
  rw [show fo θmain (sysKey t) () w₁ i = msg₁ from congrFun (fo_sysKey_w₁ t) i,
    show fo θmain (sysKey t) () w₃ i = t from congrFun (fo_sysKey_w₃ ht) i]

/-- And what the second computes. -/
theorem dsubst_testN {t : Term sig var ()} (ht : t.varFinset = ∅) :
    dsubst (fo θmain (sysKey t)) testN
      = constVal (decT (encT (fT (decT msg₁ key)) key) t) := by
  funext i
  simp only [dsubst, testN, constVal, subst_decT, Term.subst_var]
  rw [show fo θmain (sysKey t) () w₂ i = encT (fT (decT msg₁ key)) key from
      congrFun (fo_sysKey_w₂ t) i,
    show fo θmain (sysKey t) () w₃ i = t from congrFun (fo_sysKey_w₃ ht) i]

theorem varFinset_nmT (i : ℕ) : (nmT i : Term sig var ()).varFinset = ∅ :=
  varFinset_constTerm _ _

theorem varFinset_key : (key : Term sig var ()).varFinset = ∅ := varFinset_nmT 1

theorem varFinset_key' : (key' : Term sig var ()).varFinset = ∅ := varFinset_nmT 2

/-- **With the true key the test succeeds**: both sides convert to `f(N)`. -/
theorem conv_test_w₃_key :
    Conv E (fT (decT msg₁ key)) (decT (encT (fT (decT msg₁ key)) key) key) :=
  .symm _ _ (.rel _ _ (step_dec (fT (decT msg₁ key)) key))

/-- **With the other constant it fails**: the model sends the two sides to `κ · φ` and `φ · κ`, the
two terms of the dictionary attack of `ex:handshake_guessing`. -/
theorem not_conv_test_w₃_key' :
    ¬ Conv E (fT (decT msg₁ key')) (decT (encT (fT (decT msg₁ key)) key) key') := by
  refine not_conv_of_eval_ne (ρ := fun _ => (1 : Sem)) ?_
  simp only [msg₁, nonce, key, key', eval_fT, eval_decT, eval_encT, eval_nmT]
  decide

/-- The system is solved by the normal run, whatever it publishes third. -/
theorem sol_sysKey (t : Term sig var ()) : Sol E (sysKey t) θmain := by
  rw [sysKey, Sol_snoc]
  exact ⟨sol_sysMain, trivial⟩

theorem mem_csPars_sysKey_w₁ (t : Term sig var ()) :
    (⟨(), w₁⟩ : Sigma var) ∈ csPars (sysKey t) := by
  rw [sysKey, sysMain, sys₄, sys₃, sys₂, frame₁]
  simp [csPars, Item.par]

theorem mem_csPars_sysKey_w₂ (t : Term sig var ()) :
    (⟨(), w₂⟩ : Sigma var) ∈ csPars (sysKey t) := by
  rw [sysKey, sysMain, sys₄, sys₃, sys₂, frame₁]
  simp [csPars, Item.par]

theorem mem_csPars_sysKey_w₃ (t : Term sig var ()) :
    (⟨(), w₃⟩ : Sigma var) ∈ csPars (sysKey t) := by
  rw [sysKey, sysMain, sys₄, sys₃, sys₂, frame₁]
  simp [csPars, Item.par]

/-- Both recipes are recipes over the three messages published. -/
theorem recipe_testM (t : Term sig var ()) : Recipe (sysKey t) testM := by
  refine ⟨pubTerm_fT (pubTerm_decT (pubTerm_var _) (pubTerm_var _)), ?_⟩
  rw [testM]
  simp only [varFinset_fT, varFinset_decT, Term.varFinset_var, Finset.coe_union,
    Finset.coe_singleton, Set.union_subset_iff, Set.singleton_subset_iff]
  exact ⟨mem_csPars_sysKey_w₁ t, mem_csPars_sysKey_w₃ t⟩

theorem recipe_testN (t : Term sig var ()) : Recipe (sysKey t) testN := by
  refine ⟨pubTerm_decT (pubTerm_var _) (pubTerm_var _), ?_⟩
  rw [testN]
  simp only [varFinset_decT, Term.varFinset_var, Finset.coe_union, Finset.coe_singleton,
    Set.union_subset_iff, Set.singleton_subset_iff]
  exact ⟨mem_csPars_sysKey_w₂ t, mem_csPars_sysKey_w₃ t⟩

/-- **`ex:handshake_equiv`**: the two systems are *not* S-equivalent — the test of arity 3 tells
them apart, which is the dictionary attack of `ex:handshake_guessing` read on constraint systems. -/
theorem not_sEquiv_sysKey : ¬ SEquiv E (sysKey key) (sysKey key') := by
  intro h
  have hkey : Val.Eqv E (dsubst (fo θmain (sysKey key)) testM)
      (dsubst (fo θmain (sysKey key)) testN) := by
    intro i
    rw [show dsubst (fo θmain (sysKey key)) testM i = fT (decT msg₁ key) from
        congrFun (dsubst_testM varFinset_key) i,
      show dsubst (fo θmain (sysKey key)) testN i
        = decT (encT (fT (decT msg₁ key)) key) key from congrFun (dsubst_testN varFinset_key) i]
    exact conv_test_w₃_key
  have h1 := (sEquivAt_iff.mp (h ()) testM testN θmain).mp
    ⟨sol_sysKey key, recipe_testM key, recipe_testN key, hkey⟩
  refine not_conv_test_w₃_key' ?_
  have h2 := h1.2.2.2 ()
  rw [show dsubst (fo θmain (sysKey key')) testM () = fT (decT msg₁ key') from
      congrFun (dsubst_testM varFinset_key') (),
    show dsubst (fo θmain (sysKey key')) testN ()
      = decT (encT (fT (decT msg₁ key)) key) key' from
      congrFun (dsubst_testN varFinset_key') ()] at h2
  exact h2

end Handshake

/-! ## `ex:handshake_passive`: on a frame, S-equivalence is static equivalence

Nothing of the protocol is used here, so the statement is for an arbitrary signature. A *frame*
is a system whose items all publish a message: it constrains no solution, and its first-order
solution does not depend on the second-order one. S-equivalence of two frames with the same
parameters is then exactly the static equivalence of §3.3 — every pair of recipes takes equal
values in one exactly when it does in the other — which is the thesis' "la S-équivalence est une
généralisation de l'équivalence statique au cas d'un adversaire actif". -/

section Static

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-- A *frame*: every item publishes a message. -/
def IsFrame (Γ : CSystem S α ι) : Prop :=
  ∀ it ∈ Γ, ∃ (τ : S.Srt) (w : α τ) (t : Val S α ι τ), it = Item.pub w t

@[simp] theorem isFrame_nil : IsFrame ([] : CSystem S α ι) := by simp [IsFrame]

theorem IsFrame.snoc_inv {Γ : CSystem S α ι} {it : Item S α ι} (h : IsFrame (Γ ++ [it])) :
    IsFrame Γ ∧ ∃ (τ : S.Srt) (w : α τ) (t : Val S α ι τ), it = Item.pub w t :=
  ⟨fun it' hit' => h it' (List.mem_append.mpr (Or.inl hit')),
    h it (List.mem_append.mpr (Or.inr (by simp)))⟩

section Fo

variable [DecidableEq (Sigma α)]

/-- The first-order solution of a frame does not depend on the second-order one. -/
theorem fo_eq_of_isFrame : ∀ {Γ : CSystem S α ι}, IsFrame Γ →
    ∀ θ θ' : Subst S α α, fo θ Γ = fo θ' Γ := by
  intro Γ
  induction Γ using List.reverseRecOn with
  | nil => intro _ θ θ'; simp
  | append_singleton Γ it ih =>
    intro h θ θ'
    obtain ⟨hΓ, τ, w, t, rfl⟩ := h.snoc_inv
    rw [fo_append_pub, fo_append_pub, ih hΓ θ θ']

variable [Kinds S] {E : Rules S α}

/-- A frame asks nothing of a solution. -/
theorem sol_of_isFrame : ∀ {Γ : CSystem S α ι}, IsFrame Γ → ∀ θ : Subst S α α, Sol E Γ θ := by
  intro Γ
  induction Γ using List.reverseRecOn with
  | nil => intro _ θ; exact Sol_nil
  | append_singleton Γ it ih =>
    intro h θ
    obtain ⟨hΓ, τ, w, t, rfl⟩ := h.snoc_inv
    exact Sol_snoc.mpr ⟨ih hΓ θ, trivial⟩

/-- Recipes only depend on the parameters, so two frames with the same ones have the same
recipes. -/
theorem recipe_congr_pars {Γ Δ : CSystem S α ι} (h : csPars Γ = csPars Δ) {τ : S.Srt}
    {M : Term S α τ} : Recipe Γ M ↔ Recipe Δ M := by
  rw [Recipe, Recipe, h]

/-- **`ex:handshake_passive`**: two frames with the same parameters are S-equivalent exactly when
they are
*statically* equivalent. -/
theorem sEquiv_iff_static [∀ τ : S.Srt, Infinite (α τ)] {Φ₁ Φ₂ : CSystem S α ι}
    (h₁ : IsFrame Φ₁) (h₂ : IsFrame Φ₂) (hpars : csPars Φ₁ = csPars Φ₂) (θ₀ : Subst S α α) :
    SEquiv E Φ₁ Φ₂ ↔ ∀ (τ : S.Srt) (M N : Term S α τ), Recipe Φ₁ M → Recipe Φ₁ N →
      (Val.Eqv E (dsubst (fo θ₀ Φ₁) M) (dsubst (fo θ₀ Φ₁) N) ↔
        Val.Eqv E (dsubst (fo θ₀ Φ₂) M) (dsubst (fo θ₀ Φ₂) N)) := by
  constructor
  · intro h τ M N hM hN
    have hiff := sEquivAt_iff.mp (h τ) M N θ₀
    constructor
    · intro he
      exact (hiff.mp ⟨sol_of_isFrame h₁ θ₀, hM, hN, he⟩).2.2.2
    · intro he
      exact (hiff.mpr ⟨sol_of_isFrame h₂ θ₀,
        (recipe_congr_pars hpars).mp hM, (recipe_congr_pars hpars).mp hN, he⟩).2.2.2
  · intro h τ
    rw [sEquivAt_iff]
    intro M N θ
    have hfo₁ : fo θ Φ₁ = fo θ₀ Φ₁ := fo_eq_of_isFrame h₁ θ θ₀
    have hfo₂ : fo θ Φ₂ = fo θ₀ Φ₂ := fo_eq_of_isFrame h₂ θ θ₀
    rw [hfo₁, hfo₂]
    constructor
    · rintro ⟨-, hM, hN, he⟩
      exact ⟨sol_of_isFrame h₂ θ, (recipe_congr_pars hpars).mp hM,
        (recipe_congr_pars hpars).mp hN, (h τ M N hM hN).mp he⟩
    · rintro ⟨-, hM, hN, he⟩
      have hM₁ := (recipe_congr_pars hpars).mpr hM
      have hN₁ := (recipe_congr_pars hpars).mpr hN
      exact ⟨sol_of_isFrame h₁ θ, hM₁, hN₁, (h τ M N hM₁ hN₁).mpr he⟩

end Fo

end Static

end Specification
