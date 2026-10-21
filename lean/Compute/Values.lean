import Compute.Deduce

/-!
# Which values a recipe computes

`Compute/Deduce.lean` searches the deduction relation the way `Discard` needs it: given a value,
which recipes compute it. `prop:syst_resolus`(2)'s witness needs the search the **other way round**
— given a recipe, which values it computes — and that is a different question, because a recipe may
compute more than one value: the frame may offer a rule for one of the recipe's subterms, and taking
that rule instead of evaluating the subterm gives a different answer.

That is not a curiosity. `examples/handshake.txt` reports the equation `enc(f(dec(w0,w2)),w2) ⋈ w1`,
whose first side evaluates — reading only the frame's parameters — to a **reducible** term, while
the rule `Context-1` made available for `dec(w0,w2)` gives it a normal value. `def:solutions_sce`(i)
asks the frame to derive the recipe to the value `λ` gives, not to evaluate it, so the witness is
free to take the second — which is why this file searches the values a recipe *can* be derived to
rather than computing the one `xEval` gives.

The recursion is the same as `deduceTerm`'s, `XDed`'s `app` rule reading the recipe's head and the
value's together, so the enumeration is finite for the same reason.
-/

namespace Compute

open Preliminaires Specification Procedure

variable {S : Signature} {α : S.Srt → Type} {ι : Type}
  [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Inhabited ι]

/-- The values a fact offers for a given recipe, read at the one index. -/
def factValues (F : List (XFact S α ι)) {τ : S.Srt} (M : Term S α τ) : List (Term S α τ) :=
  F.filterMap fun G =>
    if h : (⟨G.1, G.2.1⟩ : (υ : S.Srt) × Term S α υ) = ⟨τ, M⟩ then
      some (cast (congrArg (Term S α) (congrArg Sigma.fst h)) (G.2.2 default))
    else none

/-- **The converse of `xDed_of_mem_factValues`**: a fact of the list offers its own value. -/
theorem mem_factValues_of_mem [Subsingleton ι] {F : List (XFact S α ι)} {τ : S.Srt}
    {M : Term S α τ} {t : Val S α ι τ} (h : (⟨τ, M, t⟩ : XFact S α ι) ∈ F) :
    t (default : ι) ∈ factValues F M := by
  rw [factValues, List.mem_filterMap]
  exact ⟨⟨τ, M, t⟩, h, by simp⟩

variable [Kinds S]

theorem xDed_of_mem_factValues [Subsingleton ι] {F : List (XFact S α ι)} {τ : S.Srt}
    {M t : Term S α τ} (h : t ∈ factValues F M) : XDed {G | G ∈ F} M (fun _ => t) := by
  rw [factValues, List.mem_filterMap] at h
  obtain ⟨G, hG, ht⟩ := h
  split at ht
  case isFalse => exact absurd ht (by simp)
  case isTrue hq =>
    obtain ⟨rfl, hz⟩ := Sigma.mk.injEq .. ▸ hq
    cases eq_of_heq hz
    rw [Option.some.injEq] at ht
    subst ht
    have hval : (fun _ : ι => G.2.2 default) = G.2.2 :=
      funext fun i => by rw [Subsingleton.elim i default]
    have hfact : XDed {G | G ∈ F} G.2.1 (fun _ : ι => G.2.2 default) := by
      rw [hval]; exact XDed.fact hG
    exact hfact

variable [DecidablePred (Kinds.Pub (S := S))]

/-- **Every value a given recipe computes out of the facts.** -/
def valuesTerm (F : List (XFact S α ι)) : ∀ {τ : S.Srt}, Term S α τ → List (Term S α τ)
  | _, .var X => factValues F (Term.var X)
  | _, .app f hf Ms =>
    factValues F (Term.app f hf Ms) ++
      (if Kinds.Pub f then
        (piList fun i => valuesTerm F (Ms i)).map fun ts => Term.app f hf ts
      else [])

/-- **Soundness**: every value it offers is one the recipe computes. -/
theorem valuesTerm_sound [Subsingleton ι] {F : List (XFact S α ι)} :
    ∀ {τ : S.Srt} {M t : Term S α τ},
      t ∈ valuesTerm F M → XDed {G | G ∈ F} M (fun _ => t)
  | _, .var X, t, h => xDed_of_mem_factValues h
  | _, .app f hf Ms, t, h => by
    rw [valuesTerm, List.mem_append] at h
    rcases h with h | h
    · exact xDed_of_mem_factValues h
    · split at h
      case isFalse => exact absurd h (by simp)
      case isTrue hpub =>
        obtain ⟨ts, hts, rfl⟩ := List.mem_map.mp h
        exact XDed.app hf hpub Ms (fun i _ => ts i)
          fun i => valuesTerm_sound ((mem_piList _ ts).mp hts i)

/-- **The values a recipe computes**, as values: there being one index, a term is a value. -/
def values (F : List (XFact S α ι)) {τ : S.Srt} (M : Term S α τ) : List (Val S α ι τ) :=
  (valuesTerm F M).map fun t _ => t

theorem values_sound [Subsingleton ι] {F : List (XFact S α ι)} {τ : S.Srt}
    {M : Term S α τ} {v : Val S α ι τ} (h : v ∈ values F M) : XDed {G | G ∈ F} M v := by
  rw [values, List.mem_map] at h
  obtain ⟨t, ht, rfl⟩ := h
  exact valuesTerm_sound ht

/-! ## And nothing is missed

The enumeration recurses on the recipe, and `XDed` has exactly two ways to compute a value by one:
a fact of the list, or a public symbol applied to values the arguments compute. So the search is
not only sound but **complete**, and that is what makes a negative answer worth something: when
`Tool.dedNormTest?` returns `none` it is not that the tool failed to find a normal value the frame
derives the recipe to, it is that there is none.
-/

theorem valuesTerm_complete [Subsingleton ι] {F : List (XFact S α ι)} :
    ∀ {τ : S.Srt} {M : Term S α τ} {u : Val S α ι τ}, XDed {G | G ∈ F} M u →
      u (default : ι) ∈ valuesTerm F M := by
  intro τ M u h
  induction h with
  | @fact υ N v hk =>
    cases N with
    | var z => exact mem_factValues_of_mem hk
    | app g hg args => exact List.mem_append.mpr (Or.inl (mem_factValues_of_mem hk))
  | @app υ f hf hpub Ms ts hded ih =>
    refine List.mem_append.mpr (Or.inr ?_)
    split
    case isFalse hc => exact absurd hpub hc
    case isTrue =>
      exact List.mem_map.mpr ⟨fun i => ts i (default : ι), (mem_piList _ _).mpr ih, rfl⟩

/-- **So the search is complete**: every value the recipe computes is one it offers. -/
theorem values_complete [Subsingleton ι] {F : List (XFact S α ι)} {τ : S.Srt}
    {M : Term S α τ} {u : Val S α ι τ} (h : XDed {G | G ∈ F} M u) : u ∈ values F M := by
  rw [values, List.mem_map]
  refine ⟨u (default : ι), valuesTerm_complete h, ?_⟩
  funext i
  rw [Subsingleton.elim i (default : ι)]

end Compute
