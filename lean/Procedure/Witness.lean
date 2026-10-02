import Procedure.Main
import Procedure.Covering
import Procedure.Deduc

/-!
# §4.4's witnesses: a derivation read as a context over the system's own recipes

Three of §4.4's ten lemmas build their `λ'` rather than inherit it: `Coalesce`, `Narrowing` and
`Discard`. All three start from the same reading of the hypothesis `θ, λ ⊨ Σ`: the constraints of
`𝒞` are a system of second-order equations
```
X₁ =? C₁[M₁,…,M_m]   …   X_n =? C_n[M₁,…,M_m]
```
where the `Cᵢ` are *public contexts* and the `Mⱼ` are the recipes of the environment rules the
deduction of each constraint used. That system is what Lemma 4.18 (`Procedure/SoUnif.lean`) asks
for, and it is nothing but the derivation `λ(Xᵢ) ▷_{Φλ} sᵢλ` read off as a term: `XDed`'s `app` case
is the context, its `fact` case the rules.

This file makes that reading precise in the form the three lemmas need — with the uses of **one**
designated environment rule left open, as a variable `X₀` the system does not mention. Filling the
hole with the rule's own recipe gives the derivation back; filling it with any recipe that deduces
the same value from the *other* rules gives a derivation over the system without that rule, for any
assignment of recipes — which is what `Discard` does, and what makes the thesis' `U₀{X₀ ↦ M}` and
`U₀{X₀ ↦ N}` two readings of one context.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## What a fact of a system is -/

section Facts

variable {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ : XSystem S α ι}

/-- **The facts a system offers are its parameters and its environment rules**, read under the
assignment. -/
theorem mem_xFacts_iff {τ : S.Srt} {P : Term S α τ} {v : Val S α ι τ} :
    (⟨τ, P, v⟩ : XFact S α ι) ∈ xFacts rc lv Γ ↔
      (∃ (w : α τ) (t : Val S α ι τ), P = .var w ∧ v = Val.isubst lv t ∧ XItem.pub w t ∈ Γ) ∨
        ∃ (M : Term S α τ) (t : Val S α ι τ), P = M.subst rc ∧ v = Val.isubst lv t ∧
          XItem.know M t ∈ Γ := by
  constructor
  · intro h
    obtain ⟨it, hit, hfact⟩ := List.mem_map.mp h
    cases it with
    | @pub τ' w u =>
      have hf : some (⟨τ', (Term.var w, Val.isubst lv u)⟩ : XFact S α ι) = some ⟨τ, (P, v)⟩ := hfact
      simp only [Option.some.injEq, Sigma.mk.injEq] at hf
      obtain ⟨rfl, h2⟩ := hf
      obtain ⟨hP, hu⟩ := Prod.ext_iff.mp (eq_of_heq h2)
      exact Or.inl ⟨w, u, hP.symm, hu.symm, hit⟩
    | @know τ' N u =>
      have hf : some (⟨τ', (N.subst rc, Val.isubst lv u)⟩ : XFact S α ι) = some ⟨τ, (P, v)⟩ := hfact
      simp only [Option.some.injEq, Sigma.mk.injEq] at hf
      obtain ⟨rfl, h2⟩ := hf
      obtain ⟨hP, hu⟩ := Prod.ext_iff.mp (eq_of_heq h2)
      exact Or.inr ⟨N, u, hP.symm, hu.symm, hit⟩
    | _ => exact absurd hfact (by simp [XItem.fact])
  · rintro (⟨w, t, rfl, rfl, hit⟩ | ⟨M, t, rfl, rfl, hit⟩)
    · exact List.mem_map.mpr ⟨_, hit, rfl⟩
    · exact List.mem_map.mpr ⟨_, hit, rfl⟩

/-- **An environment rule of the system is a fact of it**, read under the assignment. For a
parameter that is the well-formedness of the recipes: the parameter's own recipe is itself. -/
theorem mem_xFacts_of_xRule (hrc : RcOk rc Γ) {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}
    (h : XRule Γ M t) : (⟨τ, M.subst rc, Val.isubst lv t⟩ : XFact S α ι) ∈ xFacts rc lv Γ := by
  rcases h with ⟨w, rfl, hit⟩ | hit
  · refine mem_xFacts_iff.mpr (Or.inl ⟨w, t, ?_, rfl, hit⟩)
    rw [Term.subst_var, hrc ⟨τ, w⟩ (List.mem_map.mpr ⟨_, hit, rfl⟩)]
  · exact mem_xFacts_iff.mpr (Or.inr ⟨M, t, rfl, rfl, hit⟩)

/-- **A public context over facts of the system derives**: this is the reading of
`exists_pub_ctx_of_xDed` in the other direction, and the clause the `Context` rules' premise carries
as `fill` — the derivation read again at whatever the step puts at the hole. -/
theorem xDed_subst_of_pub [Kinds S] [DecidableEq (Sigma α)] {F : Set (XFact S α ι)}
    {rc' : Subst S α α} {lv' : ∀ τ : S.Srt, α τ → Val S α ι τ} {ρ : Subst S α α}
    {vs : ∀ τ : S.Srt, α τ → Val S α ι τ} :
    ∀ {τ : S.Srt} {D : Term S α τ}, PubTerm D →
      (∀ p ∈ D.varFinset, XDed F ((ρ p.1 p.2).subst rc') (Val.isubst lv' (vs p.1 p.2))) →
      XDed F ((D.subst ρ).subst rc') (Val.isubst lv' (dsubst vs D))
  | _, .var x, _, hall => by
    refine hall ⟨_, x⟩ ?_
    rw [Term.varFinset_var]
    exact Finset.mem_singleton_self _
  | _, .app f hf Ds, hD, hall => by
    have hval : Val.isubst lv' (dsubst vs (Term.app f hf Ds))
        = fun j => Term.app f hf fun i => Val.isubst lv' (dsubst vs (Ds i)) j := by
      funext j
      rw [dsubst_app, Val.isubst, Term.subst_app]
      rfl
    rw [Term.subst_app, Term.subst_app, hval]
    refine XDed.app hf (hD f (Occurs.head hf Ds)) _ _ fun i => ?_
    refine xDed_subst_of_pub (fun g hg => hD g (Occurs.arg Ds i hg)) fun p hp => hall p ?_
    rw [Term.varFinset_app]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩

/-- **A public context over the system's own rules derives, under any assignment.** This is the
form the three constructions of §4.4 read a derivation in: the recipe side is the context over the
rules' recipes, the value side the same context over their values, and nothing about the assignment
enters but that it keeps the parameters. It is what gives a fresh second-order variable of a
`Context` step its recipe: the public context the hole's matched value is computed by. -/
theorem xDed_pub_ctx_of_xRules [Kinds S] [DecidableEq (Sigma α)] {ρ : Subst S α α}
    {vs : ∀ τ : S.Srt, α τ → Val S α ι τ} {τ : S.Srt} {D : Term S α τ} (hD : PubTerm D)
    (hrules : ∀ p ∈ D.varFinset, XRule Γ (ρ p.1 p.2) (vs p.1 p.2)) (rc' : Subst S α α)
    (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ) (hrc' : RcOk rc' Γ) :
    XDed (xFacts rc' lv' Γ) ((D.subst ρ).subst rc') (Val.isubst lv' (dsubst vs D)) :=
  xDed_subst_of_pub hD fun p hp => .fact (mem_xFacts_of_xRule hrc' (hrules p hp))

/-- **A constraint met by a rule of the frame**, which is the shape `Project` is guessed from: the
rule's recipe is the constraint's own recipe read through the assignment, and its value computes the
same thing. -/
theorem exists_xRule_of_mem_xFacts (hrc : RcOk rc Γ) {τ : S.Srt} {P : Term S α τ}
    {v : Val S α ι τ} (hmem : (⟨τ, P, v⟩ : XFact S α ι) ∈ xFacts rc lv Γ) :
    ∃ (M : Term S α τ) (t : Val S α ι τ), XRule Γ M t ∧ P = M.subst rc ∧ Val.isubst lv t = v := by
  rcases mem_xFacts_iff.mp hmem with ⟨y, u, rfl, rfl, hit⟩ | ⟨M, u, rfl, rfl, hit⟩
  · refine ⟨Term.var y, u, Or.inl ⟨y, rfl, hit⟩, ?_, rfl⟩
    rw [Term.subst_var, hrc ⟨τ, y⟩ (List.mem_map.mpr ⟨_, hit, rfl⟩)]
  · exact ⟨M, u, Or.inr hit, rfl, rfl⟩

end Facts

/-! ## What satisfaction gives of a constraint -/

section Constraints

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **Every constraint's condition, read in the whole system.** -/
theorem xDed_of_xSatBy {Γ : XSystem S α ι} (hsat : XSatBy E R false rc lv Γ) {τ : S.Srt} {x : α τ}
    {s : Val S α ι τ} (hit : XItem.ded x s ∈ Γ) :
    XDed (xFacts rc lv Γ) (rc τ x) (Val.isubst lv s) := by
  obtain ⟨Δ₁, Δ₂, hdec⟩ := List.append_of_mem hit
  exact (hsat.ok_of_eq hdec).2

end Constraints

/-! ## Reading a derivation under the assignment -/

section Inst

variable [Kinds S] [DecidableEq (Sigma α)] {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ : XSystem S α ι}

/-- **A derivation read on the system as written, under the assignment and over the rules alone**:
`▷_{Φ,𝒞}` becomes `▷_{Φλ}`, each use of a constraint replaced by that constraint's own derivation —
which is asked for only at the constraints the recipe names, so that a caller can supply them by an
induction of its own. -/
theorem XDed.inst_of_syn_of_cons {V : Set (Sigma α)} (hrc : RcOk rc Γ)
    (hc : ∀ (τ : S.Srt) (x : α τ) (s : Val S α ι τ), (⟨τ, x⟩ : Sigma α) ∈ V →
      XItem.ded x s ∈ Γ → XDed (xFacts rc lv Γ) (rc τ x) (Val.isubst lv s)) :
    ∀ {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}, XDed (xFactsSyn Γ) M t →
      ↑M.varFinset ⊆ V → XDed (xFacts rc lv Γ) (M.subst rc) (Val.isubst lv t) := by
  intro τ M t h
  induction h with
  | @fact τ' M' t' hmem =>
    intro hV
    rcases mem_xFactsSyn_iff.mp hmem with ⟨w, rfl, hit⟩ | hit | ⟨x, rfl, hit⟩
    · rw [Term.subst_var, hrc ⟨τ', w⟩ (List.mem_map.mpr ⟨_, hit, rfl⟩)]
      exact .fact (mem_xFacts_iff.mpr (Or.inl ⟨w, t', rfl, rfl, hit⟩))
    · exact .fact (mem_xFacts_iff.mpr (Or.inr ⟨M', t', rfl, rfl, hit⟩))
    · rw [Term.subst_var]
      exact hc τ' x t' (hV (by simp)) hit
  | @app τ' f hf hpub Ms ts _ ih =>
    intro hV
    rw [Term.subst_app]
    have hval : Val.isubst lv (fun j => Term.app f hf fun i => ts i j)
        = fun j => Term.app f hf fun i => Val.isubst lv (ts i) j := by
      funext j
      rw [Val.isubst, Term.subst_app]
      rfl
    rw [hval]
    refine .app hf hpub _ _ fun i => ih i fun q hq => hV ?_
    rw [Term.varFinset_app, Finset.coe_biUnion]
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hq⟩

end Inst

/-! ## A derivation read as written -/

section Syn

variable [Kinds S] {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
  {Γ : XSystem S α ι}

/-- **A derivation over the instantiated rules comes from one over the rules as written.** The
recipe and the value it relates are the instances of a syntactic recipe and a syntactic value, and
the derivation is the same tree — only its leaves are read differently. This is what the third
component of the measure needs of a derivation: its quadruples are syntactic. -/
theorem exists_syn_of_xDed (hrc : RcOk rc Γ) :
    ∀ {τ : S.Srt} {P : Term S α τ} {v : Val S α ι τ}, XDed (xFacts rc lv Γ) P v →
      ∃ (N : Term S α τ) (w : Val S α ι τ), N.subst rc = P ∧ Val.isubst lv w = v ∧
        XDed (xFacts Term.idSubst (dsubstVars S α ι) Γ) N w := by
  intro τ P v h
  induction h with
  | @fact τ' P' v' hmem =>
    rcases mem_xFacts_iff.mp hmem with ⟨w, t, rfl, rfl, hit⟩ | ⟨M, t, rfl, rfl, hit⟩
    · refine ⟨Term.var w, t, ?_, rfl, .fact ?_⟩
      · rw [Term.subst_var, hrc ⟨τ', w⟩ (List.mem_map.mpr ⟨_, hit, rfl⟩)]
      · exact List.mem_map.mpr ⟨_, hit, by simp [XItem.fact, Val.isubst_dsubstVars]⟩
    · exact ⟨M, t, rfl, rfl, .fact (List.mem_map.mpr ⟨_, hit,
        by simp [XItem.fact, Val.isubst_dsubstVars]⟩)⟩
  | @app τ' f hf hpub Ms ts _ ih =>
    choose Ns ws hNs hws hded using ih
    refine ⟨.app f hf Ns, fun j => Term.app f hf fun i => ws i j, ?_, ?_,
      .app hf hpub _ _ hded⟩
    · rw [Term.subst_app]
      exact congrArg _ (funext fun i => hNs i)
    · funext j
      rw [Val.isubst, Term.subst_app]
      exact congrArg _ (funext fun i => congrFun (hws i) j)

/-- **And back**: a derivation over the system *as written* instantiates to one over the system
under the assignment. This is `exists_syn_of_xDed`'s converse, and it is what the dispatch needs
once it reads the **restricted** derivation rather than computing the full one — `Imitate`'s
premises are stated at the instantiated frame (finding 77). A published parameter is its own
recipe either way, which is the one place `RcOk` is read. -/
theorem xDed_inst_of_syn (hrc : RcOk rc Γ) :
    ∀ {τ : S.Srt} {N : Term S α τ} {w : Val S α ι τ},
      XDed (xFacts Term.idSubst (dsubstVars S α ι) Γ) N w →
        XDed (xFacts rc lv Γ) (N.subst rc) (Val.isubst lv w) := by
  intro τ N w h
  induction h with
  | @fact τ' N₀ w₀ hmem =>
    rcases mem_xFacts_iff.mp hmem with ⟨y, u, rfl, rfl, hit⟩ | ⟨M, u, rfl, rfl, hit⟩
    · refine .fact (mem_xFacts_iff.mpr (Or.inl ⟨y, u, ?_, ?_, hit⟩))
      · rw [Term.subst_var, hrc ⟨τ', y⟩ (List.mem_map.mpr ⟨_, hit, rfl⟩)]
      · rw [Val.isubst_dsubstVars]
    · refine .fact (mem_xFacts_iff.mpr (Or.inr ⟨M, u, ?_, ?_, hit⟩))
      · rw [Term.subst_id]
      · rw [Val.isubst_dsubstVars]
  | @app τ' f hf hpub Ns ts hall ih =>
    have hval : Val.isubst lv (fun j => Term.app f hf fun i => ts i j)
        = fun j => Term.app f hf fun i => Val.isubst lv (ts i) j := by
      funext j
      rw [Val.isubst, Term.subst_app]
      rfl
    rw [Term.subst_app, hval]
    exact .app hf hpub _ _ ih

/-- **The same case analysis read over a *restricted* frame, at a derivation the recipe need not
be.** This is what the dispatch has to take as its input once a rule is excused (findings 66
and 77): in the middle of a `Context-1` phase the derivation `lem:ordering` leaves is over the
frame with the published recipe kept out, and it is written in a recipe `N` that merely
*instantiates* to `σ(X)` rather than being it. The root then either reads a rule **of that frame**
— and the step is `Project`, at that rule rather than at whatever `σ(X)` happens to name — or
applies a public symbol to recipes derived over it, and the step is `Imitate`. The arguments the
sub-derivations compute need only agree with the constraint's *under the assignment*, which is all
`Imitate`'s premises read of them. -/
theorem xDed_away_cases [Nonempty ι] {F : Set (XFact S α ι)} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    {N : Term S α τ} {w : Val S α ι τ} (hN : N.subst rc = rc τ X)
    (hw : Val.isubst lv w = Val.isubst lv (fun j => Term.app f hf fun i => ts i j))
    (hded : XDed F N w) :
    (∃ (M : Term S α τ) (t : Val S α ι τ), (⟨τ, M, t⟩ : XFact S α ι) ∈ F ∧
        rc τ X = M.subst rc ∧
        Val.isubst lv t = Val.isubst lv (fun j => Term.app f hf fun i => ts i j)) ∨
      Kinds.Pub f ∧ ∃ Ns : (i : Fin (S.arity f)) → Term S α (S.argSort f i),
        rc τ X = Term.app f hf (fun i => (Ns i).subst rc) ∧
          ∃ ss : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i),
            (∀ i, Val.isubst lv (ss i) = Val.isubst lv (ts i)) ∧ ∀ i, XDed F (Ns i) (ss i) := by
  rcases hded.cases_app with hmem | ⟨g, hg, Ns, ss, hpub, hNs, hss, hall⟩
  · exact Or.inl ⟨N, w, hmem, hN.symm, hw⟩
  subst hss
  -- the value determines the symbol
  have hfg : f = g := by
    have hj := congrFun hw (Classical.arbitrary ι)
    rw [Val.isubst, Val.isubst, Term.subst_app, Term.subst_app, Term.app.injEq] at hj
    exact hj.1.symm
  subst hfg
  refine Or.inr ⟨hpub, Ns, ?_, ss, fun i => ?_, hall⟩
  · rw [← hN, hNs, Term.subst_app]
  · funext j
    have hj := congrFun hw j
    rw [Val.isubst, Val.isubst, Term.subst_app, Term.subst_app, Term.app.injEq] at hj
    exact congrFun (eq_of_heq hj.2) i

end Syn

/-! ## What a derivation uses -/

section Uses

variable [Kinds S] [DecidableEq (Sigma α)] {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ : XSystem S α ι}

/-- **The recipe of a derivation over the rules as written is a recipe of the system**: public, and
over the parameters and the variables the constraints introduce. The leaves are the frame's
parameters and the derived rules' recipes, which well-formedness makes legal at their own position;
the nodes are public symbols. -/
theorem xRecipeOpen_of_xDed (hwf : XSysWF Γ) :
    ∀ {τ : S.Srt} {N : Term S α τ} {w : Val S α ι τ},
      XDed (xFacts Term.idSubst (dsubstVars S α ι) Γ) N w → XRecipeOpen Γ N := by
  intro τ N w h
  induction h with
  | @fact τ' N' w' hmem =>
    rcases mem_xFacts_iff.mp hmem with ⟨y, u, rfl, -, hit⟩ | ⟨M, u, rfl, -, hit⟩
    · refine ⟨pubTerm_var _, fun q hq => ?_⟩
      obtain rfl : q = ⟨τ', y⟩ := by simpa using hq
      exact Or.inl (List.mem_map.mpr ⟨_, hit, rfl⟩)
    · obtain ⟨Δ₁, Δ₂, hdec⟩ := List.append_of_mem hit
      obtain ⟨-, -, hrec⟩ := hwf.at_pos hdec
      rw [Term.subst_id]
      refine RecipeIn.mono (fun q hq => ?_) hrec
      rcases hq with hq | hq
      · rw [hdec, xPars_append]
        exact Or.inl (Or.inl hq)
      · rw [hdec, xDed_append]
        exact Or.inr (Or.inl hq)
  | @app τ' f hf hpub Ns ts _ ih =>
    refine ⟨fun g hg => ?_, fun q hq => ?_⟩
    · rcases hg.app_inv with rfl | ⟨i, hi⟩
      · exact hpub
      · exact (ih i).1 g hi
    · rw [Finset.mem_coe, Term.varFinset_app, Finset.mem_biUnion] at hq
      obtain ⟨i, -, hq⟩ := hq
      exact (ih i).2 (Finset.mem_coe.mpr hq)

/-- **The value a derivation computes is a public context over the values of the rules it uses**,
and each of those rules' recipes sits inside the recipe it builds. This is the value side of
`exists_ctx_of_xDed`, and it is what Lemma 4.20 reads the dependency between the constraints off:
the dependency is on the values, the comparison it concludes on the recipes. -/
theorem exists_symb_of_xDed (hrc : RcOk rc Γ) :
    ∀ {τ : S.Srt} {P : Term S α τ} {v : Val S α ι τ}, XDed (xFacts rc lv Γ) P v →
      ∃ w : Val S α ι τ, Val.isubst lv w = v ∧
        ∀ x ∈ Val.vars w, ∃ q : XFact S α ι,
          q ∈ xFacts Term.idSubst (dsubstVars S α ι) Γ ∧ x ∈ Val.vars q.2.2 ∧
            (⟨q.1, (q.2.1).subst rc⟩ : (υ : S.Srt) × Term S α υ) ∈ P.subterms := by
  intro τ P v h
  induction h with
  | @fact τ' P' v' hmem =>
    rcases mem_xFacts_iff.mp hmem with ⟨w, t, rfl, rfl, hit⟩ | ⟨M, t, rfl, rfl, hit⟩
    · refine ⟨t, rfl, fun x hx => ⟨⟨τ', Term.var w, t⟩, ?_, hx, ?_⟩⟩
      · exact List.mem_map.mpr ⟨_, hit, by simp [XItem.fact, Val.isubst_dsubstVars]⟩
      · rw [Term.subst_var, hrc ⟨τ', w⟩ (List.mem_map.mpr ⟨_, hit, rfl⟩)]
        exact Term.self_mem_subterms _
    · refine ⟨t, rfl, fun x hx => ⟨⟨τ', M, t⟩, ?_, hx, ?_⟩⟩
      · exact List.mem_map.mpr ⟨_, hit, by simp [XItem.fact, Val.isubst_dsubstVars]⟩
      · exact Term.self_mem_subterms _
  | @app τ' f hf hpub Ms ts _ ih =>
    choose ws hws hused using ih
    refine ⟨fun j => Term.app f hf fun i => ws i j, ?_, fun x hx => ?_⟩
    · funext j
      rw [Val.isubst, Term.subst_app]
      refine congrArg _ (funext fun i => ?_)
      have h1 : Val.isubst lv (ws i) j = ts i j := by rw [hws i]
      exact h1
    · obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
      rw [Finset.mem_coe, Term.varFinset_app, Finset.mem_biUnion] at hxj
      obtain ⟨i, -, hxj⟩ := hxj
      obtain ⟨q, hq, hxq, hsub⟩ := hused i x (Set.mem_iUnion.mpr ⟨j, Finset.mem_coe.mpr hxj⟩)
      have hmem : (⟨S.argSort f i, Ms i⟩ : (υ : S.Srt) × Term S α υ)
          ∈ (Term.app f hf Ms).subterms := by
        rw [Term.subterms_app]
        exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, Term.self_mem_subterms _⟩)
      exact ⟨q, hq, hxq, Term.subterms_subset hmem hsub⟩

/-- **A derivation, read as a public context over the rules it uses, in both readings at once.**
The recipe it builds is that context over the rules' recipes, and the value it computes is the same
context over their values; the context is legal in the system and, if it is a variable at all, a
parameter; and, the rules being the system's own, it derives again under any well-formed assignment
of recipes and any assignment of values. The last clause is the congruence the first-order problem's
solver asks for: the value reduces as soon as the values it is built from do.

This is `exists_ctx_of_xDed'` and `exists_symb_of_xDed` in one induction, which is what the two
`Context` rules need of every constraint: the recipe side feeds the system of second-order equations
Lemma 4.18 moves, the value side feeds the first-order problem `exists_lv_of_symb` solves, and the
derivation clause is what ties the two together. At the constraints the step does not touch the
replacement is the identity.

What it asks of the system is only `XRulesLegal` — each rule's recipe legal where it stands, and not
a second-order variable unless a parameter — and not its well-formedness, because the system a
`Context` step builds is read here before the unifier has closed it and is not yet well formed
(finding 60). -/
theorem exists_symb_ctx_of_xDed {R : Rules S α} (hleg : XRulesLegal Γ) (hrc : RcOk rc Γ) :
    ∀ {τ : S.Srt} {P : Term S α τ} {v : Val S α ι τ}, XDed (xFacts rc lv Γ) P v →
      ∃ (C : Term S α τ) (w : Val S α ι τ), C.subst rc = P ∧ Val.isubst lv w = v ∧
        (∀ y : α τ, C = Term.var y → (⟨τ, y⟩ : Sigma α) ∈ xPars Γ) ∧
        RecipeIn (xPars Γ ∪ xDed Γ) C ∧
        (∀ x ∈ Val.vars w, ∃ q : XFact S α ι,
          q ∈ xFacts Term.idSubst (dsubstVars S α ι) Γ ∧ x ∈ Val.vars q.2.2 ∧
            (⟨q.1, (q.2.1).subst rc⟩ : (υ : S.Srt) × Term S α υ) ∈ P.subterms) ∧
        (∀ (rc'' : Subst S α α) (lv'' : ∀ τ : S.Srt, α τ → Val S α ι τ), RcOk rc'' Γ →
          XDed (xFacts rc'' lv'' Γ) (C.subst rc'') (Val.isubst lv'' w)) ∧
        ∀ lv'' : ∀ τ : S.Srt, α τ → Val S α ι τ,
          (∀ q ∈ Val.vars w, ∀ i : ι,
            Relation.ReflTransGen (Step R) (lv q.1 q.2 i) (lv'' q.1 q.2 i)) →
          ∀ i : ι, Relation.ReflTransGen (Step R) (Val.isubst lv w i) (Val.isubst lv'' w i) := by
  intro τ P v h
  induction h with
  | @fact τ' P' v' hmem =>
    rcases mem_xFacts_iff.mp hmem with ⟨y, t, rfl, rfl, hit⟩ | ⟨M, t, rfl, rfl, hit⟩
    · -- a parameter: the context is the parameter itself, which every well-formed assignment fixes
      have hy : (⟨τ', y⟩ : Sigma α) ∈ xPars Γ := List.mem_map.mpr ⟨_, hit, rfl⟩
      refine ⟨Term.var y, t, ?_, rfl, fun y' hy' => ?_, ⟨pubTerm_var y, fun q hq => ?_⟩,
        fun x hx => ⟨⟨τ', Term.var y, t⟩, ?_, hx, ?_⟩,
        fun rc'' lv'' hrc'' => ?_, fun lv'' hredlv i => ?_⟩
      · rw [Term.subst_var, hrc _ hy]
      · obtain rfl : y = y' := by simpa using hy'
        exact hy
      · obtain rfl : q = (⟨τ', y⟩ : Sigma α) := by simpa using hq
        exact Or.inl hy
      · exact List.mem_map.mpr ⟨_, hit, by simp [XItem.fact, Val.isubst_dsubstVars]⟩
      · rw [Term.subst_var, hrc _ hy]
        exact Term.self_mem_subterms _
      · rw [Term.subst_var, hrc'' _ hy]
        exact .fact (mem_xFacts_iff.mpr (Or.inl ⟨y, t, rfl, rfl, hit⟩))
      · exact Step.reflTransGen_subst_of_varFinset (t i) fun p hp =>
          hredlv p (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hp⟩) i
    · -- an environment rule: the context is its recipe, legal where the rule stands
      obtain ⟨hshape, hrecipe⟩ := hleg _ M t (Or.inr hit)
      refine ⟨M, t, rfl, rfl, hshape, hrecipe,
        fun x hx => ⟨⟨τ', M, t⟩, ?_, hx, Term.self_mem_subterms _⟩,
        fun rc'' lv'' hrc'' => ?_, fun lv'' hredlv i => ?_⟩
      · exact List.mem_map.mpr ⟨_, hit, by simp [XItem.fact, Val.isubst_dsubstVars]⟩
      · exact .fact (mem_xFacts_iff.mpr (Or.inr ⟨M, t, rfl, rfl, hit⟩))
      · exact Step.reflTransGen_subst_of_varFinset (t i) fun p hp =>
          hredlv p (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hp⟩) i
  | @app τ' f hf hpub Ms ts hall ih =>
    choose Cs ws hCs hws hCshape hCleg hused hder hredw using ih
    have hv : ∀ (lvx : ∀ τ : S.Srt, α τ → Val S α ι τ) (j : ι),
        Val.isubst lvx (fun j' => Term.app f hf fun i => ws i j') j
          = Term.app f hf fun i => Val.isubst lvx (ws i) j := by
      intro lvx j
      rw [Val.isubst, Term.subst_app]
      rfl
    have hvars : ∀ (i' : Fin (S.arity f)) (q : Sigma α), q ∈ Val.vars (ws i') →
        q ∈ Val.vars (fun j => Term.app f hf fun i => ws i j : Val S α ι τ') := by
      intro i' q hq
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hq
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      rw [Finset.mem_coe, Term.varFinset_app, Finset.mem_biUnion]
      exact ⟨i', Finset.mem_univ i', Finset.mem_coe.mp hj⟩
    refine ⟨Term.app f hf Cs, fun j => Term.app f hf fun i => ws i j, ?_, ?_,
      fun y hy => absurd hy (by simp), ⟨?_, fun q hq => ?_⟩, ?_,
      fun rc'' lv'' hrc'' => ?_, fun lv'' hredlv i => ?_⟩
    · rw [Term.subst_app]
      exact congrArg _ (funext fun i => hCs i)
    · funext j
      rw [hv lv j]
      exact congrArg _ (funext fun i => by rw [hws i])
    · -- the context is public, the symbol being public and its arguments' contexts so
      intro g hg
      rcases hg.app_inv with rfl | ⟨i, hi⟩
      · exact hpub
      · exact (hCleg i).1 g hi
    · rw [Term.varFinset_app, Finset.coe_biUnion] at hq
      obtain ⟨i, -, hq⟩ := Set.mem_iUnion₂.mp hq
      exact (hCleg i).2 hq
    · -- the facts the arguments use are the ones the whole derivation uses
      intro x hx
      obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
      rw [Finset.mem_coe, Term.varFinset_app, Finset.mem_biUnion] at hxj
      obtain ⟨i, -, hxj⟩ := hxj
      obtain ⟨q, hq, hxq, hsub⟩ := hused i x (Set.mem_iUnion.mpr ⟨j, Finset.mem_coe.mpr hxj⟩)
      refine ⟨q, hq, hxq, ?_⟩
      have hmem : (⟨S.argSort f i, Ms i⟩ : (υ : S.Srt) × Term S α υ)
          ∈ (Term.app f hf Ms).subterms := by
        rw [Term.subterms_app]
        exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, Term.self_mem_subterms _⟩)
      exact Term.subterms_subset hmem hsub
    · -- the derivation applies the same public symbol
      have hval : Val.isubst lv'' (fun j => Term.app f hf fun i => ws i j : Val S α ι τ')
          = fun j => Term.app f hf fun i => Val.isubst lv'' (ws i) j := funext (hv lv'')
      rw [Term.subst_app, hval]
      exact XDed.app hf hpub _ _ fun i => hder i rc'' lv'' hrc''
    · -- and the value reduces argument by argument
      rw [hv lv i, hv lv'' i]
      exact Step.reflTransGen_congr_all fun i' =>
        hredw i' lv'' (fun q hq => hredlv q (hvars i' q hq)) i

end Uses

/-! ## A derivation read as the thesis' public context over the rules

`lem:comp_prio`'s third case names "un contexte public `C₀`, des règles `M₁ ▷ t₁`, …, `Mₘ ▷ tₘ`"
with `X₀λ = C₀[M₁,…,Mₘ]λ` and `x₀λ = C₀[t₁,…,tₘ]λ`. That is this reading: the context is a public
term whose *variables* stand for the rules — one fresh variable per use — with `rcp` giving each
one's recipe and `vv` its value, which is the form `Procedure/Decomp.lean`'s
`exists_decomp_of_rules_redex` takes. It differs from `exists_symb_ctx_of_xDed` exactly there: that
one substitutes the rules into the context, this one keeps them at its leaves, which is what lets
Lemma 4.6 cut a rewrite rule along the context.

The variables are chosen fresh for whatever finite set the caller names — the avoid-set is
quantified *inside* the statement, so that the arguments of an application can be given pairwise
distinct variables, each fresh for what the others chose. -/

section PubCtx

variable [Kinds S] [DecidableEq (Sigma α)] [∀ τ : S.Srt, Infinite (α τ)] {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ : XSystem S α ι}

/-- **A derivation, read as a public context over fresh variables standing for the rules it
uses.** The recipe side is the context filled with the rules' recipes *as written* and then read
under `rc`, which is the form the `Context` rules' own recipes take. -/
theorem exists_pub_ctx_of_xDed (hrc : RcOk rc Γ) :
    ∀ {τ : S.Srt} {P : Term S α τ} {v : Val S α ι τ}, XDed (xFacts rc lv Γ) P v →
      ∀ V : Set (Sigma α), V.Finite →
        ∃ (C : Term S α τ) (rcp : Subst S α α) (vv : ∀ υ : S.Srt, α υ → Val S α ι υ),
          PubTerm C ∧ (∀ p ∈ C.varFinset, p ∉ V) ∧ (C.subst rcp).subst rc = P ∧
            Val.isubst lv (dsubst vv C) = v ∧
            ∀ p ∈ C.varFinset, XRule Γ (rcp p.1 p.2) (vv p.1 p.2) := by
  intro τ P v h
  induction h with
  | @fact τ' M t hmem =>
    -- a fact: one fresh variable, carrying the rule it is
    intro V hV
    classical
    obtain ⟨y, hy⟩ := exists_fresh_sigma hV τ'
    obtain ⟨w, t', rfl, rfl, hit⟩ | ⟨M', t', rfl, rfl, hit⟩ := mem_xFacts_iff.mp hmem
    · refine ⟨Term.var y, updT Term.idSubst y (Term.var w), updSubst lv y t',
        pubTerm_var y, ?_, by simp [hrc ⟨τ', w⟩ (List.mem_map.mpr ⟨_, hit, rfl⟩)], by simp, ?_⟩
      · intro p hp
        rw [Term.varFinset_var, Finset.mem_singleton] at hp
        exact hp ▸ hy
      · intro p hp
        rw [Term.varFinset_var, Finset.mem_singleton] at hp
        subst hp
        rw [updT_self, updSubst_self]
        exact Or.inl ⟨w, rfl, hit⟩
    · refine ⟨Term.var y, updT Term.idSubst y M', updSubst lv y t',
        pubTerm_var y, ?_, by simp, by simp, ?_⟩
      · intro p hp
        rw [Term.varFinset_var, Finset.mem_singleton] at hp
        exact hp ▸ hy
      · intro p hp
        rw [Term.varFinset_var, Finset.mem_singleton] at hp
        subst hp
        rw [updT_self, updSubst_self]
        exact Or.inr hit
  | @app τ' f hf hpub Ms ts hall ih =>
    intro V hV
    classical
    -- the arguments' contexts, each fresh for the ones already chosen
    have key : ∀ js : List (Fin (S.arity f)),
        ∃ (Cs : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) (rcp : Subst S α α)
          (vv : ∀ υ : S.Srt, α υ → Val S α ι υ),
          ∀ i ∈ js, PubTerm (Cs i) ∧ (∀ p ∈ (Cs i).varFinset, p ∉ V) ∧
            ((Cs i).subst rcp).subst rc = Ms i ∧ Val.isubst lv (dsubst vv (Cs i)) = ts i ∧
            ∀ p ∈ (Cs i).varFinset, XRule Γ (rcp p.1 p.2) (vv p.1 p.2) := by
      intro js
      induction js with
      | nil => exact ⟨fun i => Term.var (Classical.arbitrary _), Term.idSubst, lv, by simp⟩
      | cons j rest ihrest =>
        obtain ⟨Cs, rcp, vv, hCs⟩ := ihrest
        have hfin : (V ∪ ⋃ i ∈ rest, (↑(Cs i).varFinset : Set (Sigma α))).Finite :=
          hV.union (Set.Finite.biUnion rest.finite_toSet fun i _ => (Cs i).varFinset.finite_toSet)
        obtain ⟨Cj, rcpj, vvj, hpubj, hfreshj, hrcpj, hvvj, hrulej⟩ := ih j _ hfin
        refine ⟨Function.update Cs j Cj,
          fun υ y => if (⟨υ, y⟩ : Sigma α) ∈ Cj.varFinset then rcpj υ y else rcp υ y,
          fun υ y => if (⟨υ, y⟩ : Sigma α) ∈ Cj.varFinset then vvj υ y else vv υ y, ?_⟩
        -- the merged assignments are the head's on its variables and the tail's off them
        have hinR : ∀ p : Sigma α, p ∈ Cj.varFinset →
            (if (⟨p.1, p.2⟩ : Sigma α) ∈ Cj.varFinset then rcpj p.1 p.2 else rcp p.1 p.2)
              = rcpj p.1 p.2 := fun p hp => by simp [hp]
        have hinV : ∀ p : Sigma α, p ∈ Cj.varFinset →
            (if (⟨p.1, p.2⟩ : Sigma α) ∈ Cj.varFinset then vvj p.1 p.2 else vv p.1 p.2)
              = vvj p.1 p.2 := fun p hp => by simp [hp]
        have houtR : ∀ p : Sigma α, p ∉ Cj.varFinset →
            (if (⟨p.1, p.2⟩ : Sigma α) ∈ Cj.varFinset then rcpj p.1 p.2 else rcp p.1 p.2)
              = rcp p.1 p.2 := fun p hp => by simp [hp]
        have houtV : ∀ p : Sigma α, p ∉ Cj.varFinset →
            (if (⟨p.1, p.2⟩ : Sigma α) ∈ Cj.varFinset then vvj p.1 p.2 else vv p.1 p.2)
              = vv p.1 p.2 := fun p hp => by simp [hp]
        -- the head's clauses, at its own variables
        have hhead : PubTerm Cj ∧ (∀ p ∈ Cj.varFinset, p ∉ V) ∧
            ((Cj.subst fun υ y =>
              if (⟨υ, y⟩ : Sigma α) ∈ Cj.varFinset then rcpj υ y else rcp υ y).subst rc) = Ms j ∧
            Val.isubst lv (dsubst (fun υ y =>
              if (⟨υ, y⟩ : Sigma α) ∈ Cj.varFinset then vvj υ y else vv υ y) Cj) = ts j ∧
            ∀ p ∈ Cj.varFinset,
              XRule Γ (if (⟨p.1, p.2⟩ : Sigma α) ∈ Cj.varFinset then rcpj p.1 p.2 else rcp p.1 p.2)
                (if (⟨p.1, p.2⟩ : Sigma α) ∈ Cj.varFinset then vvj p.1 p.2 else vv p.1 p.2) := by
          refine ⟨hpubj, fun p hp hc => hfreshj p hp (Set.mem_union_left _ hc), ?_, ?_, ?_⟩
          · rw [← hrcpj]
            exact congrArg _ (Term.subst_congr fun p hp => hinR p (Finset.mem_coe.mp hp))
          · rw [← hvvj]
            exact congrArg _ (funext fun i' =>
              Term.subst_congr fun p hp => congrFun (hinV p (Finset.mem_coe.mp hp)) i')
          · intro p hp
            rw [hinR p hp, hinV p hp]
            exact hrulej p hp
        intro i hi
        by_cases hij : i = j
        · subst hij
          rw [Function.update_self]
          exact hhead
        -- the tail: its variables miss the head's, so the merge leaves them alone
        have hoff : ∀ p ∈ (Cs i).varFinset, p ∉ Cj.varFinset := by
          intro p hp hc
          exact hfreshj p hc (Set.mem_union_right _
            (Set.mem_biUnion ((List.mem_cons.mp hi).resolve_left hij) (Finset.mem_coe.mpr hp)))
        obtain ⟨hpubi, hfreshi, hrcpi, hvvi, hrulei⟩ :=
          hCs i ((List.mem_cons.mp hi).resolve_left hij)
        rw [Function.update_of_ne hij]
        refine ⟨hpubi, hfreshi, ?_, ?_, ?_⟩
        · rw [← hrcpi]
          exact congrArg _ (Term.subst_congr fun p hp =>
            houtR p (hoff p (Finset.mem_coe.mp hp)))
        · rw [← hvvi]
          exact congrArg _ (funext fun i' => Term.subst_congr fun p hp =>
            congrFun (houtV p (hoff p (Finset.mem_coe.mp hp))) i')
        · intro p hp
          simp only [houtR p (hoff p hp), houtV p (hoff p hp)]
          exact hrulei p hp
    obtain ⟨Cs, rcp, vv, hCs⟩ := key (List.finRange (S.arity f))
    have hall' : ∀ i, PubTerm (Cs i) ∧ (∀ p ∈ (Cs i).varFinset, p ∉ V) ∧
        ((Cs i).subst rcp).subst rc = Ms i ∧ Val.isubst lv (dsubst vv (Cs i)) = ts i ∧
        ∀ p ∈ (Cs i).varFinset, XRule Γ (rcp p.1 p.2) (vv p.1 p.2) :=
      fun i => hCs i (List.mem_finRange i)
    refine ⟨Term.app f hf Cs, rcp, vv, ?_, ?_, ?_, ?_, ?_⟩
    · intro g hg
      cases hg with
      | head _ => exact hpub
      | arg _ i hi => exact (hall' i).1 g hi
    · intro p hp
      rw [Term.varFinset_app] at hp
      obtain ⟨i, -, hpi⟩ := Finset.mem_biUnion.mp hp
      exact (hall' i).2.1 p hpi
    · rw [Term.subst_app, Term.subst_app]
      exact congrArg _ (funext fun i => (hall' i).2.2.1)
    · funext j
      rw [Val.isubst, dsubst_app, Term.subst_app]
      exact congrArg _ (funext fun i => congrFun (hall' i).2.2.2.1 j)
    · intro p hp
      rw [Term.varFinset_app] at hp
      obtain ⟨i, -, hpi⟩ := Finset.mem_biUnion.mp hp
      exact (hall' i).2.2.2.2 p hpi

end PubCtx

/-! ## A derivation carried along the replacement -/

section Narrows

variable [Kinds S] [DecidableEq (Sigma α)] {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ Γ' : XSystem S α ι} {ρ : ElemRepl S α}

/-- **A derivation carries to the system a `Narrowing` step produces**: the recipe is unchanged, and
what it derives there is the value the derivation's own context computes from the *replaced*
rules — which is what the first-order problem `Narrowing` solves takes as its right-hand sides.
Note that this is not the replacement of the value the derivation computed: the context may
build an occurrence of the redex that the rules did not carry, which is why the thesis relates
the two by a *reduction* and not by the replacement. The conclusion holds for every assignment,
the context's leaves being rules of the new system. -/
theorem exists_symb_of_narrows (hnar : List.Forall₂ (XItem.Narrows ρ) Γ Γ') (hrc : RcOk rc Γ) :
    ∀ {τ : S.Srt} {P : Term S α τ} {v : Val S α ι τ}, XDed (xFacts rc lv Γ) P v →
      ∃ (C : Term S α τ) (w w' : Val S α ι τ), C.subst rc = P ∧ Val.isubst lv w = v ∧
        Val.vars w' ⊆ Val.vars w ∪ ↑ρ.target.varFinset ∧
        (∀ x ∈ Val.vars w, ∃ q : XFact S α ι,
          q ∈ xFacts Term.idSubst (dsubstVars S α ι) Γ ∧ x ∈ Val.vars q.2.2 ∧
            (⟨q.1, (q.2.1).subst rc⟩ : (υ : S.Srt) × Term S α υ) ∈ P.subterms) ∧
        (∀ (rc'' : Subst S α α) (lv'' : ∀ τ : S.Srt, α τ → Val S α ι τ), RcOk rc'' Γ' →
          XDed (xFacts rc'' lv'' Γ') (C.subst rc'') (Val.isubst lv'' w')) ∧
        (∀ lv'' : ∀ τ : S.Srt, α τ → Val S α ι τ,
          ((∀ p ∈ (Term.app ρ.head rfl ρ.args).varFinset, p ∈ Val.vars w) →
            ∀ i : ι, Relation.ReflTransGen (Step R)
              ((Term.app ρ.head rfl ρ.args).subst fun υ z => lv'' υ z i)
              (ρ.target.subst fun υ z => lv'' υ z i)) →
          (∀ q ∈ Val.vars w, ∀ i : ι,
            Relation.ReflTransGen (Step R) (lv q.1 q.2 i) (lv'' q.1 q.2 i)) →
          ∀ i : ι, Relation.ReflTransGen (Step R) (Val.isubst lv w i) (Val.isubst lv'' w' i)) ∧
        ((∀ (υ : S.Srt) (M : Term S α υ) (u : Val S α ι υ), XRule Γ M u →
          (⟨υ, M.subst rc⟩ : (ν : S.Srt) × Term S α ν) ∈ P.subterms →
          ∀ i : ι, (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ :
            (ν : S.Srt) × Term S α ν) ∉ (u i).subterms) → w' = w) := by
  intro τ P v h
  induction h with
  | @fact τ' P' v' hmem =>
    rcases mem_xFacts_iff.mp hmem with ⟨w, t, rfl, rfl, hit⟩ | ⟨M, t, rfl, rfl, hit⟩
    · obtain ⟨jt, hjt, hnarr⟩ := exists_mem_of_forall₂_left hnar hit
      obtain ⟨t', rfl, hrep⟩ := hnarr.pub_fwd
      have hwp : (⟨τ', w⟩ : Sigma α) ∈ xPars Γ' := List.mem_map.mpr ⟨_, hjt, rfl⟩
      refine ⟨Term.var w, t, t', ?_, rfl, ?_,
        fun x hx => ⟨⟨τ', Term.var w, t⟩, ?_, hx, ?_⟩, fun rc'' lv'' hrc'' => ?_,
        fun lv'' hkey hlv i => ?_, fun hno => ?_⟩
      · rw [Term.subst_var, hrc _ (List.mem_map.mpr ⟨_, hit, rfl⟩)]
      · intro x hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        rcases varFinset_synReplaces (hrep i) (Finset.mem_coe.mp hi) with h | ⟨h, -⟩
        · exact Or.inl (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr h⟩)
        · exact Or.inr (Finset.mem_coe.mpr h)
      · exact List.mem_map.mpr ⟨_, hit, by simp [XItem.fact, Val.isubst_dsubstVars]⟩
      · rw [Term.subst_var, hrc _ (List.mem_map.mpr ⟨_, hit, rfl⟩)]
        exact Term.self_mem_subterms _
      · rw [Term.subst_var, hrc'' _ hwp]
        exact .fact (mem_xFacts_iff.mpr (Or.inl ⟨w, t', rfl, rfl, hjt⟩))
      · exact (Step.reflTransGen_subst_of_varFinset (t i) fun q hq =>
          hlv q (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hq⟩) i).trans
          (reflTransGen_synReplaces' (hrep i) fun hsub =>
            hkey (fun p hp => Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr (hsub hp)⟩) i)
      · -- the published value has no redex in it, so the replacement left it alone
        refine funext fun i => eq_of_synReplaces (hrep i) (hno τ' (Term.var w) t
          (Or.inl ⟨w, rfl, hit⟩) ?_ i)
        rw [Term.subst_var, hrc _ (List.mem_map.mpr ⟨_, hit, rfl⟩)]
        exact Term.self_mem_subterms _
    · obtain ⟨jt, hjt, hnarr⟩ := exists_mem_of_forall₂_left hnar hit
      obtain ⟨t', rfl, hrep⟩ := hnarr.know_fwd
      refine ⟨M, t, t', rfl, rfl, ?_,
        fun x hx => ⟨⟨τ', M, t⟩, ?_, hx, Term.self_mem_subterms _⟩,
        fun rc'' lv'' _ => .fact (mem_xFacts_iff.mpr (Or.inr ⟨M, t', rfl, rfl, hjt⟩)),
        fun lv'' hkey hlv i => ?_, fun hno => funext fun i =>
          eq_of_synReplaces (hrep i) (hno τ' M t (Or.inr hit) (Term.self_mem_subterms _) i)⟩
      · intro x hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        rcases varFinset_synReplaces (hrep i) (Finset.mem_coe.mp hi) with h | ⟨h, -⟩
        · exact Or.inl (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr h⟩)
        · exact Or.inr (Finset.mem_coe.mpr h)
      · exact List.mem_map.mpr ⟨_, hit, by simp [XItem.fact, Val.isubst_dsubstVars]⟩
      · exact (Step.reflTransGen_subst_of_varFinset (t i) fun q hq =>
          hlv q (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hq⟩) i).trans
          (reflTransGen_synReplaces' (hrep i) fun hsub =>
            hkey (fun p hp => Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr (hsub hp)⟩) i)
  | @app τ' f hf hpub Ms ts _ ih =>
    choose Cs ws ws' hCs hws hwsub hused hCs' hred hfix using ih
    have hmemM : ∀ i, (⟨S.argSort f i, Ms i⟩ : (υ : S.Srt) × Term S α υ)
        ∈ (Term.app f hf Ms).subterms := by
      intro i
      rw [Term.subterms_app]
      exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, Term.self_mem_subterms _⟩)
    have hvalgen : ∀ (lv'' : ∀ τ : S.Srt, α τ → Val S α ι τ)
        (us : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)),
        Val.isubst lv'' (fun j => Term.app f hf fun i => us i j)
          = fun j => Term.app f hf fun i => Val.isubst lv'' (us i) j := by
      intro lv'' us
      funext j
      rw [Val.isubst, Term.subst_app]
      rfl
    have hvarsub : ∀ (i : Fin (S.arity f)) (q : Sigma α), q ∈ Val.vars (ws i) →
        q ∈ Val.vars (fun j => Term.app f hf fun i => ws i j : Val S α ι τ') := by
      intro i q hq
      obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp hq
      refine Set.mem_iUnion.mpr ⟨j₀, ?_⟩
      rw [Finset.mem_coe, Term.varFinset_app, Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ i, Finset.mem_coe.mp hj₀⟩
    refine ⟨.app f hf Cs, fun j => Term.app f hf fun i => ws i j,
      fun j => Term.app f hf fun i => ws' i j, ?_, ?_, ?_, fun x hx => ?_,
      fun rc'' lv'' hrc'' => ?_, fun lv'' hkey hlv j => ?_, fun hno => ?_⟩
    · rw [Term.subst_app]
      exact congrArg _ (funext fun i => hCs i)
    · rw [hvalgen lv ws]
      exact funext fun j => congrArg _ (funext fun i => congrFun (hws i) j)
    · intro x hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
      rw [Finset.mem_coe, Term.varFinset_app, Finset.mem_biUnion] at hj
      obtain ⟨i, -, hj⟩ := hj
      rcases hwsub i (Set.mem_iUnion.mpr ⟨j, Finset.mem_coe.mpr hj⟩) with h | h
      · obtain ⟨j', hj'⟩ := Set.mem_iUnion.mp h
        refine Or.inl (Set.mem_iUnion.mpr ⟨j', ?_⟩)
        rw [Finset.mem_coe, Term.varFinset_app, Finset.mem_biUnion]
        exact ⟨i, Finset.mem_univ i, Finset.mem_coe.mp hj'⟩
      · exact Or.inr h
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
      rw [Finset.mem_coe, Term.varFinset_app, Finset.mem_biUnion] at hj
      obtain ⟨i, -, hj⟩ := hj
      obtain ⟨q, hq, hxq, hsub⟩ := hused i x (Set.mem_iUnion.mpr ⟨j, Finset.mem_coe.mpr hj⟩)
      exact ⟨q, hq, hxq, Term.subterms_subset (hmemM i) hsub⟩
    · rw [Term.subst_app, hvalgen lv'' ws']
      exact .app hf hpub _ _ fun i => hCs' i rc'' lv'' hrc''
    · rw [hvalgen lv ws, hvalgen lv'' ws']
      exact Step.reflTransGen_congr_all fun i => hred i lv''
        (fun hsub => hkey fun p hp => hvarsub i p (hsub p hp))
        (fun q hq => hlv q (hvarsub i q hq)) j
    · -- no rule the derivation reads has a redex in its value, so neither has any argument's
      have h : ∀ i, ws' i = ws i := fun i => hfix i fun υ M u hrule hsub =>
        hno υ M u hrule (Term.subterms_subset (hmemM i) hsub)
      exact funext fun j => congrArg _ (funext fun i => congrFun (h i) j)

end Narrows

/-! ## Where a constraint's derivation splits the pre-resolution rules -/

section Split

variable [Kinds S] [DecidableEq (Sigma α)] [Nonempty ι] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ : XSystem S α ι}

/-- **The case analysis the pre-resolution rules are guessed by.** A constraint asks for a value
headed by a symbol; its derivation either reads a rule of the frame — and then it is `Project` (or,
failing the side conditions, `Relate`) that applies — or applies that same symbol to recipes that
derive the arguments' values, which is what `Imitate` needs. The symbol is the same because the
value determines it, and reading the value takes an index. -/
theorem xDed_ded_cases {τ : S.Srt} {X : α τ} {f : S.Op} {hf : S.resSort f = τ}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hsat : XSatBy E R false rc lv Γ)
    (hit : XItem.ded X (fun j => Term.app f hf fun i => ts i j) ∈ Γ) :
    (⟨τ, rc τ X, Val.isubst lv (fun j => Term.app f hf fun i => ts i j)⟩ : XFact S α ι)
        ∈ xFacts rc lv Γ ∨
      Kinds.Pub f ∧ ∃ Ns : (i : Fin (S.arity f)) → Term S α (S.argSort f i),
        rc τ X = Term.app f hf Ns ∧
          ∀ i, XDed (xFacts rc lv Γ) (Ns i) (Val.isubst lv (ts i)) := by
  rcases (xDed_of_xSatBy hsat hit).cases_app with hmem | ⟨g, hg, Ns, ss, hpub, hNs, hss, hall⟩
  · exact Or.inl hmem
  -- the value determines the symbol
  have hfg : f = g := by
    have hj := congrFun hss (Classical.arbitrary ι)
    rw [Val.isubst, Term.subst_app, Term.app.injEq] at hj
    exact hj.1
  subst hfg
  have hargs : ∀ i, Val.isubst lv (ts i) = ss i := by
    intro i
    funext j
    have hj := congrFun hss j
    rw [Val.isubst, Term.subst_app, Term.app.injEq] at hj
    exact congrFun (eq_of_heq hj.2) i
  exact Or.inr ⟨hpub, Ns, hNs, fun i => (hargs i) ▸ hall i⟩

/-- **A constraint whose head is not public is met by a rule of the frame.** The derivation's root
cannot apply the symbol, that step asking for a public one, so it reads a fact. This is the half of
the thesis' `lem:comp_fail` that does not need the unifier: `Fail`'s premise denies exactly this. -/
theorem exists_xRule_of_not_pub {τ : S.Srt} {X : α τ} {f : S.Op} {hf : S.resSort f = τ}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ) (hnpub : ¬ Kinds.Pub f)
    (hit : XItem.ded X (fun j => Term.app f hf fun i => ts i j) ∈ Γ) :
    ∃ (M : Term S α τ) (t : Val S α ι τ), XRule Γ M t ∧ rc τ X = M.subst rc ∧
      Val.isubst lv t = Val.isubst lv (fun j => Term.app f hf fun i => ts i j) := by
  rcases xDed_ded_cases hsat hit with hmem | ⟨hpub, -⟩
  · exact exists_xRule_of_mem_xFacts hrc hmem
  · exact absurd hpub hnpub

end Split

/-! ## A recipe the designated variable does not occur in -/

section OneSubst

variable [DecidableEq (Sigma α)]

/-- Replacing a variable a term does not mention changes nothing. -/
theorem subst_oneSubst_of_not_mem {τ₀ : S.Srt} {x : α τ₀} {M₀ : Term S α τ₀} {τ : S.Srt}
    {M : Term S α τ} (h : (⟨τ₀, x⟩ : Sigma α) ∉ M.varFinset) : M.subst (oneSubst x M₀) = M := by
  have h1 : M.subst (oneSubst x M₀) = M.subst Term.idSubst :=
    Term.subst_congr fun p hp => oneSubst_of_ne x M₀ p.2 fun hc => h (hc ▸ hp)
  rw [h1, Term.subst_id]

end OneSubst

/-- **An item that publishes no parameter leaves the parameters where they were.** -/
theorem xPars_eq_of_par_none {it : XItem S α ι} (h : XItem.par it = none) (Γ₁ Γ₂ : XSystem S α ι) :
    xPars (Γ₁ ++ it :: Γ₂) = xPars (Γ₁ ++ Γ₂) := by
  have h1 : (Γ₁ ++ it :: Γ₂ : XSystem S α ι) = Γ₁ ++ [it] ++ Γ₂ := by simp
  rw [h1, xPars_append, xPars_append, xPars_append,
    xPars_eq_empty (Γ := [it]) fun jt hjt => by rw [List.mem_singleton.mp hjt]; exact h,
    Set.union_empty]

/-- **And one that introduces no constraint leaves the constraint variables.** -/
theorem xDed_eq_of_dedVar_none {it : XItem S α ι} (h : XItem.dedVar it = none)
    (Γ₁ Γ₂ : XSystem S α ι) : xDed (Γ₁ ++ it :: Γ₂) = xDed (Γ₁ ++ Γ₂) := by
  have h1 : (Γ₁ ++ it :: Γ₂ : XSystem S α ι) = Γ₁ ++ [it] ++ Γ₂ := by simp
  have h2 : xDed ([it] : XSystem S α ι) = ∅ := by
    ext q
    simp [xDed, h]
  rw [h1, xDed_append, xDed_append, xDed_append, h2, Set.union_empty]

/-! ## The context a derivation is -/

section Ctx

variable [Kinds S] [DecidableEq (Sigma α)] {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **A derivation, read as a public context over the system's own recipes, with the uses of one
environment rule left open.** `C` is that context: filling its hole `X₀` with the rule's recipe
`M₀` and reading the whole under `λ` gives the derivation's own recipe back, and filling it with any
recipe that deduces the rule's value from the system *without* it gives a derivation there — under
any assignment, which is the point, the three lemmas that use this changing the assignment. -/
theorem exists_ctx_of_xDed {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {M₀ : Term S α τ₀}
    {t₀ : Val S α ι τ₀} {X₀ : α τ₀} (hwf : XSysWF (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂))
    (hstrat : XStrat (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂))
    (hrc : RcOk rc (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂))
    (hX₀ : (⟨τ₀, X₀⟩ : Sigma α) ∉ xVars (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂)) :
    ∀ {τ : S.Srt} {P : Term S α τ} {v : Val S α ι τ},
      XDed (xFacts rc lv (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂)) P v →
      ∃ C : Term S α τ, (C.subst (oneSubst X₀ M₀)).subst rc = P ∧
        (∀ y : α τ, C = Term.var y →
          (⟨τ, y⟩ : Sigma α) = ⟨τ₀, X₀⟩ ∨ (⟨τ, y⟩ : Sigma α) ∈ xPars (Γ₁ ++ Γ₂)) ∧
        RecipeIn (xPars (Γ₁ ++ Γ₂) ∪ xDed (Γ₁ ++ Γ₂) ∪ {(⟨τ₀, X₀⟩ : Sigma α)}) C ∧
        ∀ (rc' : Subst S α α) (N : Term S α τ₀), RcOk rc' (Γ₁ ++ Γ₂) →
          ((⟨τ₀, X₀⟩ : Sigma α) ∈ C.varFinset →
            XDed (xFacts rc' lv (Γ₁ ++ Γ₂)) (N.subst rc') (Val.isubst lv t₀)) →
          XDed (xFacts rc' lv (Γ₁ ++ Γ₂)) ((C.subst (oneSubst X₀ N)).subst rc') v := by
  have hpars : xPars (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) = xPars (Γ₁ ++ Γ₂) :=
    xPars_eq_of_par_none rfl Γ₁ Γ₂
  have hdedeq : xDed (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) = xDed (Γ₁ ++ Γ₂) :=
    xDed_eq_of_dedVar_none rfl Γ₁ Γ₂
  intro τ P v h
  induction h with
  | @fact τ' P' v' hmem =>
    rcases mem_xFacts_iff.mp hmem with ⟨w, t, rfl, rfl, hit⟩ | ⟨M, t, rfl, rfl, hit⟩
    · -- a parameter: the context is the parameter itself, which every well-formed assignment fixes
      have hw : (⟨τ', w⟩ : Sigma α) ∈ xPars (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) :=
        List.mem_map.mpr ⟨_, hit, rfl⟩
      have hne : (⟨τ', w⟩ : Sigma α) ≠ ⟨τ₀, X₀⟩ := fun hc =>
        hX₀ (hc ▸ mem_xVars_of_mem_xIntro
          (Set.mem_biUnion hit (XItem.mem_intro_of_bound rfl)))
      have hit' : XItem.pub w t ∈ Γ₁ ++ Γ₂ := by
        rcases List.mem_append.mp hit with hj | hj
        · exact List.mem_append_left _ hj
        · exact List.mem_append_right _ ((List.mem_cons.mp hj).resolve_left (by simp))
      refine ⟨Term.var w, ?_, fun y hy => ?_, ⟨pubTerm_var w, fun q hq => ?_⟩,
        fun rc' N hrc' _ => ?_⟩
      · rw [Term.subst_var, oneSubst_of_ne X₀ M₀ w hne, Term.subst_var, hrc _ hw]
      · obtain rfl : w = y := by simpa using hy
        exact Or.inr (hpars ▸ hw)
      · obtain rfl : q = ⟨τ', w⟩ := by simpa using hq
        exact Or.inl (Or.inl (hpars ▸ hw))
      · rw [Term.subst_var, oneSubst_of_ne X₀ N w hne, Term.subst_var,
          hrc' _ (List.mem_map.mpr ⟨_, hit', rfl⟩)]
        exact .fact (mem_xFacts_iff.mpr (Or.inl ⟨w, t, rfl, rfl, hit'⟩))
    · -- an environment rule: the designated one leaves the hole, the others their own recipe
      by_cases hdisc : (XItem.know M t : XItem S α ι) = XItem.know M₀ t₀
      · -- the designated rule: the context is the hole, and the two values agree
        have hfact : XItem.fact rc lv (XItem.know M t) = XItem.fact rc lv (XItem.know M₀ t₀) :=
          congrArg _ hdisc
        simp only [XItem.fact, Option.some.injEq, Sigma.mk.injEq] at hfact
        obtain ⟨rfl, hpair⟩ := hfact
        have hP : M.subst rc = M₀.subst rc := congrArg Prod.fst (eq_of_heq hpair)
        have hv : Val.isubst lv t = Val.isubst lv t₀ := congrArg Prod.snd (eq_of_heq hpair)
        refine ⟨Term.var X₀, ?_, fun y hy => ?_, ⟨pubTerm_var X₀, fun q hq => ?_⟩,
          fun rc' N _ hN => ?_⟩
        · rw [Term.subst_var, oneSubst_self]
          exact hP.symm
        · obtain rfl : X₀ = y := by simpa using hy
          exact Or.inl rfl
        · obtain rfl : q = ⟨_, X₀⟩ := by simpa using hq
          exact Or.inr rfl
        · rw [Term.subst_var, oneSubst_self, hv]
          exact hN (by simp)
      · obtain ⟨Δ₁, Δ₂, hdec⟩ := List.append_of_mem hit
        obtain ⟨-, -, hrecipes⟩ := hwf.at_pos hdec
        have hit' : XItem.know M t ∈ Γ₁ ++ Γ₂ := by
          rcases List.mem_append.mp hit with hj | hj
          · exact List.mem_append_left _ hj
          · exact List.mem_append_right _ ((List.mem_cons.mp hj).resolve_left hdisc)
        have hM : M.subst (oneSubst X₀ M₀) = M := subst_oneSubst_of_not_mem fun hc =>
          hX₀ (mem_xVars_of_mem_recipeVars hit (by rw [XItem.recipeVars]; exact hc))
        have hMN : ∀ N : Term S α τ₀, M.subst (oneSubst X₀ N) = M := fun N =>
          subst_oneSubst_of_not_mem fun hc =>
            hX₀ (mem_xVars_of_mem_recipeVars hit (by rw [XItem.recipeVars]; exact hc))
        refine ⟨M, by rw [hM], fun y hy => ?_, ⟨hrecipes.1, fun q hq => ?_⟩,
          fun rc' N _ _ => ?_⟩
        · refine Or.inr (hpars ▸ ?_)
          have hstratM : XRuleOk (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) M t := hstrat _ hit
          exact hstratM.1 y hy
        · rcases hrecipes.2 hq with hq' | hq'
          · refine Or.inl (Or.inl (hpars ▸ ?_))
            rw [hdec, xPars_append]
            exact Or.inl hq'
          · refine Or.inl (Or.inr (hdedeq ▸ ?_))
            rw [hdec, xDed_append]
            exact Or.inl hq'
        · rw [hMN N]
          exact .fact (mem_xFacts_iff.mpr (Or.inr ⟨M, t, rfl, rfl, hit'⟩))
  | @app τ' f hf hpub Ms ts _ ih =>
    choose Cs hCs hCsv hCsr hCs' using ih
    refine ⟨.app f hf Cs, ?_, fun y hy => absurd hy (by simp), ⟨?_, fun q hq => ?_⟩,
      fun rc' N hrc' hN => ?_⟩
    · rw [Term.subst_app, Term.subst_app]
      exact congrArg _ (funext fun i => hCs i)
    · intro g hg
      rcases hg.app_inv with rfl | ⟨i, hi⟩
      · exact hpub
      · exact (hCsr i).1 g hi
    · rw [Term.varFinset_app, Finset.coe_biUnion] at hq
      obtain ⟨i, -, hq⟩ := Set.mem_iUnion₂.mp hq
      exact (hCsr i).2 hq
    · rw [Term.subst_app, Term.subst_app]
      refine .app hf hpub _ _ fun i => hCs' i rc' N hrc' fun hi => hN ?_
      rw [Term.varFinset_app, Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ i, hi⟩

/-- **A derivation, read as a public context over the system's own recipes**, with nothing left
open. This is the reading `Coalesce` and `Narrowing` need — there the constraints' recipes are the
system of equations, and the variable Lemma 4.18 replaces is one the system already has. -/
theorem exists_ctx_of_xDed' {Γ : XSystem S α ι} (hwf : XSysWF Γ) (hstrat : XStrat Γ)
    (hrc : RcOk rc Γ) :
    ∀ {τ : S.Srt} {P : Term S α τ} {v : Val S α ι τ}, XDed (xFacts rc lv Γ) P v →
      ∃ C : Term S α τ, C.subst rc = P ∧
        (∀ y : α τ, C = Term.var y → (⟨τ, y⟩ : Sigma α) ∈ xPars Γ) ∧
        RecipeIn (xPars Γ ∪ xDed Γ) C ∧
        ((∀ (ν : S.Srt) (M : Term S α ν) (t : Val S α ι ν), XRule Γ M t →
            ∀ q ∈ M.varFinset, dedLevel Γ q < maxpar Γ M) →
          ∀ q ∈ C.varFinset, dedLevel Γ q < maxpar Γ C) ∧
        ∀ rc' : Subst S α α, RcOk rc' Γ → XDed (xFacts rc' lv Γ) (C.subst rc') v := by
  intro τ P v h
  induction h with
  | @fact τ' P' v' hmem =>
    rcases mem_xFacts_iff.mp hmem with ⟨w, t, rfl, rfl, hit⟩ | ⟨M, t, rfl, rfl, hit⟩
    · have hw : (⟨τ', w⟩ : Sigma α) ∈ xPars Γ := List.mem_map.mpr ⟨_, hit, rfl⟩
      refine ⟨Term.var w, ?_, fun y hy => ?_, ⟨pubTerm_var w, fun q hq => ?_⟩,
        fun htot => htot τ' (Term.var w) t (Or.inl ⟨w, rfl, hit⟩), fun rc' hrc' => ?_⟩
      · rw [Term.subst_var, hrc _ hw]
      · obtain rfl : w = y := by simpa using hy
        exact hw
      · obtain rfl : q = ⟨τ', w⟩ := by simpa using hq
        exact Or.inl hw
      · rw [Term.subst_var, hrc' _ hw]
        exact .fact (mem_xFacts_iff.mpr (Or.inl ⟨w, t, rfl, rfl, hit⟩))
    · obtain ⟨A, B, hdec⟩ := List.append_of_mem hit
      obtain ⟨-, -, hrecipes⟩ := hwf.at_pos hdec
      refine ⟨M, rfl, fun y hy => (hstrat _ hit).1 y hy, ⟨hrecipes.1, fun q hq => ?_⟩,
        fun htot => htot τ' M t (Or.inr hit),
        fun rc' _ => .fact (mem_xFacts_iff.mpr (Or.inr ⟨M, t, rfl, rfl, hit⟩))⟩
      rcases hrecipes.2 hq with hq' | hq'
      · exact Or.inl (by rw [hdec, xPars_append]; exact Or.inl hq')
      · exact Or.inr (by rw [hdec, xDed_append]; exact Or.inl hq')
  | @app τ' f hf hpub Ms ts _ ih =>
    choose Cs hCs hCsv hCsr hCst hCs' using ih
    refine ⟨.app f hf Cs, ?_, fun y hy => absurd hy (by simp), ⟨?_, fun q hq => ?_⟩,
      fun htot q hq => ?_, fun rc' hrc' => ?_⟩
    · rw [Term.subst_app]
      exact congrArg _ (funext fun i => hCs i)
    · intro g hg
      rcases hg.app_inv with rfl | ⟨i, hi⟩
      · exact hpub
      · exact (hCsr i).1 g hi
    · rw [Term.varFinset_app, Finset.coe_biUnion] at hq
      obtain ⟨i, -, hq⟩ := Set.mem_iUnion₂.mp hq
      exact (hCsr i).2 hq
    · rw [Term.varFinset_app, Finset.mem_biUnion] at hq
      obtain ⟨i, -, hq⟩ := hq
      refine lt_of_lt_of_le (hCst i htot q hq) ?_
      rw [maxpar_app]
      exact Finset.le_sup (f := fun j => maxpar Γ (Cs j)) (Finset.mem_univ i)
    · rw [Term.subst_app]
      exact .app hf hpub _ _ fun i => hCs' i rc' hrc'

end Ctx

end Procedure
