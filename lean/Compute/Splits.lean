import Compute.DecEq

/-!
# Decompositions of a list

Every rule of `tab:proc_rules1` and `tab:proc_rules2` is stated at a system **decomposed**: `Γ₁ ++
item :: Γ₂`, and `Coalesce` at a system decomposed twice. An enumerator has to produce those
decompositions, and the two statements it needs of them are here, in the only generality they want:
the list of all ways of writing a list in that form, with soundness and completeness.

The completeness direction is what makes an enumerator complete, and it is the one that is proved
by induction on the **prefix** rather than on the list.
-/

namespace Compute

variable {β : Type}

/-- Accumulator helper for `splits`: builds decompositions in a single linear pass instead of
re-mapping the tail at every cons. -/
def splitsAux (rpre : List β) : List β → List (List β × β × List β)
  | [] => []
  | b :: l => (rpre.reverse, b, l) :: splitsAux (b :: rpre) l

/-- **Every way of writing a list as `pre ++ x :: post`.** -/
def splits (l : List β) : List (List β × β × List β) := splitsAux [] l

theorem splitsAux_eq (rpre : List β) :
    ∀ l : List β,
      splitsAux rpre l = (splitsAux [] l).map fun s => (rpre.reverse ++ s.1, s.2.1, s.2.2)
  | [] => rfl
  | b :: l => by
    simp only [splitsAux, List.map_cons, List.reverse_nil, List.append_nil]
    congr 1
    rw [splitsAux_eq (b :: rpre) l, splitsAux_eq [b] l, List.map_map]
    refine List.map_congr_left fun s _ => ?_
    simp only [Function.comp_def, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.append_assoc, List.singleton_append]

@[simp] theorem splits_nil : splits ([] : List β) = [] := rfl

theorem splits_cons (b : β) (l : List β) :
    splits (b :: l) = ([], b, l) :: (splits l).map fun s => (b :: s.1, s.2.1, s.2.2) := by
  simp only [splits, splitsAux, List.reverse_nil]
  congr 1
  rw [splitsAux_eq [b] l]
  rfl

/-- **Soundness**: each one is a decomposition. -/
theorem eq_of_mem_splits : ∀ {l : List β} {s : List β × β × List β},
    s ∈ splits l → l = s.1 ++ s.2.1 :: s.2.2
  | [], _, h => by simp at h
  | b :: l, s, h => by
    rw [splits_cons, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · obtain ⟨s', hs', rfl⟩ := List.mem_map.mp h
      exact congrArg (b :: ·) (eq_of_mem_splits hs')

/-- **Completeness**: every decomposition is one. -/
theorem mem_splits_of_eq : ∀ (pre : List β) (x : β) (post : List β),
    (pre, x, post) ∈ splits (pre ++ x :: post)
  | [], x, post => by simp [splits_cons]
  | b :: pre, x, post => by
    rw [List.cons_append, splits_cons, List.mem_cons]
    exact Or.inr (List.mem_map.mpr ⟨(pre, x, post), mem_splits_of_eq pre x post, rfl⟩)

theorem mem_splits_iff {l : List β} {s : List β × β × List β} :
    s ∈ splits l ↔ l = s.1 ++ s.2.1 :: s.2.2 := by
  refine ⟨eq_of_mem_splits, fun h => ?_⟩
  obtain ⟨pre, x, post⟩ := s
  subst h
  exact mem_splits_of_eq pre x post

/-! ## The two-way cuts

The two `Context` rules are stated at a system cut in two, `Γ₁ ++ Γ₂`, and insert their block at the
cut. That position is *data the rule carries* — the thesis' free arity `k ∈ {0,…,k₀}` — and it is
not slack: a constraint's arity is its content, so the remark that `k = k₀` "subsumes" the others is
false. An enumerator that took one cut would be incomplete, so it takes them all.
-/

/-- Accumulator helper for `cuts`. -/
def cutsAux (rpre : List β) : List β → List (List β × List β)
  | [] => [(rpre.reverse, [])]
  | b :: l => (rpre.reverse, b :: l) :: cutsAux (b :: rpre) l

/-- **Every way of cutting a list in two.** -/
def cuts (l : List β) : List (List β × List β) := cutsAux [] l

theorem cutsAux_eq (rpre : List β) :
    ∀ l : List β, cutsAux rpre l = (cutsAux [] l).map fun c => (rpre.reverse ++ c.1, c.2)
  | [] => by simp [cutsAux]
  | b :: l => by
    simp only [cutsAux, List.map_cons, List.reverse_nil, List.append_nil]
    congr 1
    rw [cutsAux_eq (b :: rpre) l, cutsAux_eq [b] l, List.map_map]
    refine List.map_congr_left fun c _ => ?_
    simp only [Function.comp_def, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.append_assoc, List.singleton_append]

@[simp] theorem cuts_nil : cuts ([] : List β) = [([], [])] := rfl

theorem cuts_cons (b : β) (l : List β) :
    cuts (b :: l) = ([], b :: l) :: (cuts l).map fun c => (b :: c.1, c.2) := by
  simp only [cuts, cutsAux, List.reverse_nil]
  congr 1
  rw [cutsAux_eq [b] l]
  rfl

/-- **Soundness**: each one is a cut. -/
theorem eq_of_mem_cuts : ∀ {l : List β} {c : List β × List β}, c ∈ cuts l → l = c.1 ++ c.2
  | [], c, h => by
    rw [cuts_nil, List.mem_singleton] at h
    subst h
    rfl
  | b :: l, c, h => by
    rw [cuts_cons, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp h
      exact congrArg (b :: ·) (eq_of_mem_cuts hc')

/-- **Completeness**: every cut is one. -/
theorem mem_cuts_of_eq : ∀ (pre post : List β), (pre, post) ∈ cuts (pre ++ post)
  | [], post => by
    rw [List.nil_append]
    cases post with
    | nil => exact List.mem_cons_self ..
    | cons b l => rw [cuts_cons]; exact List.mem_cons_self ..
  | b :: pre, post => by
    rw [List.cons_append, cuts_cons, List.mem_cons]
    exact Or.inr (List.mem_map.mpr ⟨(pre, post), mem_cuts_of_eq pre post, rfl⟩)

theorem mem_cuts_iff {l : List β} {c : List β × List β} : c ∈ cuts l ↔ l = c.1 ++ c.2 := by
  refine ⟨eq_of_mem_cuts, fun h => ?_⟩
  obtain ⟨pre, post⟩ := c
  subst h
  exact mem_cuts_of_eq pre post

end Compute
