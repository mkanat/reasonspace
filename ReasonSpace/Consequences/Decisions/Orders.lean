module

public import ReasonSpace.Consequences.Decisions.Model

@[expose] public section

/-! T4. Rank an abstract weak order by the sizes of its lower sets.
Only comparisons of nontrivial unordered pairs are prescribed. -/
noncomputable section
namespace ReasonSpace.Paper
variable {I : Type*} [Fintype I]

/-- An ordered pair of distinct labels. -/
abbrev Edge (I : Type*) := {e : I × I // e.1 ≠ e.2}

/-- The same two labels in the opposite order. -/
def Edge.reverse (e : Edge I) : Edge I := ⟨(e.val.2,e.val.1),e.property.symm⟩

/-- §30. Every total preorder on pairs of distinct labels that ranks each pair with its
reverse is the order of distances in a drawing of dimension `card I - 1` that represents
some system of laws. -/
theorem realize_order (r : Edge I → Edge I → Prop)
    (total : ∀ x y, r x y ∨ r y x)
    (trans : ∀ x y z, r x y → r y z → r x z)
    (sym : ∀ x, r x x.reverse) :
    ∃ (s : Laws I) (p : I → EuclideanSpace ℝ (I ⊕ I × I)),
      RepresentsAll p s ∧ Module.finrank ℝ (vectorSpan ℝ (Set.range p)) = Fintype.card I - 1 ∧
      ∀ x y : Edge I, r x y ↔ dist (p x.val.1) (p x.val.2) ≤ dist (p y.val.1) (p y.val.2) := by
  classical
  let lower (x : Edge I) := Finset.univ.filter (fun y => r y x)
  have sub {x y} (h : r x y) : lower x ⊆ lower y := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,trans _ _ _ (Finset.mem_filter.mp hz).2 h⟩
  have ord (x y : Edge I) : r x y ↔ (lower x).card ≤ (lower y).card := by
    refine ⟨fun h => Finset.card_le_card (sub h),fun h => ?_⟩
    by_contra k
    have strict : lower y ⊂ lower x := by
      refine ⟨sub ((total x y).resolve_left k),fun g => k ?_⟩
      exact (Finset.mem_filter.mp (g (Finset.mem_filter.mpr
        ⟨Finset.mem_univ x,(total x x).elim id id⟩))).2
    exact h.not_gt (Finset.card_lt_card strict)
  let rank (i j : I) : ℝ := if h : i ≠ j then (lower ⟨(i,j),h⟩).card else 0
  have e (i j : I) : rank i j = rank j i := by
    by_cases h : i = j
    · rw [h]
    let x : Edge I := ⟨(i,j),h⟩
    have t := le_antisymm ((ord x x.reverse).mp (sym x)) ((ord x.reverse x).mp (sym x.reverse))
    simp only [rank,dite_eq_left h,dite_eq_left (Ne.symm h)]
    exact congrArg Nat.cast t
  obtain ⟨s,p,h,g,k⟩ := full_order rank e
  refine ⟨s,p,h,simplex_rank g,fun x y => ?_⟩
  rw [k _ _ _ _ x.property y.property,ord]
  simp only [rank,dite_eq_left x.property,dite_eq_left y.property,Nat.cast_le]

/-- §30. If every label ties every two others, the chosen model spans `card I - 1`
dimensions. -/
theorem Laws.equidistant (s : Laws I)
    (ties : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k → s.tie (atom i) (atom j) (atom k)) :
    Module.finrank ℝ (vectorSpan ℝ (Set.range s.point)) = Fintype.card I - 1 := by
  classical
  apply simplex_rank
  rcases subsingleton_or_nontrivial I with _ | _
  · exact affineIndependent_of_subsingleton ℝ _
  obtain ⟨o,u,ou⟩ := exists_pair_ne I
  have same (i j k : I) (ij : i ≠ j) (ik : i ≠ k) : s.length i j = s.length i k := by
    by_cases jk : j = k
    · rw [jk]
    exact s.model.represents.equal (ties i j k ij ik jk)
  apply equilateral ((s.length_pos _ _).mpr ou)
  intro i j ij
  by_cases io : i = o
  · subst i
    exact same o j u ij ou
  exact (same i j o ij io).trans ((dist_comm _ _).trans (same o i u (Ne.symm io) ou))

/-- T4. If every label ties every two others, every drawing spans `card I - 1`
dimensions. -/
theorem RepresentsAll.equidistant {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {s : Laws I} {p : I → V} (h : RepresentsAll p s)
    (ties : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k → s.tie (atom i) (atom j) (atom k)) :
    Module.finrank ℝ (vectorSpan ℝ (Set.range p)) = Fintype.card I - 1 :=
  (s.dimension p h).symm.trans (s.equidistant ties)

/-- §29. Every completion of a record gives the answer `e` exactly when every
feasible choice of bits for that question is `e`'s. Both sides hold vacuously for
an inconsistent record; `forced_iff` adds consistency. -/
theorem forced_answer (l : List (Entry I)) (e : Entry I) :
    (∀ s : Laws I, Fits s.r l → e.holds s.r) ↔
    ∀ f : Entry I, f.subject = e.subject → f.first = e.first → f.second = e.second →
      (∃ G, Certifies G (f :: l)) → f.forward = e.forward ∧ f.backward = e.backward := by
  constructor
  · intro forced f hs hx hy ok
    obtain ⟨s,h⟩ := (certificate _).mpr ok
    have k := forced s (fun i hi => h i (List.mem_cons_of_mem _ hi))
    have t := h f (by simp)
    rw [Entry.holds,hs,hx,hy] at t
    exact ⟨Bool.eq_iff_iff.mpr (t.1.trans k.1.symm),Bool.eq_iff_iff.mpr (t.2.trans k.2.symm)⟩
  intro unique s fits
  classical
  let f : Entry I := { e with
    forward := decide (s.r e.subject e.first e.second)
    backward := decide (s.r e.subject e.second e.first)
    answer := by simpa using s.total e.legal }
  have truth : f.holds s.r := by simp [Entry.holds,f]
  have ok : Fits s.r (f :: l) := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|g
    · exact truth
    exact fits _ g
  obtain ⟨a,b⟩ := unique f rfl rfl rfl ((certificate _).mp ⟨s,ok⟩)
  rw [Entry.holds,← a,← b]
  exact truth

/-- T3d. An answer is forced by a consistent record exactly when adjoining it keeps
the matrix system feasible and adjoining any answer with other bits does not. -/
theorem forced_iff (l : List (Entry I)) (e : Entry I) :
    ((∃ s : Laws I, Fits s.r l) ∧ (∀ s : Laws I, Fits s.r l → e.holds s.r)) ↔
    (∃ G, Certifies G (e :: l)) ∧
    ∀ f : Entry I, f.subject = e.subject → f.first = e.first → f.second = e.second →
      (f.forward ≠ e.forward ∨ f.backward ≠ e.backward) → ¬ ∃ G, Certifies G (f :: l) := by
  constructor
  · rintro ⟨⟨s,hs⟩,h⟩
    refine ⟨(certificate _).mp ⟨s,fun i hi => ?_⟩,fun f a b d ne fe => ?_⟩
    · rcases List.mem_cons.mp hi with rfl|m
      · exact h s hs
      exact hs i m
    · obtain ⟨u,v⟩ := (forced_answer l e).mp h f a b d fe
      exact ne.elim (· u) (· v)
  rintro ⟨ok,h⟩
  obtain ⟨s,hs⟩ := (certificate _).mpr ok
  refine ⟨⟨s,fun i hi => hs i (List.mem_cons_of_mem _ hi)⟩,(forced_answer l e).mpr ?_⟩
  intro f a b d fe
  exact ⟨Classical.byContradiction fun ne => h f a b d (.inl ne) fe,
    Classical.byContradiction fun ne => h f a b d (.inr ne) fe⟩

end ReasonSpace.Paper
