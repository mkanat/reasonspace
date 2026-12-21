module

public import ReasonSpace.Foundations.Formation
public import ReasonSpace.Consequences.Constructions.Recipes

@[expose] public section

/-! §§34 and 36. A construction can use a smaller family of questions
while each extension preserves the full system of answers. -/
noncomputable section
namespace ReasonSpace.Paper
universe u
variable {I : Type u} [Fintype I] {s : Laws I}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : I → V}

namespace Display

/-- Replace a finite Collection by the actual point at its mark. All History
steps use individual M. If a label already occupies that mark, the history
still ends with that label as the mark's unique occupant, though it need not
take zero steps. -/
theorem realize_mark {x : W I} (h : Valid x) (p : I → V) (d : Display.{u} V)
    (available : ∀ i, d.Has (p i)) :
    ∃ e : Display.{u} V, History d e ∧ e.Has (mark p x) := by
  suffices ∃ r : FiniteSearch.Recipe d.labels, FiniteSearch.value d.drawing r = mark p x by
    obtain ⟨r,e⟩ := this
    rw [← e]
    exact d.realize r
  have f := formed_iff.mpr h
  clear h
  induction f with
  | single i =>
    obtain ⟨j,e⟩ := available i
    exact ⟨.leaf j,by rw [mark_atom]; exact e⟩
  | group _ _ _ left right =>
    obtain ⟨a,ea⟩ := left
    obtain ⟨b,eb⟩ := right
    exact ⟨.pair .bisect a b,by rw [mark_pair,← ea,← eb]; rfl⟩

open scoped Classical in
/-- If two marks coincide we can settle their comparison by identity.
Only in the remaining case does the Observer ask a Similarity question. -/
def comparePoints (s : Laws I) (i j k : I) :=
  if i = j ∨ j = k then True else if i = k then False else s.r (atom i) (atom j) (atom k)

open scoped Classical in
/-- In a represented system, `comparePoints` is the distance comparison of the drawn labels. -/
theorem compare_correct (r : RepresentsAll p s) (i j k : I) :
    comparePoints s i j k ↔ dist (p i) (p j) ≤ dist (p i) (p k) := by
  unfold comparePoints
  split
  · rename_i h
    rcases h with rfl|rfl <;> simp [dist_nonneg]
  rename_i h
  have ij : i ≠ j := fun e => h (.inl e)
  have jk : j ≠ k := fun e => h (.inr e)
  split
  · rename_i ik
    subst k
    simp [r.1.ne ij]
  rename_i ik
  rw [r.weak (ask_atoms ij ik jk)]
  simp

/-- Simulate both answer bits of any permissible question, using only
individuals for the final comparison. The proof is for a fixed completion. -/
theorem recover_question (d : Display.{u} V) {u x y : W d.labels} (q : Ask u x y) :
    ∃ (e : Display.{u} V) (_ : History d e) (i j k : e.labels),
      (d.decisions.r u x y ↔ comparePoints e.decisions i j k) ∧
      (d.decisions.r u y x ↔ comparePoints e.decisions i k j) := by
  obtain ⟨f,h,w⟩ := realize_mark q.subject d.drawing d (fun i => ⟨i,rfl⟩)
  obtain ⟨g,l,v⟩ := realize_mark q.first d.drawing f (fun i => h.retain ⟨i,rfl⟩)
  obtain ⟨e,m,k,c⟩ := realize_mark q.second d.drawing g (fun i => l.retain (h.retain ⟨i,rfl⟩))
  obtain ⟨i,a⟩ := m.retain (l.retain w)
  obtain ⟨j,b⟩ := m.retain v
  refine ⟨e,h.thenDo (l.thenDo m),i,j,k,?_⟩
  rw [d.verifies.weak q,d.verifies.weak q.rev,compare_correct e.verifies,
    compare_correct e.verifies,a,b,c]
  simp

end Display

end ReasonSpace.Paper
