module

public import ReasonSpace.Consequences.Constructions.Recipes

@[expose] public section

/-! §§34 and 36. A construction can use a smaller family of questions
while each extension preserves the full system of answers. -/
namespace ReasonSpace.Paper
universe u
variable {I J : Type u} [Fintype I] [Fintype J] {s : Laws I}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : I → V}

namespace FiniteSearch

/-- The recipe depends only on the description and the names of its original
labels at this stage. Each joint calls the two-question midpoint search. -/
def markRecipe (t : Term I) (f : I → J) : Recipe J :=
  t.eval (.pair .bisect) (fun i => .leaf (f i))

/-- The same recipe works for every drawing and every consistent branch of
the search, including branches on which a mark is already occupied. -/
theorem mark_plan [DecidableEq J] (t : Term I) (f : I → J) (q : J → V) :
    Certified q (markRecipe t f) (mark (q ∘ f) (weights t)) := by
  suffices value q (markRecipe t f) = mark (q ∘ f) (weights t) by
    rw [← this]
    exact certify _ _
  induction t with
  | point i => exact (mark_atom (q ∘ f) i).symm
  | joint a b ha hb =>
    rw [weights_joint,mark_pair,← ha,← hb]
    rfl

end FiniteSearch

namespace Display

/-- Follow the original labels through successive creations. Each fresh
label is named none, so an old name simply acquires one more some. -/
theorem History.names {d e : Display.{u} V} (h : History d e) :
    ∃ f : d.labels → e.labels, e.drawing ∘ f = d.drawing := by
  induction h with
  | start => exact ⟨id, rfl⟩
  | step _ _ _ _ _ _ ih =>
    obtain ⟨f,hf⟩ := ih
    exact ⟨some ∘ f,hf⟩

/-- Realize a description on the original labels in the current display. -/
theorem realize_mark {d e : Display.{u} V} (hist : History d e) {x : W d.labels}
    (h : Valid x) : ∃ g : Display.{u} V, History e g ∧ g.Has (mark d.drawing x) := by
  classical
  obtain ⟨t,rfl⟩ := h.finite
  obtain ⟨f,keep⟩ := hist.names
  have plan := FiniteSearch.mark_plan t f e.drawing
  rw [keep] at plan
  exact plan.history e.decisions e.verifies

open scoped Classical in
/-- If two marks coincide we can settle their comparison by identity.
Only in the remaining case does the Observer ask a Similarity question. -/
noncomputable def comparePoints (s : Laws I) (i j k : I) :=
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

/-- Realize the subject and both alternatives at their original marks, then
recover both answer bits by comparing the resulting individual labels. -/
theorem recover_question (d : Display.{u} V) {u x y : W d.labels} (q : Ask u x y) :
    ∃ (e : Display.{u} V) (_ : History d e) (i j k : e.labels),
      e.drawing i = mark d.drawing u ∧
      e.drawing j = mark d.drawing x ∧
      e.drawing k = mark d.drawing y ∧
      (d.decisions.r u x y ↔ comparePoints e.decisions i j k) ∧
      (d.decisions.r u y x ↔ comparePoints e.decisions i k j) := by
  obtain ⟨f,h,w⟩ := realize_mark (History.start (d := d)) q.subject
  obtain ⟨g,l,v⟩ := realize_mark h q.first
  obtain ⟨e,m,k,c⟩ := realize_mark (h.thenDo l) q.second
  obtain ⟨i,a⟩ := m.retain (l.retain w)
  obtain ⟨j,b⟩ := m.retain v
  refine ⟨e,h.thenDo (l.thenDo m),i,j,k,a,b,c,?_⟩
  rw [d.verifies.weak q,d.verifies.weak q.rev,compare_correct e.verifies,
    compare_correct e.verifies,a,b,c]
  simp

end Display

end ReasonSpace.Paper
