module

public import Mathlib.Analysis.Convex.StrictConvexBetween
public import ReasonSpace.Consequences.Geometry.Lines

@[expose] public section

/-! The equality case of the triangle inequality, in the language of paper §44. -/
noncomputable section
namespace ReasonSpace.Paper
variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {s : Laws I} {p : I → V} {a b c : I}

/-- Equality in the triangle inequality for three distinct labels is betweenness. -/
theorem RepresentsAll.triangle (h : RepresentsAll p s) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    dist (p a) (p c) < dist (p a) (p b) + dist (p b) (p c) ↔ ¬ s.between a b c := by
  rw [h.between ab ac bc, mem_segment_iff_wbtw, dist_lt_dist_add_dist_iff]

end ReasonSpace.Paper
