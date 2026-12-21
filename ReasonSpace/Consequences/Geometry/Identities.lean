module

public import ReasonSpace.Representation.Euclidean
public import Mathlib.Analysis.Convex.StrictConvexBetween

@[expose] public section

noncomputable section
open scoped RealInnerProductSpace
namespace ReasonSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A point equidistant from both ends at half their distance is the midpoint. -/
theorem eq_midpoint_iff_dist (x t y : V) :
    (dist x t = dist t y ∧ dist x y / 2 = dist x t) ↔ t = midpoint ℝ x y := by
  constructor
  · rintro ⟨h,k⟩
    exact eq_midpoint_of_dist_eq_half k.symm (h.symm.trans k.symm)
  · rintro rfl
    exact ⟨(dist_left_mid x y).trans (dist_mid_right x y).symm,(dist_left_mid x y).symm⟩

/-- `t` is the midpoint of `a` and `b` exactly when `b` extends `a` through `t`. -/
theorem extend_iff (a t b : V) : t = midpoint ℝ a b ↔ b = (2:ℝ) • t - a := by
  rw [midpoint_eq_smul_add, invOf_eq_inv]
  constructor <;> rintro rfl <;> module

/-- `t` is the midpoint of `a` and the midpoint of `t` and `b` exactly when it is
one third of the way from `a` to `b`. -/
theorem third_iff (a t b : V) :
    t = midpoint ℝ a (midpoint ℝ t b) ↔ t = (1/3:ℝ) • ((2:ℝ) • a + b) := by
  rw [midpoint_eq_smul_add, midpoint_eq_smul_add, invOf_eq_inv]
  constructor
  · intro h
    calc
      t = (4/3:ℝ) • t - (1/3:ℝ) • t := by module
      _ = _ := by nth_rw 1 [h]; module
  · rintro rfl; module

/-- The difference of the squared distances from `x` to `b - v` and `b + v`. -/
theorem opposite (x b v : V) :
    dist x (b-v) ^ 2 - dist x (b+v) ^ 2 = 4 * ⟪x-b,v⟫ := by
  rw [dist_eq_norm, dist_eq_norm, sub_sub_eq_add_sub, add_sub_right_comm,
    ← sub_sub, norm_add_sq_real, norm_sub_sq_real (x-b) v]
  ring

/-- `x` is equidistant from `b - v` and `b + v` exactly when `x - b` is orthogonal to `v`. -/
theorem neutral (x b v : V) : dist x (b-v) = dist x (b+v) ↔ ⟪x-b,v⟫ = 0 := by
  rw [← dist_sq_eq]
  constructor <;> intro h <;> linarith [opposite x b v]

end ReasonSpace
