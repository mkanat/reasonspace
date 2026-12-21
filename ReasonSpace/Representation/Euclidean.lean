module

public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Tactic.Module

@[expose] public section

/-! Midpoint and distance identities in a real inner product space. -/
noncomputable section
open scoped RealInnerProductSpace
namespace ReasonSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Midpoints toward a common point are half as far apart as the original points. -/
theorem mid_dist (a b c : V) :
    dist (midpoint ℝ a c) (midpoint ℝ b c) = dist a b / 2 := by
  simp only [dist_eq_norm, midpoint_eq_smul_add, invOf_eq_inv, ← smul_sub,
    add_sub_add_right_eq_sub, norm_smul, Real.norm_eq_abs]
  norm_num
  ring

/-- An endpoint is half the length from the midpoint (mathlib's `dist_left_midpoint`). -/
theorem dist_left_mid (x y : V) : dist x (midpoint ℝ x y) = dist x y / 2 := by
  rw [dist_left_midpoint,Real.norm_two,inv_mul_eq_div]
/-- The midpoint is half the length from the first endpoint. -/
theorem dist_mid_left (x y : V) : dist (midpoint ℝ x y) x = dist x y / 2 := by
  rw [dist_midpoint_left,Real.norm_two,inv_mul_eq_div]
/-- The midpoint is half the length from the second endpoint. -/
theorem dist_mid_right (x y : V) : dist (midpoint ℝ x y) y = dist x y / 2 := by
  rw [dist_midpoint_right,Real.norm_two,inv_mul_eq_div]

/-- The median formula (Apollonius). -/
theorem median (a b x : V) :
    dist (midpoint ℝ a b) x ^ 2 =
    (dist a x ^ 2 + dist b x ^ 2) / 2 - dist a b ^ 2 / 4 := by
  simp only [dist_eq_norm, midpoint_eq_smul_add, invOf_eq_inv, ← real_inner_self_eq_norm_sq,
    inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm b a, real_inner_comm x a, real_inner_comm x b]
  ring

section Squares
variable {α : Type*} [PseudoMetricSpace α]

/-- Distances compare as their squares do. -/
theorem dist_sq_le {a b c d : α} :
    dist a b ^ 2 ≤ dist c d ^ 2 ↔ dist a b ≤ dist c d :=
  sq_le_sq₀ dist_nonneg dist_nonneg

/-- Distances compare strictly as their squares do. -/
theorem dist_sq_lt {a b c d : α} :
    dist a b ^ 2 < dist c d ^ 2 ↔ dist a b < dist c d :=
  sq_lt_sq₀ dist_nonneg dist_nonneg

/-- Distances are equal exactly when their squares are. -/
theorem dist_sq_eq {a b c d : α} :
    dist a b ^ 2 = dist c d ^ 2 ↔ dist a b = dist c d :=
  pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero

end Squares

/-- If two points each weakly favor `x` over `y` by distance, so does their midpoint,
strictly if either does. -/
theorem mid_agree {p q x y : V} (a : dist p x ≤ dist p y) (b : dist q x ≤ dist q y) :
    dist (midpoint ℝ p q) x ≤ dist (midpoint ℝ p q) y ∧
    (dist p x < dist p y ∨ dist q x < dist q y →
      dist (midpoint ℝ p q) x < dist (midpoint ℝ p q) y) := by
  simp only [← dist_sq_le, ← dist_sq_lt, median] at *
  constructor
  · linarith
  · rintro (h | h) <;> linarith

end ReasonSpace
