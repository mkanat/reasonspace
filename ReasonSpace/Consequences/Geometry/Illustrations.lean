module

public import ReasonSpace.Representation.Euclidean
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-! §§31, 33 and 39–40. Numerical witnesses for the distinctions in
the figures. All squared distances are exact. -/
noncomputable section
namespace ReasonSpace.Paper
namespace Figures
/-- Euclidean three-space for the figures. -/
abbrev E := EuclideanSpace ℝ (Fin 3)
/-- The point with the given coordinates. -/
def vec (a b c : ℝ) : E := WithLp.toLp 2 ![a,b,c]
/-- Vertex A of the figures. -/
def a := vec (-1) (-1) 0
/-- Vertex B of the figures. -/
def b := vec 1 (-1) 2
/-- Vertex C of the figures. -/
def c := vec 1 1 0
/-- The fourth vertex in the plane of A, B and C. -/
def flat := vec (-1) 1 (-2)
/-- The fourth vertex off the plane of A, B and C. -/
def fold := vec 1 (-1) (-2)

/-- The lengths of the diamond ABCD: five of the six pairs at squared distance 8,
and BD longer. -/
def diamond (d : E) :=
  dist a b ^ 2 = 8 ∧ dist b c ^ 2 = 8 ∧ dist a c ^ 2 = 8 ∧
  dist a d ^ 2 = 8 ∧ dist c d ^ 2 = 8 ∧ 8 < dist b d ^ 2

/-- Both placements of D give the same diamond lengths, but they answer the
Collection question about A differently. -/
theorem diamonds :
    diamond flat ∧ diamond fold ∧
    dist a (midpoint ℝ a c) = dist a (midpoint ℝ b flat) ∧
    dist a (midpoint ℝ a c) < dist a (midpoint ℝ b fold) := by
  rw [← dist_sq_eq,← dist_sq_lt]
  norm_num [diamond,flat,fold,a,b,c,vec,midpoint_eq_smul_add,invOf_eq_inv,
    EuclideanSpace.dist_sq_eq,Fin.sum_univ_three,Real.dist_eq]

/-- Either tie alone is satisfied by a point that is not the midpoint. -/
theorem either_alone :
    let x := vec 0 0 0
    let y := vec 2 0 0
    let t := vec 1 1 0
    let u := vec 0 1 0
    dist t x = dist t y ∧ dist x (midpoint ℝ x y) < dist x t ∧
    dist x u = dist x (midpoint ℝ x y) ∧ dist u x < dist u y := by
  dsimp only
  simp only [← dist_sq_eq,← dist_sq_lt]
  norm_num [vec,midpoint_eq_smul_add,invOf_eq_inv,EuclideanSpace.dist_sq_eq,
    Fin.sum_univ_three,Real.dist_eq]

/-- Algebra shared by the two right-triangle cosine rules in §39. -/
theorem doubling (x y : ℝ) :
    (2*x^2-1)*(2*y^2-1) - (2*(x*y)^2-1) = 2*(1-x^2)*(1-y^2) := by ring

/-- The point `(x, y)` is equidistant from `(1, 2)` and `(-1, -2)` in the fourth-power norm. -/
def equalFourth (x y : ℝ) :=
  (x-1)^4 + (y-2)^4 = (x+1)^4 + (y+2)^4

/-- The fourth-power tie set contains two points but not their midpoint. -/
theorem nonconvex :
    equalFourth 0 0 ∧ equalFourth 2 (-1) ∧ ¬ equalFourth 1 (-1/2) := by
  norm_num [equalFourth]

end Figures
end ReasonSpace.Paper
