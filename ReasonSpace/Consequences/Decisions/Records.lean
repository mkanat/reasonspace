module

public import ReasonSpace.Foundations.Entries
public import ReasonSpace.Representation.Theorem
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

/-! §29. Finite records and the drawings that realize them. -/

noncomputable section
namespace ReasonSpace
open scoped Matrix MatrixOrder

/-- A positive semidefinite matrix is the Gram matrix of vectors in Euclidean space. -/
theorem vectors {P : Type*} [Fintype P] {M : Matrix P P ℝ} (h : M.PosSemidef) :
    ∃ p : P → EuclideanSpace ℝ P, M = Matrix.gram ℝ p := by
  classical
  obtain ⟨B,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  refine ⟨fun i => WithLp.toLp 2 (fun j => B j i),?_⟩
  ext i j
  simp [Matrix.star_eq_conjTranspose,Matrix.mul_apply,EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct,mul_comm]

end ReasonSpace

namespace ReasonSpace.Paper
universe u
variable {I : Type u} [Fintype I]

/-- §29. A finite record is consistent exactly when a drawing realizes it. -/
theorem consistent_iff (l : List (Entry I)) :
    (∃ t : Laws I, Fits t.r l) ↔
    ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V),
      FiniteDimensional ℝ V ∧ Module.finrank ℝ V ≤ Fintype.card I - 1 ∧
      ∃ p : I → V, Function.Injective p ∧ Fits (read p) l := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨V,g,r,d,k,p,i,e⟩ := t.representation
    exact ⟨V,g,r,d,k,p,i,by rwa [← e]⟩
  rintro ⟨V,g,r,_,_,p,i,h⟩
  exact ⟨ofDrawing p i,h⟩
end ReasonSpace.Paper
