module

public import ReasonSpace.Representation.InnerProduct.Plane
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-! §26. The inner product on the quotient by null lists, and its dimension. -/
namespace ReasonSpace
universe u

/-- Quotient out every null direction. The hypotheses `sm` and `add` make `F` a seminorm,
and `par` is the parallelogram law. The result is a surjective linear map `g` onto an inner
product space with `‖g x‖ = F x`. -/
theorem inner_quotient {X : Type u} [AddCommGroup X] [Module ℝ X]
    (F : X → ℝ) (sm : ∀ x (r : ℝ), F (r • x) = |r| * F x)
    (add : ∀ x y, F (x+y) ≤ F x + F y)
    (par : ∀ x y, F (x+y)^2 + F (x-y)^2 = 2*(F x^2+F y^2)) :
    ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
      (g : X →ₗ[ℝ] V), Function.Surjective g ∧ ∀ x, ‖g x‖ = F x := by
  let : Norm X := ⟨F⟩
  let c : SeminormedSpace.Core ℝ X := ⟨nonneg_of_smul_add sm add,
      fun r x => (sm x r).trans (by rw [Real.norm_eq_abs];rfl),add⟩
  let := SeminormedAddCommGroup.ofCore c
  let : NormedSpace ℝ X := { norm_smul_le := fun r x => (c.norm_smul r x).le }
  have h (a b : SeparationQuotient X) :
      ‖a+b‖ * ‖a+b‖ + ‖a-b‖ * ‖a-b‖ = 2*(‖a‖ * ‖a‖ + ‖b‖ * ‖b‖) := by
    obtain ⟨x,rfl⟩ := SeparationQuotient.surjective_mk a
    obtain ⟨y,rfl⟩ := SeparationQuotient.surjective_mk b
    rw [← SeparationQuotient.mk_add,← SeparationQuotient.mk_sub]
    simp only [SeparationQuotient.norm_mk,← sq]
    exact par x y
  let := InnerProductSpace.ofNorm ℝ h
  exact ⟨SeparationQuotient X,inferInstance,inferInstance,
    (SeparationQuotient.mkCLM ℝ X).toLinearMap,SeparationQuotient.surjective_mk,
    fun x => SeparationQuotient.norm_mk x⟩

/-- A surjective linear image of the real lists that sends a nonzero list to zero has
finite dimension at most the number of labels minus one. -/
theorem dimension {P V : Type*} [Fintype P] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (g : (P → ℝ) →ₗ[ℝ] V) (sur : Function.Surjective g)
    {x : P → ℝ} (hx : x ≠ 0) (h : g x = 0) :
    FiniteDimensional ℝ V ∧ Module.finrank ℝ V ≤ Fintype.card P - 1 := by
  have dim := FiniteDimensional.of_surjective g sur
  have k : Nontrivial (LinearMap.ker g) := ⟨⟨⟨x,h⟩,0,fun e => hx (congrArg Subtype.val e)⟩⟩
  have pos := (Module.finrank_pos_iff (R := ℝ)).mpr k
  have e := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_pi] at e
  exact ⟨dim,by omega⟩

end ReasonSpace
