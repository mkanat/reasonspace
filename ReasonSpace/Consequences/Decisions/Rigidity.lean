module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-! §28. Families with the same inner products span isometric subspaces. -/

noncomputable section
open scoped RealInnerProductSpace
namespace ReasonSpace
variable {E V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The subspace spanned by a family, as the range of its linear combinations. -/
abbrev spanOf (v : E → V) := LinearMap.range (Finsupp.linearCombination ℝ v)

/-- `spanOf v` is the span of the range of `v`. -/
theorem spanOf_eq_span (v : E → V) : spanOf v = Submodule.span ℝ (Set.range v) := by
  rw [spanOf, Finsupp.range_linearCombination]

/-- The member `v x` of the span of `v`. -/
def generator (v : E → V) (x : E) : spanOf v :=
  ⟨v x, Finsupp.single x 1, by rw [Finsupp.linearCombination_single,one_smul]⟩

/-- Two families with the same inner products span isometric subspaces,
by an isometry matching the families. -/
theorem gram_rigid (v : E → V) (w : E → W) (h : ∀ i j, ⟪v i,v j⟫ = ⟪w i,w j⟫) :
    ∃ T : (spanOf v) ≃ₗᵢ[ℝ] (spanOf w), ∀ x, T (generator v x) = generator w x := by
  let f := Finsupp.linearCombination ℝ v
  let g := Finsupp.linearCombination ℝ w
  have gram (a b : E →₀ ℝ) : ⟪f a,f b⟫ = ⟪g a,g b⟫ := by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a c ha hc => rw [map_add,map_add,inner_add_left,inner_add_left,ha,hc]
    | single i r =>
      induction b using Finsupp.induction_linear with
      | zero => simp
      | add a c ha hc => rw [map_add,map_add,inner_add_right,inner_add_right,ha,hc]
      | single j s =>
        simp only [f,g,Finsupp.linearCombination_single,real_inner_smul_left,
            real_inner_smul_right,h]
  have eq (a : E →₀ ℝ) : ‖g a‖ = ‖f a‖ := by
    have t := gram a a
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at t
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp t).symm
  choose lift hl using (show ∀ z : f.range, ∃ a, f a = z.val from fun z => z.property)
  have uniq (a b : E →₀ ℝ) (e : f a = f b) : g a = g b := by
    rw [← sub_eq_zero,← map_sub,← norm_eq_zero,eq,map_sub,e,sub_self,norm_zero]
  let L : f.range →ₗᵢ[ℝ] g.range :=
    { toFun := fun z => g.rangeRestrict (lift z)
      map_add' := by
        intro x y
        apply Subtype.ext
        change g _ = g _ + g _
        rw [← map_add]
        exact uniq _ _ (by rw [map_add,hl,hl,hl];rfl)
      map_smul' := by
        intro a x
        apply Subtype.ext
        change g _ = a • g _
        rw [← map_smul]
        exact uniq _ _ (by rw [map_smul,hl,hl];rfl)
      norm_map' := by intro z; change ‖g _‖ = ‖z.val‖;rw [eq,hl] }
  have sur : Function.Surjective L := by
    rintro ⟨z,a,rfl⟩
    exact ⟨f.rangeRestrict a,Subtype.ext (uniq _ a (hl _))⟩
  refine ⟨LinearIsometryEquiv.ofSurjective L sur,fun x => ?_⟩
  apply Subtype.ext
  change g (lift (generator v x)) = w x
  rw [uniq _ (Finsupp.single x 1) (by rw [hl];simp [f,generator])]
  simp [g]

end ReasonSpace
