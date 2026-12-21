module

public import ReasonSpace.Representation.Measurement.CommonOrder
public import ReasonSpace.Representation.Drawing
public import ReasonSpace.Representation.InnerProduct.Inner

@[expose] public section

/-! The analytic part uses the recovered order on the quotient, never
an assumed order on pairs. Coordinates appear only in the output. -/
noncomputable section
namespace ReasonSpace.Paper
open Filter
universe u
variable {I : Type u} [Fintype I] {s : Laws I} {x y : W I}
namespace Base
variable (c : Base s) (o : I)
/-- The class of the change from `o` to `i`. -/
def basis (i : I) := c.proj (diff (atom_valid i) (atom_valid o))

/-- Evaluating a code of `x - y` on the basis at `o` gives `d.n` times the class of the
change from `y` to `x`. -/
theorem eval_code (a : Valid x) (b : Valid y) (d : Code (x-y)) :
    d.eval (c.basis o) = d.n • c.proj (diff a b) := by
  classical
  unfold Code.eval basis
  simp only [← map_zsmul,← map_sum,← map_nsmul]
  apply congrArg c.proj
  have mass : ∑ i, (d.z i:ℝ) = 0 := by
    simp only [d.spec,Pi.sub_apply,← Finset.mul_sum,Finset.sum_sub_distrib,a.mass,b.mass,
      sub_self,mul_zero]
  ext1
  change (shifts I).subtype _ = _
  rw [map_sum]
  funext i
  simp only [AddSubgroup.subtype_apply,AddSubgroup.coe_zsmul,AddSubgroup.coe_nsmul,
    diff_eq,Finset.sum_apply,Pi.smul_apply,← Int.cast_smul_eq_zsmul ℝ,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_eq_mul,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,
    ← Finset.sum_mul,mass,zero_mul,sub_zero]
  simp [atom_apply,d.spec,mul_sub]

/-- Every dyadic change has a code. -/
theorem hasCode (v : G I) : Nonempty (Code v.val) := by
  obtain ⟨n,h⟩ := (show ∀ᶠ n : ℕ in atTop, ∀ i, ∃ m : ℤ, (m:ℝ) = 2^n * v.val i
    from v.property.1).exists
  choose z hz using h
  exact ⟨⟨2^n,by positivity,z,by simpa using hz⟩⟩

/-- Through the basis at `o`, the extended measure of `x - y` is the recovered measure of
the change from `y` to `x`. -/
theorem measure {e : c.Q} (f : c.model.Ext e (c.basis o)) (a : Valid x) (b : Valid y) :
    f.F (x-y) = c.model.N e (c.proj (diff a b)) := by
  obtain ⟨d⟩ : Nonempty (Code (x-y)) := hasCode (diff a b)
  rw [f.read d,c.eval_code o a b d,c.model.homogeneous f.st f.he]
  exact mul_div_cancel_left₀ _ (show (d.n:ℝ) ≠ 0 from (Nat.cast_pos.mpr d.pos).ne')

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
/-- Drawing each label at the image of its atom under a linear map `g` puts each list at
its image under `g`. -/
theorem linear_mark (g : W I →ₗ[ℝ] V) (x : W I) : mark (fun i => g (atom i)) x = g x := by
  classical
  unfold mark
  simp only [← map_smul,← map_sum]
  congr 1
  funext i
  simp [Finset.sum_apply,atom_apply]

/-- The drawing realizes the derived order on differences of valid lists:
comparing two differences is comparing the distances between their marks. -/
def Encodes (p : I → V) :=
  ∀ {a b x y : W I} (ha : Valid a) (hb : Valid b) (hx : Valid x) (hy : Valid y),
    c.le (diff ha hb) (diff hx hy) ↔ dist (mark p a) (mark p b) ≤ dist (mark p x) (mark p y)

/-- The derived order of changes is realized by a drawing in a finite-dimensional
inner product space of dimension at most the number of labels minus one. -/
theorem coordinates :
    ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V),
      FiniteDimensional ℝ V ∧ Module.finrank ℝ V ≤ Fintype.card I - 1 ∧
      ∃ p : I → V, c.Encodes p := by
  classical
  by_cases z : ∀ v, c.proj v = 0
  · let V := EuclideanSpace ℝ (ULift.{u} (Fin 0))
    refine ⟨V,inferInstance,inferInstance,inferInstance,by simp [V],fun _ => 0,?_⟩
    intro a b x y ha hb hx hy
    rw [← c.rank_le,z,z]
    simp [mark]
  push Not at z
  obtain ⟨v,hv⟩ := z
  have : Nonempty I := Fintype.card_pos_iff.mp (by have := c.three; omega)
  let i := Classical.arbitrary I
  obtain ⟨f⟩ := c.model.extension c.stable hv (c.basis i)
  obtain ⟨V,group,inner,g,sur,norm⟩ :=
    inner_quotient f.F f.smul f.add f.parallelogram
  have e : g (atom i) = 0 := by
    let d : Code (atom i) := ⟨1,by decide,fun j => if i = j then 1 else 0,by intro j;simp⟩
    have t : d.eval (c.basis i) = 0 := by
      have h : diff (atom_valid i) (atom_valid i) = 0 := by ext1; simp [diff_eq]
      simp [d,Code.eval,basis,h]
    rw [← norm_eq_zero,norm,f.read d,t,c.model.N_zero hv,zero_div]
  have ne : atom i ≠ 0 := fun h => by simpa using congrFun h i
  obtain ⟨fd,dim⟩ := dimension g sur ne e
  refine ⟨V,group,inner,fd,dim,fun j => g (atom j),?_⟩
  intro a b x y ha hb hx hy
  simp only [linear_mark,dist_eq_norm,← map_sub,norm,c.measure i f ha hb,c.measure i f hx hy]
  exact (c.cmp _ hv ..).symm

end Base
end ReasonSpace.Paper
