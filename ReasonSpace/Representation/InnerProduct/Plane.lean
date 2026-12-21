module

public import ReasonSpace.Representation.InnerProduct.Reflection

@[expose] public section

/-! §25. The parallelogram identity on a plane.
The seminorm may have a kernel. All arguments precede the quotient. -/
namespace ReasonSpace.OrderModel.Ext
variable {P G R : Type*} [Fintype P] [AddCommGroup G] [PartialOrder R]
variable {m : OrderModel G R} {e : G} {p : P → G} (f : m.Ext e p)
variable {x y : X P}

/-- Three equally spaced points on one level force a null direction. -/
theorem constant_line {z w : X P} (h : f.F (z+w) = f.F z) (k : f.F (z-w) = f.F z) :
    f.F w = 0 := by
  have t (n : ℕ) : f.F (z+(n:ℝ) • w) = f.F z := by
    induction n with
    | zero => simp
    | succ n ih =>
      have s := f.swap h ((n:ℝ)+1) (-(n:ℝ))
      have a : f.F (z-(n:ℝ) • w) = f.F z := (f.reflects (k.trans h.symm) _).trans ih
      rw [show ((n:ℝ)+1) • (z+w) + (-(n:ℝ)) • z = z+((n+1:ℕ):ℝ) • w by push_cast;module,
        show ((n:ℝ)+1) • z + (-(n:ℝ)) • (z+w) = z-(n:ℝ) • w by module] at s
      exact s.trans a
  by_contra hn
  have pos := (f.nonneg w).lt_of_ne (Ne.symm hn)
  obtain ⟨n,hn⟩ := exists_nat_gt (2*f.F z/f.F w)
  rw [div_lt_iff₀ pos] at hn
  have g := f.add (z+(n:ℝ) • w) (-z)
  rw [show z+(n:ℝ) • w + -z = (n:ℝ) • w by abel,f.nat,t,f.neg] at g
  linarith

/-- For `x` of measure one with `F (z-x) = F (z+x)`, the measure of `z + a•x` determines the
nonnegative coefficient `a`. -/
theorem rigid (hx : f.F x = 1) (z : X P) (hz : f.F (z-x) = f.F (z+x))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : f.F (z+a • x) = f.F (z+b • x)) : a = b := by
  by_contra ne
  have g := f.swap h (-b/(a-b)) (a/(a-b))
  have d : a-b ≠ 0 := sub_ne_zero.mpr ne
  have aux (r s : ℝ) :
      r • (z+a • x) + s • (z+b • x) = (r+s) • z + (r*a+s*b) • x := by module
  rw [aux,show -b/(a-b)+a/(a-b) = 1 by field_simp;ring,
    show -b/(a-b)*a+a/(a-b)*b = 0 by field_simp;ring,one_smul,zero_smul,add_zero,
    add_comm ((-b/(a-b)) • _),aux,show a/(a-b)+ -b/(a-b) = 1 by field_simp;ring,
    show a/(a-b)*a+ -b/(a-b)*b = a+b by field_simp;ring,one_smul] at g
  have e := f.constant_line g.symm ((f.reflects hz (a+b)).trans g.symm)
  rw [f.smul,hx,mul_one,abs_eq_zero] at e
  exact ne (by linarith)

/-- For a reflecting pair `x`, `y` of measure one, `F (a•x + b•y)^2 = a^2 + b^2`. -/
theorem unit_plane (hx : f.F x = 1) (hy : f.F y = 1) (h : f.F (x-y) = f.F (x+y))
    (a b : ℝ) : f.F (a • x + b • y) ^ 2 = a^2 + b^2 := by
  let w := a • x + b • y
  let r := f.F w
  have hr : 0 ≤ r := f.nonneg w
  have sym := f.reflects_smul h
  have ha : |a| ≤ r := by
    have k := f.add (a • x - b • y) (a • x + b • y)
    rw [sym,show a • x - b • y + (a • x + b • y) = (2*a) • x by module,
      f.smul,hx,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at k
    change 2 * |a| * 1 ≤ r+r at k
    linarith
  have e : f.F w = f.F (r • x) := by rw [f.smul,abs_of_nonneg hr,hx,mul_one]
  have k := f.swap e r (-a)
  rw [show r • w + (-a) • (r • x) = (r*b) • y by unfold w;module,
    show r • (r • x) + (-a) • w = (r^2-a^2) • x - (a*b) • y by unfold w;module,
    f.smul,hy,mul_one,sym] at k
  have j : f.F ((b^2) • x + (a*b) • y) = |r*b| := by
    rw [f.swap (hx.trans hy.symm),show (b^2) • y + (a*b) • x = b • w by unfold w;module,
      f.smul,abs_mul,abs_of_nonneg hr,mul_comm]
  have eq := f.rigid hx ((a*b) • y)
    (by rw [← neg_sub, f.neg,add_comm _ x];simpa using sym 1 (a*b))
    (a := r^2-a^2) (b := b^2)
    (by nlinarith [sq_abs a,mul_nonneg (sub_nonneg.mpr ha) (add_nonneg hr (abs_nonneg a))])
    (sq_nonneg _)
    (by rw [add_comm,add_comm _ ((b^2) • x),← k,j])
  change r^2 = _
  linarith

/-- Dividing a non-null list by its measure gives a list of measure one. -/
theorem normalize {z : X P} (h : f.F z ≠ 0) : f.F ((f.F z)⁻¹ • z) = 1 := by
  rw [f.smul,abs_of_nonneg (inv_nonneg.mpr (f.nonneg z)),inv_mul_cancel₀ h]

/-- For any reflecting pair, the squared measure of a combination is the sum of squares
weighted by the squared measures of `x` and `y`. -/
theorem orthogonal (h : f.F (x-y) = f.F (x+y)) (a b : ℝ) :
    f.F (a • x + b • y) ^ 2 = a^2 * f.F x ^ 2 + b^2 * f.F y ^ 2 := by
  by_cases hx : f.F x = 0
  · rw [add_comm,f.null (by rw [f.smul,hx,mul_zero]),f.smul,hx,mul_pow,sq_abs];ring
  by_cases hy : f.F y = 0
  · rw [f.null (by rw [f.smul,hy,mul_zero]),f.smul,hy,mul_pow,sq_abs];ring
  have k := f.unit_plane (f.normalize hx) (f.normalize hy) (f.reflects_smul h _ _)
    (a*f.F x) (b*f.F y)
  rw [smul_smul,smul_smul,mul_inv_cancel_right₀ hx,mul_inv_cancel_right₀ hy,mul_pow,mul_pow] at k
  exact k

/-- Lemma 25. The extended measure satisfies the parallelogram identity. -/
theorem parallelogram (x y : X P) :
    f.F (x+y)^2 + f.F (x-y)^2 = 2*(f.F x^2+f.F y^2) := by
  by_cases hx : f.F x = 0
  · rw [sub_eq_add_neg,add_comm x,add_comm x,f.null hx,f.null hx,f.neg,hx];ring
  by_cases hy : f.F y = 0
  · rw [sub_eq_add_neg,f.null hy,f.null (show f.F (-y) = 0 by rw [f.neg,hy]),hy];ring
  let u := (f.F x)⁻¹ • x
  let v := (f.F y)⁻¹ • y
  have h : f.F (u+v-(u-v)) = f.F (u+v+(u-v)) := by
    rw [show u+v-(u-v) = (2:ℝ) • v by module,show u+v+(u-v) = (2:ℝ) • u by module,
      f.smul v,f.smul u,f.normalize hx,f.normalize hy]
  have eq (a b : ℝ) :
      f.F (a • u + b • v)^2 + f.F (a • u - b • v)^2 =
      2*(f.F (a • u)^2 + f.F (b • v)^2) := by
    have k (i j : ℝ) := f.orthogonal h ((i+j)/2) ((i-j)/2)
    have l (i j : ℝ) :
        f.F (i • u + j • v)^2 = ((i+j)/2)^2 * f.F (u+v)^2 + ((i-j)/2)^2 * f.F (u-v)^2 := by
      rw [← k];congr 2;module
    have z := l a 0
    have w := l 0 b
    simp only [zero_smul,add_zero,zero_add] at z w
    rw [sub_eq_add_neg,← neg_smul,l,l,z,w]; ring
  have t := eq (f.F x) (f.F y)
  unfold u v at t
  rwa [smul_inv_smul₀ hx,smul_inv_smul₀ hy] at t

end ReasonSpace.OrderModel.Ext
