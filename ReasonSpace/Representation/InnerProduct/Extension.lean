module

public import ReasonSpace.Representation.InnerProduct.Coefficients

@[expose] public section

/-! §24. Continuous extension of the recovered measure to real lists. -/
noncomputable section
namespace ReasonSpace

/-- A function that scales by absolute values and obeys the triangle inequality is
nonnegative. -/
theorem nonneg_of_smul_add {X : Type*} [AddCommGroup X] [Module ℝ X] {F : X → ℝ}
    (sm : ∀ x (r : ℝ), F (r • x) = |r| * F x) (add : ∀ x y, F (x+y) ≤ F x + F y) (x : X) :
    0 ≤ F x := by
  have h₀ : F 0 = 0 := by simpa using sm x 0
  have hn : F (-x) = F x := by simpa using sm x (-1)
  have h := add x (-x)
  rw [add_neg_cancel,h₀,hn] at h
  linarith

namespace OrderModel
open scoped NNReal
variable {P G R : Type*} [Fintype P] [AddCommGroup G] [PartialOrder R]
variable (m : OrderModel G R) {e : G}

/-- A continuous extension of the recovered measure from rational lists. -/
structure Ext (e : G) (p : P → G) where
  /-- The order model obeys the finite form of Stability. -/
  st : m.Stable
  /-- The unit change is nonzero. -/
  he : e ≠ 0
  /-- The extended measure. -/
  F : (P → ℝ) → ℝ
  /-- The extended measure is continuous. -/
  cont : Continuous F
  /-- On a rational list the extension is the recovered measure. -/
  read : ∀ {x : P → ℝ} (a : Code x), F x = m.N e (a.eval p) / a.n

/-- The recovered measure is Lipschitz on rational lists, so it extends continuously. -/
theorem extension (st : m.Stable) (he : e ≠ 0) (p : P → G) : Nonempty (m.Ext e p) := by
  let K : ℝ≥0 := ⟨∑ i, m.N e (p i), Finset.sum_nonneg (fun i _ => m.nonneg _)⟩
  have h : LipschitzOnWith K (m.raw e p) (Code.pts P) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    obtain ⟨a,b,ab⟩ := Code.common hx hy
    rw [Real.dist_eq,m.raw_eq st he p a,m.raw_eq st he p b,← ab,← sub_div,abs_div,
      abs_of_pos (show (0:ℝ) < a.n from Nat.cast_pos.mpr a.pos),
      div_le_iff₀ (show (0:ℝ) < a.n from Nat.cast_pos.mpr a.pos)]
    have diff : |m.N e (a.eval p) - m.N e (b.eval p)| ≤ m.N e (a.eval p - b.eval p) := by
      have u := m.triangle st he (a.eval p - b.eval p) (b.eval p)
      have v := m.triangle st he (-(a.eval p - b.eval p)) (a.eval p)
      rw [sub_add_cancel] at u
      rw [m.N_neg,neg_sub,sub_add_cancel] at v
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    apply diff.trans
    unfold Code.eval
    rw [← Finset.sum_sub_distrib]
    simp only [← sub_smul]
    apply (m.sum_bound st he p (fun i => a.z i - b.z i)).trans
    change _ ≤ (∑ i, m.N e (p i)) * _ * _
    rw [Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [Int.cast_sub,a.spec,b.spec,← ab,← mul_sub,abs_mul,
        abs_of_pos (show (0:ℝ) < a.n from Nat.cast_pos.mpr a.pos)]
    have h := dist_le_pi_dist x y i
    rw [Real.dist_eq] at h
    calc
      _ ≤ (a.n * dist x y) * m.N e (p i) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (m.nonneg _)
      _ = _ := by ring
  obtain ⟨F,k,f⟩ := h.extend_real
  exact ⟨st,he,F,k.continuous,fun {x} a => (f (show x ∈ Code.pts P from ⟨a⟩)).symm.trans
    (m.raw_eq st he p a)⟩

namespace Ext
variable {m} {p : P → G} (f : m.Ext e p)
/-- Real lists indexed by `P`, the domain of the extended measure. -/
abbrev X (P : Type*) := P → ℝ

/-- The extended measure satisfies the triangle inequality. -/
theorem add (x y : X P) : f.F (x+y) ≤ f.F x + f.F y := by
  suffices ∀ z : X P × X P, f.F (z.1+z.2) ≤ f.F z.1 + f.F z.2 from this (x,y)
  intro z
  refine Dense.induction ((Code.dense (P := P)).prod (Code.dense (P := P)))
    (P := fun t => f.F (t.1+t.2) ≤ f.F t.1 + f.F t.2) ?_ ?closed z
  case closed =>
    exact isClosed_le (f.cont.comp (continuous_fst.add continuous_snd))
      ((f.cont.comp continuous_fst).add (f.cont.comp continuous_snd))
  · rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain ⟨a,b,h⟩ := Code.common hx hy
    dsimp
    rw [f.read (a.add b h),Code.add_eval,f.read a,f.read b,← h,← add_div]
    exact div_le_div_of_nonneg_right (m.triangle f.st f.he _ _) (by positivity : (0:ℝ) ≤ a.n)

/-- An integer multiple scales the extended measure by its absolute value. -/
theorem int (x : X P) (n : ℤ) : f.F ((n:ℝ) • x) = |(n:ℝ)| * f.F x := by
  refine Dense.induction (Code.dense (P := P))
    (P := fun t => f.F ((n:ℝ) • t) = |(n:ℝ)| * f.F t) ?_ ?closed x
  case closed =>
    exact isClosed_eq (f.cont.comp (show Continuous (fun y : X P => (n:ℝ) • y) by fun_prop))
      (continuous_const.mul f.cont)
  rintro x ⟨a⟩
  rw [f.read (a.mult n),Code.mult_eval,f.read a,m.integral f.st f.he,mul_div_assoc]
  rfl

/-- A natural multiple scales the extended measure by itself. -/
theorem nat (x : X P) (n : ℕ) : f.F ((n:ℝ) • x) = n * f.F x := by
  simpa using f.int x n

/-- A real multiple scales the extended measure by its absolute value. -/
theorem smul (x : X P) (r : ℝ) : f.F (r • x) = |r| * f.F x := by
  refine Rat.denseRange_cast.induction_on (p := fun a : ℝ => f.F (a • x) = |a| * f.F x) r ?_ ?_
  · exact isClosed_eq (f.cont.comp (continuous_id.smul continuous_const)) (continuous_id.abs.mul
      continuous_const)
  intro q
  apply mul_left_cancel₀ (Nat.cast_pos (α := ℝ) |>.mpr q.den_pos).ne'
  rw [← f.nat,smul_smul,Rat.cast_def,mul_div_cancel₀ _ (by positivity : (q.den:ℝ) ≠ 0),f.int,
    ← mul_assoc,abs_div,abs_of_pos (show (0:ℝ) < q.den by positivity),
    mul_div_cancel₀ _ (by positivity)]

/-- The extended measure is nonnegative. -/
theorem nonneg (x : X P) : 0 ≤ f.F x := nonneg_of_smul_add f.smul f.add x

/-- Lemma 24: two continuous extensions of the measure agree, since they agree on
the dense set of rational lists. -/
theorem F_unique (g : m.Ext e p) : f.F = g.F :=
  Continuous.ext_on Code.dense f.cont g.cont fun _ ⟨a⟩ => by rw [f.read a,g.read a]

end Ext
end OrderModel
end ReasonSpace
