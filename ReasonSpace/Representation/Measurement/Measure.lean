module

public import ReasonSpace.Representation.Measurement.Stability
public import Mathlib.Analysis.InnerProductSpace.Convex

@[expose] public section

/-! §22. The numerical measure of a change in units of a chosen change. -/
noncomputable section
namespace ReasonSpace.OrderModel
variable {G R : Type*} [AddCommGroup G] [PartialOrder R] (m : OrderModel G R)
variable {e x y : G}

/-- The multiples of a nonzero change rank strictly increasingly. -/
theorem ray {u : G} (hu : u ≠ 0) : StrictMono (fun k : ℕ => m.L (k • u)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [succ_nsmul]
  apply m.move hu
  by_cases h : n = 0
  · rw [h,zero_smul]; exact m.center _
  rw [m.natural _ _ h]
  unfold Sign
  rw [sub_self]
  exact m.least _

/-- The ratios `a / b` with `a` copies of the unit `e` no larger than `b` copies of `x`. -/
def cuts (e x : G) : Set ℝ :=
  {r | ∃ a b : ℕ, b ≠ 0 ∧ m.L (a • e) ≤ m.L (b • x) ∧ r = (a:ℝ)/b}

/-- The measure of `x` in units of `e`: the supremum of the cuts. -/
def N (e x : G) := sSup (m.cuts e x)

/-- Zero is always one of the cuts. -/
theorem zero_in (e x : G) : 0 ∈ m.cuts e x :=
  ⟨0,1,by decide,by rw [zero_smul];exact m.least _,by simp⟩

/-- Under Stability the cuts of a nonzero unit are bounded above. -/
theorem bounded (st : m.Stable) (he : e ≠ 0) (x : G) : BddAbove (m.cuts e x) := by
  obtain ⟨n,h⟩ := m.cofinal st he x
  refine ⟨n,?_⟩
  rintro _ ⟨a,b,hb,g,rfl⟩
  have k := g.trans ((m.scale _ _ hb).mpr h.le)
  rw [smul_smul, mul_comm b] at k
  have l : a ≤ n*b := (m.ray he).le_iff_le.mp k
  rw [div_le_iff₀ (by positivity : (0:ℝ) < b)]
  exact_mod_cast l

/-- The measure is nonnegative. -/
theorem nonneg (x : G) : 0 ≤ m.N e x :=
  Real.sSup_nonneg fun _ ⟨_,_,_,_,h⟩ => h ▸ by positivity

/-- A change ranked at or below another has no larger measure. -/
theorem monotone (st : m.Stable) (he : e ≠ 0) (h : m.L x ≤ m.L y) : m.N e x ≤ m.N e y := by
  apply csSup_le ⟨0,m.zero_in _ _⟩
  rintro _ ⟨a,b,hb,k,rfl⟩
  exact le_csSup (m.bounded st he y) ⟨a,b,hb,k.trans ((m.scale _ _ hb).mpr h),rfl⟩

/-- The zero change has measure zero in any nonzero unit. -/
theorem N_zero (he : e ≠ 0) : m.N e 0 = 0 := by
  apply le_antisymm _ (m.nonneg _)
  apply Real.sSup_nonpos
  rintro _ ⟨a,b,hb,k,rfl⟩
  rw [smul_zero] at k
  have : a = 0 := Nat.eq_zero_of_le_zero ((m.ray he).le_iff_le.mp (by simpa using k))
  simp [this]

/-- Under Stability every nonzero change has positive measure. -/
theorem N_pos (st : m.Stable) (he : e ≠ 0) (hx : x ≠ 0) : 0 < m.N e x := by
  obtain ⟨n,g⟩ := m.cofinal st hx e
  have h : n ≠ 0 := by
    rintro rfl
    rw [zero_smul] at g
    exact g.not_ge (m.least _)
  exact lt_of_lt_of_le (by positivity : (0:ℝ) < (1:ℕ)/(n:ℝ))
    (le_csSup (m.bounded st he x) ⟨1,n,h,by simpa using g.le,rfl⟩)

/-- The measure of `n • x` is `n` times the measure of `x`. -/
theorem homogeneous (st : m.Stable) (he : e ≠ 0) (n : ℕ) (x : G) :
    m.N e (n • x) = n * m.N e x := by
  by_cases h : n = 0
  · simp [h,m.N_zero he]
  have hn : (0:ℝ) < n := by positivity
  apply le_antisymm
  · apply csSup_le ⟨0,m.zero_in _ _⟩
    rintro _ ⟨a,b,hb,k,rfl⟩
    rw [smul_smul] at k
    have l : (a:ℝ)/(↑(b*n:ℕ):ℝ) ≤ m.N e x :=
      le_csSup (m.bounded st he x) ⟨_,_,mul_ne_zero hb h,k,rfl⟩
    rw [Nat.cast_mul,← div_div] at l
    rw [mul_comm,← div_le_iff₀ hn]
    exact l
  · rw [mul_comm,← le_div_iff₀ hn]
    apply csSup_le ⟨0,m.zero_in _ _⟩
    rintro _ ⟨a,b,hb,k,rfl⟩
    rw [le_div_iff₀ hn,div_mul_eq_mul_div]
    have l := (m.scale _ _ h).mpr k
    rw [smul_smul,mul_comm n,smul_smul,mul_comm n,← smul_smul b n] at l
    rw [← Nat.cast_mul]
    exact le_csSup (m.bounded st he _) ⟨_,_,hb,l,rfl⟩

/-- A strictly higher rank gives a strictly larger measure. -/
theorem strict (st : m.Stable) (he : e ≠ 0) (h : m.L x < m.L y) : m.N e x < m.N e y := by
  have hy : y ≠ 0 := by rintro rfl; exact h.not_ge (m.least _)
  have p := m.N_pos st he hy
  by_cases hx : x = 0
  · rw [hx,m.N_zero he];exact p
  obtain ⟨n,_,g⟩ := st hx h
  have k := m.monotone st he g.le
  rw [m.homogeneous st he,m.homogeneous st he,Nat.cast_add,Nat.cast_one] at k
  by_contra! a
  nlinarith [m.nonneg (e := e) x]

/-- Lemma 22: the measure compares changes exactly as their ranks do. -/
theorem compares (st : m.Stable) (he : e ≠ 0) (x y : G) :
    m.N e x ≤ m.N e y ↔ m.L x ≤ m.L y := by
  refine ⟨fun h => ?_,m.monotone st he⟩
  by_contra k
  exact (m.strict st he (m.lt_of_not_ge k)).not_ge h

/-- Reversing a change preserves its measure. -/
theorem N_neg (x : G) : m.N e (-x) = m.N e x := by
  simp only [N,cuts,smul_neg,m.even]

/-- Integer bounds `a` and `b` on `n` times the measures of `x` and `y` bound `n` times the measure
of `x+y` by `a+b`. -/
theorem triangle_bound (st : m.Stable) (he : e ≠ 0) (x y : G)
    (a b n : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hn : n ≠ 0)
    (hx : n * m.N e x ≤ a) (hy : n * m.N e y ≤ b) :
    n * m.N e (x+y) ≤ a+b := by
  have k := m.no_peak ((a*b) • (x+y)) (a • y - b • x) b a hb ha
  have p : (a*b) • (x+y) - b • (a • y - b • x) = (a+b) • b • x := by
    rw [smul_add,smul_sub,add_smul,smul_smul a b,smul_smul b a,mul_comm b a]
    abel
  have q : (a*b) • (x+y) + a • (a • y - b • x) = (a+b) • a • y := by
    rw [smul_add,smul_sub,add_smul,smul_smul a b,smul_smul b a,mul_comm b a]
    abel
  rw [p,q,← m.compares st he,← m.compares st he] at k
  simp only [m.homogeneous st he,Nat.cast_mul,Nat.cast_add] at k
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < a*b)
  have t : (0:ℝ) ≤ n := by positivity
  rcases k with k|k
  · linarith only [mul_le_mul_of_nonneg_left k t,
      mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ (a+b:ℝ)*b)]
  · linarith only [mul_le_mul_of_nonneg_left k t,
      mul_le_mul_of_nonneg_left hy (by positivity : (0:ℝ) ≤ (a+b:ℝ)*a)]

/-- The triangle inequality for the measure. -/
theorem triangle (st : m.Stable) (he : e ≠ 0) (x y : G) :
    m.N e (x+y) ≤ m.N e x + m.N e y := by
  by_contra! g
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (half_pos (sub_pos.mpr g))
  let n := k+1
  have hn : n ≠ 0 := Nat.succ_ne_zero _
  have en : (n:ℝ) = k+1 := by simp [n]
  rw [← en,div_lt_iff₀ (by positivity : (0:ℝ) < n)] at hk
  have approx (z : G) : ∃ a : ℕ, a ≠ 0 ∧ n * m.N e z ≤ a ∧ (a:ℝ) ≤ n * m.N e z + 1 := by
    let t := n * m.N e z
    have ht : 0 ≤ t := mul_nonneg (by positivity) (m.nonneg z)
    refine ⟨⌊t⌋₊+1,Nat.succ_ne_zero _,?_⟩
    rw [Nat.cast_add ⌊t⌋₊ 1,Nat.cast_one]
    exact ⟨(Nat.lt_floor_add_one t).le,add_le_add_left (Nat.floor_le ht) _⟩
  obtain ⟨a,ha,hx,ax⟩ := approx x
  obtain ⟨b,hb,hy,ay⟩ := approx y
  linarith [m.triangle_bound st he x y a b n ha hb hn hx hy]

/-- The measure of `k • x` is `|k|` times the measure of `x` for an integer `k`. -/
theorem integral (st : m.Stable) (he : e ≠ 0) (k : ℤ) (x : G) :
    m.N e (k • x) = |(k:ℝ)| * m.N e x := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa using m.homogeneous st he n x
  · rw [neg_smul,m.N_neg,Nat.cast_smul_eq_nsmul,m.homogeneous st he]
    simp

/-- The measure of an integer combination is at most the same combination of measures, with absolute
coefficients. -/
theorem sum_bound {P : Type*} [Fintype P] (st : m.Stable) (he : e ≠ 0) (p : P → G) (z : P → ℤ) :
    m.N e (∑ i, z i • p i) ≤ ∑ i, |(z i:ℝ)| * m.N e (p i) := by
  classical
  suffices ∀ s : Finset P, m.N e (∑ i ∈ s, z i • p i) ≤ ∑ i ∈ s, |(z i:ℝ)| * m.N e (p i)
    from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [m.N_zero he]
  | @insert i t h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h]
    exact (m.triangle st he _ _).trans (add_le_add (m.integral st he _ _).le ih)

/-- A nonzero change has measure one in units of itself. The ratios at most one are
admissible by strict increase along its own ray, so this needs no Stability. -/
theorem N_self (he : e ≠ 0) : m.N e e = 1 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨1,1,by decide,le_rfl,by norm_num⟩,?_⟩
  rintro _ ⟨a,b,hb,k,rfl⟩
  rw [div_le_iff₀ (by positivity : (0:ℝ) < b),one_mul]
  exact_mod_cast (m.ray he).le_iff_le.mp k

end ReasonSpace.OrderModel
