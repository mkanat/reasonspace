module

public import ReasonSpace.Representation.Measurement.LocalOrder
public import ReasonSpace.Representation.Measurement.Measure

@[expose] public section

/-! §§20 and 22. Stability and the numerical measure at one full base. -/
noncomputable section
namespace ReasonSpace.Paper
variable {I : Type*} [Fintype I] {s : Laws I} {p : W I} {x y : G I}

/-- Room on both sides of the subject makes the subject full. -/
theorem Room.full (h : Room p x) : Full p := by
  have f := h.pos.left h.neg.toValid
  rwa [pair_atShift_neg] at f

/-- If `x` has room at `p`, so does `x - cut k x`. -/
theorem Room.mix (h : Room p x) (k : ℕ) : Room p (x - cut k x) := by
  constructor
  · rw [← mix_atShift];exact h.full.mixed h.pos.toValid k
  · rw [show -(x-cut k x) = -x - cut k (-x) by rw [cut_neg];abel,← mix_atShift]
    exact h.full.mixed h.neg.toValid k

namespace Base
variable (c : Base s)

/-- Stability for changes at the base: if non-null `x` ranks below `y`, then `(m+1) • x` ranks below
`m • y` for some positive `m`. -/
theorem stable_raw (hx : c.proj x ≠ 0) (ne : ¬ c.le y x) :
    ∃ m : ℕ, 0 < m ∧ ¬ c.le (m • y) ((m+1) • x) := by
  have a : x ≠ 0 := fun e => hx (by rw [e,map_zero])
  have b : y ≠ 0 := fun e => ne (by rw [e];exact c.least _)
  have xy : x ≠ y := fun e => ne (by rw [e];exact c.refl _)
  obtain ⟨n,l,r⟩ := ((c.hp.room x).and (c.hp.room y)).exists
  have h := c.question l r (cut_ne n a) (cut_ne n b) ((cut_inj n).ne xy)
  rw [← c.scale y x n,c.le_iff r l (cut_ne n b) (cut_ne n a) ((cut_inj n).ne xy.symm)] at ne
  obtain ⟨k,hk,d,g⟩ := s.stable h ne
  rw [mix_atShift] at d g
  have nz : cut n y-cut k (cut n y) ≠ 0 := fun e => d.py (by rw [e,atShift_zero])
  have eq : cut n x ≠ cut n y-cut k (cut n y) := fun e => d.xy (by rw [e])
  rw [← c.le_iff (r.mix _) l nz (cut_ne n a) eq.symm] at g
  have two : 1 < (2:ℕ)^k := one_lt_pow₀ (by decide) hk.ne'
  refine ⟨2^k-1,by omega,?_⟩
  rw [Nat.sub_add_cancel two.le,← c.scale _ _ n,cut_nat,cut_nat,← c.scale _ _ k,
    cut_nat,cut_nat,cut_double]
  have id : (2^k-1:ℕ) • cut k (cut n y) = cut n y-cut k (cut n y) := by
    apply eq_sub_iff_add_eq.mpr
    rw [← succ_nsmul,Nat.sub_add_cancel two.le,cut_double]
  rwa [id]

/-- The derived order of the base satisfies `OrderModel.Stable`. -/
theorem stable : c.model.Stable := by
  intro x y
  induction x using QuotientAddGroup.induction_on with
  | _ i =>
  induction y using QuotientAddGroup.induction_on with
  | _ j =>
    change c.proj i ≠ 0 → c.rank (c.proj i) < c.rank (c.proj j) → _
    intro h k
    obtain ⟨n,hn,g⟩ := c.stable_raw h (mt (c.rank_le j i).mpr k.not_ge)
    refine ⟨n,hn,?_⟩
    change c.rank ((n+1) • c.proj i) < c.rank (n • c.proj j)
    rw [← map_nsmul,← map_nsmul,lt_iff_le_not_ge,c.rank_le,c.rank_le]
    exact ⟨(c.total ..).resolve_right g,g⟩

/-- Measured in a non-null unit `e`, changes compare as they do at the base. -/
theorem cmp (e : G I) (h : c.proj e ≠ 0) (x y : G I) :
    c.model.N (c.proj e) (c.proj x) ≤ c.model.N (c.proj e) (c.proj y) ↔ c.le x y :=
  (c.model.compares c.stable h ..).trans (c.rank_le x y)

/-- The measure of `x` in units of `e`, through the quotient. -/
def size (e x : G I) := c.model.N (c.proj e) (c.proj x)

/-- `size` is multiplied by `k` when the change is multiplied by `k`. -/
theorem size_scale (e : G I) (h : c.proj e ≠ 0) (x : G I) (k : ℕ) :
    c.size e (k • x) = k * c.size e x := by
  rw [size,size,map_nsmul,c.model.homogeneous c.stable h]

/-- Halving a change `k` times multiplies its `size` by `2^-k`. -/
theorem size_cut (e : G I) (h : c.proj e ≠ 0) (x : G I) (k : ℕ) :
    c.size e (cut k x) = share k * c.size e x := by
  have g := c.size_scale e h (cut k x) (2^k)
  rw [cut_double] at g
  push_cast at g
  rw [g,share,inv_pow,inv_mul_cancel_left₀ (by positivity)]

/-- A non-null change has size one in units of itself. -/
theorem unit (h : c.proj x ≠ 0) : c.size x x = 1 := c.model.N_self h

/-- `size` is nonnegative. -/
theorem nonneg (e x : G I) : 0 ≤ c.size e x :=
  c.model.nonneg _

end Base
end ReasonSpace.Paper
