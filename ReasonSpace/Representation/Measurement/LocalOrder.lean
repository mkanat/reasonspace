module

public import ReasonSpace.Representation.Comparison.Ranking
public import ReasonSpace.Representation.Measurement.OrderModel

@[expose] public section

/-! §19. The derived order on changes modulo the null subgroup at a full base. -/
noncomputable section
namespace ReasonSpace.Paper.Base
variable {I : Type*} [Fintype I] {s : Laws I} (c : Base s) {x y z u : G I}

/-- The changes no larger than `x` at the base, used as the rank of `x`. -/
def L (x : G I) := {y | c.le y x}
/-- Ranks are ordered by inclusion exactly as the changes compare. -/
theorem L_le (x y : G I) : c.L x ≤ c.L y ↔ c.le x y :=
  ⟨fun h => h (show x ∈ c.L x from c.refl _),fun h _ g => c.trans g h⟩

/-- Changes modulo the null changes at the base. -/
abbrev Q := G I ⧸ c.kernel
/-- The class of a change modulo the null changes. -/
abbrev proj : G I →+ c.Q := QuotientAddGroup.mk' c.kernel
/-- The rank of a class of changes, well defined since null changes do not affect comparisons. -/
def rank : c.Q → Set (G I) := Quotient.lift c.L (by
  intro a b h
  have t := (QuotientAddGroup.eq (s := c.kernel)).mp (Quotient.sound h)
  rw [add_comm,← sub_eq_add_neg] at t
  exact Set.ext (fun i => (c.congr t i).2.symm))

/-- A change has class zero exactly when it is null. -/
theorem vanishes (x : G I) : c.proj x = 0 ↔ x ∈ c.kernel := QuotientAddGroup.eq_zero_iff _

/-- The ranks of two classes compare exactly as their changes do. -/
theorem rank_le (x y : G I) : c.rank (c.proj x) ≤ c.rank (c.proj y) ↔ c.le x y := c.L_le x y

/-- `x-y ≤ x+y` exactly when the sign `F_P(x,y)` is nonnegative. -/
theorem decomp (x y : G I) : c.le (x-y) (x+y) ↔ c.Sign x y := by
  unfold le
  rw [show x-y+(x+y) = x+x by abel,show x+y-(x-y) = y+y by abel,c.double,c.sym,c.double,c.sym]

/-- Doubling both changes preserves their comparison. -/
theorem twice (x y : G I) : c.le (x+x) (y+y) ↔ c.le x y := by
  have a := c.scale (x+x) (y+y) 1
  change c.le (half _) (half _) ↔ _ at a
  rw [half_double,half_double] at a
  exact a.symm

/-- A non-null change is not at least as large as its double. -/
theorem grow (h : c.proj x ≠ 0) : ¬c.le (x+x) x := by
  intro a
  unfold le at a
  rw [show x-(x+x) = -x by abel,← c.flip] at a
  have k := c.add a (c.diag x)
  rw [show -(x+x+x)+x = -x + -x by abel,c.double] at k
  exact h ((c.vanishes _).mpr (s.sign_null c.three c.hp _ k))

/-- The sign comparison descends to equivalence classes of changes. -/
theorem sign_mk (x u : G I) :
    c.rank ((x : c.Q) - (u : c.Q)) ≤ c.rank ((x : c.Q) + (u : c.Q)) ↔ c.Sign x u :=
  (c.L_le (x-u) (x+u)).trans (c.decomp x u)

/-- Addition of nonnegative signs, carried to classes modulo null changes. -/
theorem add_sign (x y u : c.Q)
    (a : c.rank (x-u) ≤ c.rank (x+u)) (b : c.rank (y-u) ≤ c.rank (y+u)) :
    c.rank (x+y-u) ≤ c.rank (x+y+u) := by
  induction x using QuotientAddGroup.induction_on with
  | _ i =>
  induction y using QuotientAddGroup.induction_on with
  | _ j =>
  induction u using QuotientAddGroup.induction_on with
  | _ v =>
    exact (c.sign_mk (i+j) v).mpr (c.add ((c.sign_mk i v).mp a) ((c.sign_mk j v).mp b))

/-- §19. The derived order of the base on changes modulo null changes, as an `OrderModel`. -/
def model : OrderModel c.Q (Set (G I)) where
  L := c.rank
  total x y := QuotientAddGroup.induction_on x fun i => QuotientAddGroup.induction_on y fun j =>
    (c.total i j).imp (c.rank_le ..).mpr (c.rank_le ..).mpr
  least x := QuotientAddGroup.induction_on x fun i => (c.rank_le 0 i).mpr (c.least i)
  even := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | _ i =>
      change c.rank (-c.proj i) = _
      rw [← map_neg]
      exact le_antisymm ((c.rank_le (-i) i).mpr ((c.even ..).mpr (c.refl _)))
        ((c.rank_le i (-i)).mpr ((c.even ..).mp (c.refl _)))
  grow := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | _ i =>
      change c.proj i ≠ 0 → c.rank (c.proj i) < c.rank (c.proj i+c.proj i)
      rw [← map_add,lt_iff_le_not_ge,c.rank_le,c.rank_le]
      intro h
      exact ⟨(c.total ..).resolve_right (c.grow h),c.grow h⟩
  twice := by
    intro x y
    induction x using QuotientAddGroup.induction_on with
    | _ i =>
    induction y using QuotientAddGroup.induction_on with
    | _ j =>
      change c.rank (c.proj i+c.proj i) ≤ c.rank (c.proj j+c.proj j) ↔
        c.rank (c.proj i) ≤ c.rank (c.proj j)
      rw [← map_add,← map_add,c.rank_le,c.rank_le,c.twice]
  add_sign := c.add_sign _ _ _

end ReasonSpace.Paper.Base
