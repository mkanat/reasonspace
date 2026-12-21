module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Order.Basic
public import Mathlib.Tactic.Abel

@[expose] public section

/-! §§19–22. Properties of the derived order from which the measurement is proved. -/
namespace ReasonSpace

/-- The order on changes derived in Paper.Base.model after removing null changes. -/
structure OrderModel (G R : Type*) [AddCommGroup G] [PartialOrder R] where
  /-- The rank of a change. Ranks of changes are comparable, though `R` need not be. -/
  L : G → R
  /-- Any two changes are comparable. -/
  total : ∀ x y, L x ≤ L y ∨ L y ≤ L x
  /-- The zero change is the smallest. -/
  least : ∀ x, L 0 ≤ L x
  /-- Reversing a change keeps its rank. -/
  even : ∀ x, L (-x) = L x
  /-- Doubling a nonzero change makes it larger. -/
  grow : ∀ {x}, x ≠ 0 → L x < L (x+x)
  /-- Doubling both changes keeps their comparison. -/
  twice : ∀ x y, L (x+x) ≤ L (y+y) ↔ L x ≤ L y
  /-- Addition of nonnegative signs (§18), carried to the quotient in §19.
  Participation has already been checked in the proof for the original lists. -/
  add_sign : ∀ {x y u}, L (x-u) ≤ L (x+u) → L (y-u) ≤ L (y+u) →
    L (x+y-u) ≤ L (x+y+u)

namespace OrderModel
variable {G R : Type*} [AddCommGroup G] [PartialOrder R] (m : OrderModel G R)

/-- A failed comparison of ranks gives the opposite strict comparison. -/
theorem lt_of_not_ge {x y : G} (h : ¬ m.L x ≤ m.L y) : m.L y < m.L x :=
  lt_of_le_not_ge ((m.total _ _).resolve_left h) h

end OrderModel
end ReasonSpace
