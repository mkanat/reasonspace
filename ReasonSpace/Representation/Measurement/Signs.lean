module

public import ReasonSpace.Representation.Measurement.OrderModel
public import Mathlib.Tactic.Module

@[expose] public section

/-! §19. Signs in an abstract derived order. -/
namespace ReasonSpace.OrderModel
variable {G R : Type*} [AddCommGroup G] [PartialOrder R] (m : OrderModel G R)
variable {x y u : G}

/-- The nonnegative sign in the derived order of §19. -/
def Sign (x u : G) := m.L (x-u) ≤ m.L (x+u)

/-- `F(x,-u) ≥ 0` exactly when `x+u` ranks at or below `x-u`. -/
theorem flip (x u : G) : m.Sign x (-u) ↔ m.L (x+u) ≤ m.L (x-u) := by
  simp only [Sign, neg_neg, sub_eq_add_neg]

/-- The sign is symmetric in its two arguments. -/
theorem sym (x u : G) : m.Sign x u ↔ m.Sign u x := by
  unfold Sign
  rw [← m.even (x-u), neg_sub, add_comm]

/-- A zero first argument has a nonnegative sign. -/
theorem center (u : G) : m.Sign 0 u := by simp [Sign,m.even]

/-- `a` ranks at or below `b` exactly when `F(a+b,b-a)` is nonnegative. -/
theorem prefer (a b : G) : m.Sign (a+b) (b-a) ↔ m.L a ≤ m.L b := by
  unfold Sign
  rw [show a+b-(b-a) = a+a by abel,show a+b+(b-a) = b+b by abel,m.twice]

/-- Addition of nonnegative signs. -/
theorem add (a : m.Sign x u) (b : m.Sign y u) : m.Sign (x+y) u :=
  m.add_sign a b

include m
/-- The double of a nonzero change is nonzero. -/
theorem nonzero (hu : u ≠ 0) : u+u ≠ 0 := by
  intro e
  have h := m.grow hu
  rw [e] at h
  exact h.not_ge (m.least _)

end ReasonSpace.OrderModel
