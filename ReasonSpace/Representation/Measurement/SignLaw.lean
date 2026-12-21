module

public import ReasonSpace.Representation.Measurement.Signs

@[expose] public section

/-! §19. Consequences of addition of signs in an abstract derived order. -/
namespace ReasonSpace.OrderModel
variable {G R : Type*} [AddCommGroup G] [PartialOrder R] (m : OrderModel G R)
variable {x y u : G}

/-- A nonzero change ranks strictly above zero. -/
theorem positive (hu : u ≠ 0) : m.L 0 < m.L u :=
  lt_of_le_not_ge (m.least u) fun h =>
    (m.grow hu).not_ge (((m.twice u 0).mpr h).trans (by rw [add_zero]; exact m.least u))

/-- `F(-x,u) ≥ 0` exactly when `F(x,-u) ≥ 0`. -/
theorem reverse (x u : G) : m.Sign (-x) u ↔ m.Sign x (-u) := by
  rw [m.flip]
  unfold Sign
  rw [show -x-u = -(x+u) by abel,show -x+u = -(x-u) by abel,m.even,m.even]

/-- A positive sign plus a nonnegative sign is positive. -/
theorem strict_add (a : ¬m.Sign x (-u)) (b : m.Sign y u) : ¬m.Sign (x+y) (-u) := by
  intro h
  have k := m.add h ((m.reverse y (-u)).mpr (by simpa))
  rw [add_neg_cancel_right] at k
  exact a k

/-- Multiplying the first argument by a positive integer preserves the sign. -/
theorem natural (x u : G) {n : ℕ} (hn : n ≠ 0) : m.Sign (n • x) u ↔ m.Sign x u := by
  have aux (a b : G) (h : m.Sign a b) (k : ℕ) : m.Sign (k • a) b := by
    induction k with
    | zero => rw [zero_smul]; exact m.center _
    | succ k ih => rw [succ_nsmul]; exact m.add ih h
  refine ⟨?_,fun h => aux _ _ h _⟩
  intro h
  by_contra g
  have f := (m.flip x u).mpr ((m.total _ _).resolve_left g)
  cases n with
  | zero => contradiction
  | succ n =>
    rw [succ_nsmul,add_comm] at h
    exact m.strict_add (u := -u) (by simpa using g) (aux _ _ f n) (by simpa using h)

/-- Doubling the first argument preserves the sign. -/
theorem double (x u : G) : m.Sign (x+x) u ↔ m.Sign x u := by
  simpa only [two_nsmul] using m.natural x u (by decide : (2:ℕ) ≠ 0)

/-- Multiplying both changes by a positive integer preserves their comparison. -/
theorem scale (x y : G) {n : ℕ} (hn : n ≠ 0) :
    m.L (n • x) ≤ m.L (n • y) ↔ m.L x ≤ m.L y := by
  rw [← m.prefer,← nsmul_add,← nsmul_sub,m.natural _ _ hn,m.sym,m.natural _ _ hn,m.sym,m.prefer]

end ReasonSpace.OrderModel
