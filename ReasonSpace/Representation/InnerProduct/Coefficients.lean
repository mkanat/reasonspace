module

public import ReasonSpace.Representation.Measurement.Measure

@[expose] public section

/-! §24. Integer codes of rational lists and the measure read through them. -/
noncomputable section
namespace ReasonSpace
open scoped NNReal
variable {P G R : Type*} [Fintype P] [AddCommGroup G] [PartialOrder R]

/-- An integer list for a rational vector after clearing denominators. -/
structure Code (x : P → ℝ) where
  /-- The common denominator. -/
  n : ℕ
  /-- The denominator is positive. -/
  pos : 0 < n
  /-- The integer numerators. -/
  z : P → ℤ
  /-- Each numerator is `n` times the corresponding real entry. -/
  spec : ∀ i, (z i:ℝ) = n * x i

namespace Code
variable {x y : P → ℝ}
/-- The combination of the vectors `p` with the code's numerators as integer coefficients. -/
def eval (a : Code x) (p : P → G) : G := ∑ i, a.z i • p i

/-- The same list coded with its denominator multiplied by `k`. -/
def expand (a : Code x) (k : ℕ) (hk : 0 < k) : Code x where
  n := k*a.n
  pos := Nat.mul_pos hk a.pos
  z i := (k:ℤ)*a.z i
  spec i := by push_cast; rw [a.spec,mul_assoc]

theorem expand_eval (a : Code x) (k : ℕ) (hk : 0 < k) (p : P → G) :
    (a.expand k hk).eval p = k • a.eval p := by
  simp [eval,expand,Finset.smul_sum,mul_smul]

omit [Fintype P] in
/-- Two codes of one list with the same denominator have the same numerators. -/
theorem equal (a b : Code x) (h : a.n = b.n) : a.z = b.z := by
  funext i
  have e : (a.z i:ℝ) = b.z i := by rw [a.spec,b.spec,h]
  exact_mod_cast e

/-- The code of a sum, from codes with a common denominator. -/
def add (a : Code x) (b : Code y) (h : a.n = b.n) : Code (x+y) where
  n := a.n
  pos := a.pos
  z i := a.z i+b.z i
  spec i := by simp [a.spec,b.spec,h,mul_add]

/-- The code of the negated list, with the same denominator. -/
def neg (a : Code x) : Code (-x) where
  n := a.n
  pos := a.pos
  z i := -a.z i
  spec i := by simp [a.spec]

theorem add_eval (a : Code x) (b : Code y) (h : a.n = b.n) (p : P → G) :
    (a.add b h).eval p = a.eval p + b.eval p := by
  simp [eval,add,add_smul,Finset.sum_add_distrib]

theorem neg_eval (a : Code x) (p : P → G) : a.neg.eval p = -a.eval p := by
  simp [eval,neg,Finset.sum_neg_distrib]

/-- The code of an integer multiple, with the same denominator. -/
def mult (a : Code x) (k : ℤ) : Code ((k:ℝ) • x) where
  n := a.n
  pos := a.pos
  z i := k*a.z i
  spec i := by simp [a.spec]; ring

theorem mult_eval (a : Code x) (k : ℤ) (p : P → G) :
    (a.mult k).eval p = k • a.eval p := by simp [eval,mult,Finset.smul_sum,mul_smul]

/-- The lists that have a code, that is, the rational lists. -/
def pts (P : Type*) := {x : P → ℝ | Nonempty (Code x)}

/-- Rational lists are dense among real lists. -/
theorem dense : Dense (pts P) := by
  have h : DenseRange (fun x : P → ℚ => fun i => (x i:ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  apply h.mono
  rintro _ ⟨x,rfl⟩
  let n := ∏ i, (x i).den
  have hn : 0 < n := Finset.prod_pos (fun i _ => (x i).den_pos)
  have aux (i : P) : ∃ z : ℤ, (z:ℝ) = n*(x i:ℝ) := by
    obtain ⟨k,hk⟩ := (show (x i).den ∣ n from Finset.dvd_prod_of_mem
      (fun j => (x j).den) (Finset.mem_univ i))
    refine ⟨k*(x i).num,?_⟩
    rw [hk,Rat.cast_def]
    push_cast
    have := (x i).den_pos
    field_simp
  choose z hz using aux
  exact ⟨⟨n,hn,z,hz⟩⟩

omit [Fintype P] in
/-- Two rational lists have codes with a common denominator. -/
theorem common {x y : P → ℝ} (hx : x ∈ pts P) (hy : y ∈ pts P) :
    ∃ (a : Code x) (b : Code y), a.n = b.n := by
  obtain ⟨a⟩ := hx
  obtain ⟨b⟩ := hy
  exact ⟨a.expand _ b.pos,b.expand _ a.pos,Nat.mul_comm _ _⟩

end Code

namespace OrderModel
variable (m : OrderModel G R) {e : G}

/-- The measure in units of `e` of a code's combination of `p`, divided by its denominator.
It is zero on lists without a code. -/
def raw (e : G) (p : P → G) (x : P → ℝ) : ℝ := by
  classical
  exact if h : Nonempty (Code x) then
    m.N e (h.some.eval p) / h.some.n else 0

/-- `raw` does not depend on the chosen code. -/
theorem raw_eq (st : m.Stable) (he : e ≠ 0) (p : P → G) {x : P → ℝ} (a : Code x) :
    m.raw e p x = m.N e (a.eval p) / a.n := by
  unfold raw
  rw [dite_eq_left (show Nonempty (Code x) from ⟨a⟩)]
  let b := (show Nonempty (Code x) from ⟨a⟩).some
  change m.N e (b.eval p) / b.n = _
  have h : (a.expand _ b.pos).eval p = (b.expand _ a.pos).eval p := by
    unfold Code.eval
    rw [Code.equal _ (b.expand _ a.pos) (Nat.mul_comm b.n a.n)]
  rw [Code.expand_eval,Code.expand_eval] at h
  have k := congrArg (m.N e) h
  rw [m.homogeneous st he,m.homogeneous st he] at k
  rw [div_eq_div_iff (Nat.cast_pos.mpr b.pos).ne' (Nat.cast_pos.mpr a.pos).ne']
  linarith

end OrderModel
end ReasonSpace
