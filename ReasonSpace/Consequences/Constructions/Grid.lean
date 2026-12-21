module

public import ReasonSpace.Consequences.Constructions.Creation

@[expose] public section

/-! §§35, 41–43. Points reached by bisection and extension, which are exactly the
equations tested in §33, grid points of a frame and their distances, dyadic
approximation, and the opposite ends and arms of three axes. -/
noncomputable section
namespace ReasonSpace.Paper
open scoped RealInnerProductSpace
variable {D V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {v : D → V}

/-- The points reachable from the origin and the unit points by midpoints and extensions. -/
inductive Reach (v : D → V) : V → Prop
  /-- The origin. -/
  | origin : Reach v 0
  /-- Each unit point. -/
  | unit (i : D) : Reach v (v i)
  /-- The midpoint of two reachable points. -/
  | mean {x y} : Reach v x → Reach v y → Reach v (midpoint ℝ x y)
  /-- The reflection of `x` through `t`. -/
  | extend {x t} : Reach v x → Reach v t → Reach v ((2:ℝ) • t - x)

/-- Reachable points are closed under doubling. -/
theorem Reach.double {x : V} (h : Reach v x) : Reach v ((2:ℝ) • x) := by
  simpa using Reach.extend .origin h

/-- Reachable points are closed under addition. -/
theorem Reach.add {x y : V} (h : Reach v x) (g : Reach v y) : Reach v (x+y) := by
  rw [← grid_add]
  exact h.double.mean g.double

/-- Every natural multiple of a unit point is reachable. -/
theorem Reach.nat (i : D) (n : ℕ) : Reach v ((n:ℝ) • v i) := by
  induction n with
  | zero => simpa using (Reach.origin (v := v))
  | succ n ih =>
    rw [Nat.cast_succ,add_smul,one_smul]
    exact ih.add (.unit i)

/-- Every dyadic multiple `m / 2 ^ n` of a unit point is reachable. -/
theorem Reach.ruler (i : D) (m : ℤ) (n : ℕ) : Reach v ((share n * m) • v i) := by
  induction n with
  | zero =>
    simp only [share,pow_zero,one_mul]
    cases m with
    | ofNat n => simpa using (Reach.nat (v := v) i n)
    | negSucc n => simpa [add_smul,add_comm] using (Reach.nat (v := v) i (n+1)).extend .origin
  | succ n ih =>
    have g := Reach.mean .origin ih
    rw [midpoint_eq_smul_add,invOf_eq_inv,zero_add,smul_smul,← mul_assoc] at g
    simpa only [share,pow_succ'] using g

/-- A nonzero vector equidistant from each `v i` and its negative lies outside their span. -/
theorem outside_span {x : V} (ne : x ≠ 0)
    (ties : ∀ i, dist x (-v i) = dist x (v i)) :
    x ∉ Submodule.span ℝ (Set.range v) := by
  intro g
  have : Submodule.span ℝ (Set.range v) ≤ (ℝ ∙ x)ᗮ := Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (by simpa using (neutral x 0 (v i)).mp (by simpa using ties i)))
  exact ne (inner_self_eq_zero.mp
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (this g)))

variable [Fintype D]
/-- The point with coordinates `r` along the vectors `v`. -/
def grid (v : D → V) (r : D → ℝ) := ∑ i, r i • v i

/-- For orthonormal vectors, squared grid distances are sums of squared coordinate differences. -/
theorem grid_distance (h : Orthonormal ℝ v) (r t : D → ℝ) :
    dist (grid v r) (grid v t) ^ 2 = ∑ i, (r i - t i)^2 := by
  rw [dist_eq_norm,grid,grid,← Finset.sum_sub_distrib]
  simp only [← sub_smul,← real_inner_self_eq_norm_sq,h.inner_sum,conj_trivial,← sq]

/-- The finite grid specification depends only on the requested real
coefficients and tolerance, independently of the drawing. -/
theorem dyadic_precision (r : D → ℝ) {ε : ℝ} (pos : 0 < ε) :
    ∃ (n : ℕ) (m : D → ℤ), (∑ i, (r i - share n * m i)^2) < ε^2 := by
  let d : ℝ := Fintype.card D
  have dn : 0 ≤ d := Nat.cast_nonneg _
  obtain ⟨n,l⟩ := exists_pow_lt_of_lt_one
    (by positivity : 0 < ε^2 / (d+1)) (by norm_num : ((2:ℝ)⁻¹)^2 < 1)
  rw [← pow_mul,mul_comm, pow_mul] at l
  have a := share_pos n
  let m (i : D) := ⌊r i / share n + 1/2⌋
  refine ⟨n,m,?_⟩
  calc
    _ ≤ ∑ _i : D, (share n / 2)^2 := by
      apply Finset.sum_le_sum
      intro i _
      have lo : (m i:ℝ) - 1/2 ≤ r i / share n := sub_le_iff_le_add.mpr (Int.floor_le _)
      have hi : r i / share n < (m i:ℝ) + 1/2 := by
        have t : r i / share n + 1/2 < (m i:ℝ) + 1 := Int.lt_floor_add_one _
        linarith
      apply sq_le_sq.mpr
      rw [abs_of_pos (half_pos a),abs_le]
      constructor <;> linarith [(le_div_iff₀ a).mp lo,(div_lt_iff₀ a).mp hi]
    _ = d * (share n / 2)^2 := by simp [d]
    _ ≤ (share n)^2 * (d+1) := by nlinarith [mul_nonneg dn (sq_nonneg (share n))]
    _ < ε^2 := (lt_div_iff₀ (by linarith : 0 < d+1)).mp l

variable {I : Type*} [Fintype I] {s : Laws I}

/-- Two pairs of opposite ends with a common center tie as alternatives.
The subject pair need not be a third axis. -/
theorem Laws.axes (s : Laws I) {a b c d e f g : I}
    (x : s.M (atom a) (atom b) (atom c)) (y : s.M (atom d) (atom b) (atom e))
    (fa : f ≠ a) (fc : f ≠ c)
    (fd : f ≠ d) (fe : f ≠ e) (ad : a ≠ d) (ae : a ≠ e) :
    s.tie (two f g) (two a c) (two d e) := by
  have ne {j k m n : I} (h : j ≠ m) (l : j ≠ n) : two j k ≠ two m n := by
    unfold two
    rw [pair_comm]
    exact two_apart h l _
  have q : Ask (two f g) (two a c) (two d e) :=
    { subject := two_valid .., first := two_valid .., second := two_valid .., px := ne fa fc,
      py := ne fd fe, xy := ne ad ae,
      reps := ⟨f,a,d,two_left_pos ..,two_left_pos ..,two_left_pos ..,fa,fd,ad⟩ }
  obtain ⟨V,gr,ip,_,_,p,h⟩ := s.representation
  rw [h.tie q]
  simp only [two,mark_pair,← h.mid_of x,
    ← h.mid_of y]

/-- §43 (paper §21). Using one arm of each axis preserves the comparison of the tips,
including strict preferences. Reversing C and D supplies the other weak bit. -/
theorem Laws.arms (s : Laws I) {b c d f : I} (fb : f ≠ b) (cb : c ≠ b) (db : d ≠ b)
    (fc : f ≠ c) (fd : f ≠ d) (cd : c ≠ d) :
    Ask (two b f) (two b c) (two b d) ∧
    (s.r (two b f) (two b c) (two b d) ↔ s.r (atom f) (atom c) (atom d)) := by
  have legal : Ask (two b f) (two b c) (two b d) :=
    { subject := two_valid .., first := two_valid .., second := two_valid ..,
      px := two_apart fb fc _, py := (two_apart db fd.symm _).symm, xy := two_apart cb cd _,
      reps := ⟨f,c,d,two_right_pos ..,two_right_pos ..,two_right_pos ..,fc,fd,cd⟩ }
  refine ⟨legal, ?_⟩
  unfold two at legal ⊢
  rw [pair_comm (atom b) (atom f), pair_comm (atom b) (atom c),
    pair_comm (atom b) (atom d)] at legal ⊢
  exact s.preservation (ask_atoms fc fd cd) legal

end ReasonSpace.Paper
