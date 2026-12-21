module

public import ReasonSpace.Consequences.Constructions.Steps

@[expose] public section

/-! §§34–35, 41. Compile the ruler and grid directly from labels and integer
instructions. Drawing coordinates occur only in the correctness proofs. -/
namespace ReasonSpace.Paper.FiniteSearch
universe u
variable {I : Type u} {D V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Every reachable target admits a bounded plan using the current
origin and the named endpoints, even if some intermediate marks coincide. -/
theorem reachable [Fintype I] [DecidableEq I] (s : Laws I) {b u : I} (bu : b ≠ u)
    (hi : D → I) {x : s.model.space} (g : Reach (s.atUnit b u ∘ hi) x) :
    ∃ r : Recipe I, Certified (s.atUnit b u) r x := by
  obtain ⟨r,rfl⟩ := g.recipe (s.unitDrawing bu).2.1 fun i => ⟨hi i,rfl⟩
  exact ⟨r,certify ..⟩

namespace Recipe
/-- Reflect the origin across the midpoint of the two inputs. -/
def add (b : I) (x y : Recipe I) : Recipe I :=
  .pair .extend (.leaf b) (.pair .bisect x y)

/-- Adding two recipes costs two more operations. -/
theorem add_size (b : I) (x y : Recipe I) :
    size (add b x y) = size x + size y + 2 := by simp [add,size]

/-- Append one binary digit. Reflection of zero gives 2q, reflection
of the negative unit gives 2q+1. The quotient recipe occurs only once. -/
def whole (b u : I) (n : ℕ) : Recipe I :=
  if n < 2 then .leaf (if n = 0 then b else u)
  else .pair .extend
    (if n % 2 = 0 then .leaf b else .pair .extend (.leaf u) (.leaf b))
    (whole b u (n / 2))
termination_by n
decreasing_by omega

/-- The recipe for the whole number `n` has at most `2 * Nat.log 2 n` operations. -/
theorem whole_size (b u : I) (n : ℕ) : size (whole b u n) ≤ 2 * Nat.log 2 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [whole]
    split
    · simp [size]
    next hn =>
      have k := ih (n / 2) (by omega)
      rw [Nat.log_div_base] at k
      have := Nat.log_pos (by decide : 1 < 2) (Nat.le_of_not_lt hn)
      split <;> simp only [size] <;> omega

/-- The recipe for the point `m / 2 ^ n` on the ruler from `b` to `u`. -/
def ruler (b u : I) (m : ℤ) : ℕ → Recipe I
  | 0 => match m with
    | .ofNat n => whole b u n
    | .negSucc n => .pair .extend (whole b u (n+1)) (.leaf b)
  | n+1 => .pair .bisect (.leaf b) (ruler b u m n)

/-- The ruler recipe for `m / 2 ^ n` has at most `2 * Nat.log 2 m.natAbs + 1 + n` operations. -/
theorem ruler_size (b u : I) (m : ℤ) (n : ℕ) :
    size (ruler b u m n) ≤ 2 * Nat.log 2 m.natAbs + 1 + n := by
  induction n with
  | zero =>
    cases m with
    | ofNat k => simpa [ruler] using (whole_size b u k).trans (Nat.le_succ _)
    | negSucc k => simpa [ruler,size] using whole_size b u (k+1)
  | succ n ih => rw [ruler,size,size]; omega

/-- The recipe for the grid point with coordinates `m i / 2 ^ n` along the listed axes, adding
one ruler through `b` per axis. -/
def lattice (b : I) (hi : D → I) (n : ℕ) (m : D → ℤ) : List D → Recipe I
  | [] => .leaf b
  | i :: rest => add b (ruler b (hi i) (m i) n) (lattice b hi n m rest)

/-- Use only bisections to materialize any finite description. -/
def materialize (t : Term I) : Recipe I := t.eval (.pair .bisect) .leaf

variable {p : I → V} {b : I} (o : p b = 0)
include o

/-- With `b` drawn at the origin, `add` reaches the sum of the two points. -/
theorem value_add (x y : Recipe I) :
    value p (add b x y) = value p x + value p y := by
  rw [add,value,target,value,o,sub_zero,value,target,midpoint_eq_smul_add,invOf_eq_inv,
    smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

/-- With `b` drawn at the origin, `whole b u n` reaches `n` times the point of `u`. -/
theorem value_whole (u : I) (n : ℕ) : value p (whole b u n) = (n:ℝ) • p u := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [whole]
    split
    next h =>
      interval_cases n <;> simp [value,o]
    next h =>
      rw [value,target,ih (n / 2) (by omega),smul_smul]
      split
      next e =>
        have k : (2:ℝ) * (n / 2 : ℕ) = n := by exact_mod_cast (show 2 * (n / 2) = n by omega)
        rw [value,o,sub_zero,k]
      next e =>
        have k : (2:ℝ) * (n / 2 : ℕ) + 1 = n := by
          exact_mod_cast (show 2 * (n / 2) + 1 = n by omega)
        rw [value,target,value,o,smul_zero,zero_sub,sub_neg_eq_add,value,← k,add_smul,one_smul]

/-- With `b` drawn at the origin, the ruler recipe reaches `m / 2 ^ n` times the point of `u`. -/
theorem value_ruler (u : I) (m : ℤ) (n : ℕ) :
    value p (ruler b u m n) = (share n * m) • p u := by
  induction n with
  | zero =>
    cases m <;> simp [ruler,value,target,value_whole o,o,share]
    module
  | succ n ih =>
    rw [ruler,value,target,value,o,ih,midpoint_eq_smul_add,invOf_eq_inv,zero_add,smul_smul,
      ← mul_assoc,share,share,pow_succ']

/-- With `b` drawn at the origin, the lattice recipe reaches the sum of its rulers. -/
theorem value_lattice (hi : D → I) (n : ℕ) (m : D → ℤ) (axes : List D) :
    value p (lattice b hi n m axes) =
      (axes.map fun i => (share n * m i) • p (hi i)).sum := by
  induction axes with
  | nil => simp [lattice,value,o]
  | cons i rest ih => rw [lattice,value_add o,value_ruler o,ih,List.map_cons,List.sum_cons]

end Recipe

variable [Fintype I] [DecidableEq I]

/-- Every finite description has a certified bisection recipe that reaches its mark. -/
theorem description_program (s : Laws I) (t : Term I) :
    Certified s.point (Recipe.materialize t) (mark s.point (weights t)) := by
  have e : mark s.point (weights t) = value s.point (Recipe.materialize t) := by
    induction t with
    | point i => exact mark_atom _ i
    | joint x y hx hy =>
      change mark s.point (pair (weights x) (weights y)) =
        midpoint ℝ (value s.point (Recipe.materialize x)) (value s.point (Recipe.materialize y))
      rw [mark_pair,hx,hy]
  rw [e]
  exact certify ..

/-- The ruler recipe is certified to reach `m / 2 ^ n` times the unit. -/
theorem ruler_program (s : Laws I) {b u : I} (bu : b ≠ u) (m : ℤ) (n : ℕ) :
    Certified (s.atUnit b u) (Recipe.ruler b u m n) ((share n * m) • s.atUnit b u u) := by
  rw [← Recipe.value_ruler (s.unitDrawing bu).2.1]
  exact certify ..

/-- Bisect CD and reflect B across that midpoint. This realizes the corner even when
the intermediate points are already occupied. -/
theorem square_program {s : Laws I} {b c d : I} (bc : b ≠ c) :
    let p := s.atUnit b c
    Certified p (Recipe.add b (.leaf c) (.leaf d)) (p c + p d) := by
  have e := Recipe.value_add (s.unitDrawing bc).2.1 (.leaf c) (.leaf d)
  have h := certify (s.atUnit b c) (Recipe.add b (.leaf c) (.leaf d))
  rw [e] at h
  exact h

variable [Fintype D] {s : Laws I} {b u : I}

/-- The lattice recipe over all axes is certified to reach its grid point. -/
theorem grid_program (bu : b ≠ u) (hi : D → I) (axes : List D)
    (nodup : axes.Nodup) (full : ∀ i, i ∈ axes) (n : ℕ) (m : D → ℤ) :
    Certified (s.atUnit b u) (Recipe.lattice b hi n m axes)
      (grid (s.atUnit b u ∘ hi) fun i => share n * m i) := by
  classical
  have e : axes.toFinset = Finset.univ := by ext i; simp [full]
  rw [grid,← e,List.sum_toFinset _ nodup]
  simp only [Function.comp_apply]
  rw [← Recipe.value_lattice (s.unitDrawing bu).2.1]
  exact certify ..

/-- The desired precision selects a single finite set of instructions.
It works in every completion of the frame decisions. -/
theorem precision_program (b u : I) (lo hi : D → I) (axes : List D)
    (nodup : axes.Nodup) (full : ∀ i, i ∈ axes) (r : D → ℝ) {ε : ℝ} (pos : 0 < ε) :
    ∃ (n : ℕ) (m : D → ℤ), ∀ s : Laws I, Frame s b u lo hi →
      ∃ x, Certified (s.atUnit b u) (Recipe.lattice b hi n m axes) x ∧
        dist (grid (s.atUnit b u ∘ hi) r) x < ε := by
  obtain ⟨n,m,k⟩ := dyadic_precision r pos
  refine ⟨n,m,fun s f => ⟨_,grid_program f.unit hi axes nodup full n m,?_⟩⟩
  rwa [← sq_lt_sq₀ dist_nonneg pos.le,grid_distance f.orthonormal]

end ReasonSpace.Paper.FiniteSearch

namespace ReasonSpace.Paper
open FiniteSearch
universe u
variable {I : Type u} [Fintype I] {D : Type*} {s : Laws I}

/-- A finite history realizes every point `m / 2 ^ n` on the ruler from `a` to `b`. -/
theorem Laws.ruler {a b : I} (ab : a ≠ b) (m : ℤ) (n : ℕ) :
    ∃ e, (s.unitDisplay ab).History e ∧ e.Has ((share n * m) • s.atUnit a b b) := by
  classical
  exact (ruler_program s ab m n).history s (s.unitDrawing ab).1

/-- A finite history realizes a label within `ε` of the grid point with real coordinates `r`. -/
theorem Frame.approximate [Fintype D] {b u : I} {lo hi : D → I} (f : Frame s b u lo hi)
    (r : D → ℝ) {ε : ℝ} (pos : 0 < ε) :
    ∃ e, (s.unitDisplay f.unit).History e ∧
      ∃ i, dist (grid (s.atUnit b u ∘ hi) r) (e.drawing i) < ε := by
  classical
  obtain ⟨n,m,k⟩ := precision_program b u lo hi Finset.univ.toList (Finset.nodup_toList _)
    (fun i => Finset.mem_toList.mpr (Finset.mem_univ i)) r pos
  obtain ⟨x,c,d⟩ := k s f
  obtain ⟨e,h,i,rfl⟩ := c.history s (s.unitDrawing f.unit).1
  exact ⟨e,h,i,d⟩

/-- A finite history realizes every grid point with coordinates `m i / 2 ^ n`. -/
theorem Frame.exact_grid [Fintype D] {b u : I} {lo hi : D → I} (f : Frame s b u lo hi)
    (n : ℕ) (m : D → ℤ) :
    ∃ e, (s.unitDisplay f.unit).History e ∧
      e.Has (grid (s.atUnit b u ∘ hi) fun i => share n * m i) := by
  classical
  exact (grid_program f.unit hi Finset.univ.toList (Finset.nodup_toList _) (by simp) n m).history s
    (s.unitDrawing f.unit).1

/-- For every integer vector `m`, a finite history has a label whose squared distances to the
two ends of each ruler `i` differ by `4 * m i`. For example, components -2, 0 and 2 realize
all three answers independently. The zero vector reuses the center. -/
theorem Frame.sign_patterns [Fintype D] {b u : I} {lo hi : D → I} (f : Frame s b u lo hi)
    (m : D → ℤ) :
    ∃ e, (s.unitDisplay f.unit).History e ∧ ∃ x : e.labels, ∀ i,
      dist (e.drawing x) (s.atUnit b u (lo i)) ^ 2 -
      dist (e.drawing x) (s.atUnit b u (hi i)) ^ 2 = 4 * (m i : ℝ) := by
  obtain ⟨e,h,x,g⟩ := f.exact_grid 0 m
  refine ⟨e,h,x,fun i => ?_⟩
  obtain ⟨q,o,_⟩ := s.unitDrawing f.unit
  rw [g,q.neg_of_mid_zero o (f.ends i)]
  simpa only [share,pow_zero,one_mul,grid,Function.comp_apply] using
    orientation f.orthonormal (fun j => (m j : ℝ)) i

end ReasonSpace.Paper
