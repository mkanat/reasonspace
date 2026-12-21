module

public import ReasonSpace.Consequences.Constructions.Adjoin
public import ReasonSpace.Consequences.Constructions.Recipes
public import ReasonSpace.Consequences.Geometry.Cross

@[expose] public section

/-! T7. A frame records answers about existing labels, with b the center
and bu the unit. Each pair of axes needs just one bisector decision. -/
noncomputable section
namespace ReasonSpace.Paper
open scoped RealInnerProductSpace
universe u
variable {I : Type u} [Fintype I] {D : Type*}
  {s : Laws I} {b u x : I} {lo hi : D → I}

/-- The display of the model drawing of `s`. -/
abbrev Laws.display {I : Type u} [Fintype I] (s : Laws I) : Display.{u} s.model.space :=
  ⟨I,inferInstance,s,s.point,s.model.represents⟩

/-- The display drawn with `a` at the origin and `b` at distance one. -/
abbrev Laws.unitDisplay {I : Type u} [Fintype I] (s : Laws I) {a b : I} (ab : a ≠ b) :
    Display.{u} s.model.space :=
  ⟨I,inferInstance,s,s.atUnit a b,(s.unitDrawing ab).1⟩

/-- Rulers through the center `b`, each with the ends `lo i` and `hi i`. Every
positive end lies at the unit distance `bu`, and one bisector tie for each pair
of rulers makes them perpendicular. -/
structure Frame (s : Laws I) (b u : I) (lo hi : D → I) : Prop where
  /-- The center and the unit point differ. -/
  unit : b ≠ u
  /-- The center is the midpoint of the two ends of each ruler. -/
  ends : ∀ i, s.M (atom (lo i)) (atom b) (atom (hi i))
  /-- Each positive end is the unit point or lies at the unit distance from the center. -/
  radius : ∀ i, hi i = u ∨ s.tie (atom b) (atom (hi i)) (atom u)
  /-- For two distinct rulers, the positive end of one ties the two ends of the other. -/
  cross : ∀ i j, i ≠ j →
    s.tie (atom (hi i)) (atom (lo j)) (atom (hi j)) ∨
    s.tie (atom (hi j)) (atom (lo i)) (atom (hi i))

/-- A cross and a label `e` opposite `d` through `b` form a frame with two rulers. -/
theorem Cross.frame {a c d e : I} (f : Cross s a b c d)
    (y : s.M (atom d) (atom b) (atom e)) :
    Frame s b c (fun i : Bool => if i then a else e) (fun i => if i then c else d) := by
  refine ⟨f.arms.1,?_,?_,?_⟩
  · rintro (_|_)
    · exact y.symm
    exact f.line
  · rintro (_|_)
    · exact Or.inr ⟨s.trans f.radius.1 f.line.1.1
        (ask_atoms f.arms.2.1 f.arms.1 f.arms.2.2.symm),
        s.trans f.line.1.2 f.radius.2 (ask_atoms f.arms.1 f.arms.2.1 f.arms.2.2)⟩
    exact Or.inl rfl
  rintro (_|_) (_|_) ne
  · exact (ne rfl).elim
  · exact Or.inl f.bisector
  · exact Or.inr f.bisector
  exact (ne rfl).elim

namespace Frame
variable (f : Frame s b u lo hi)
include f

/-- In the unit drawing, the positive ends of the rulers are orthonormal. -/
theorem orthonormal : Orthonormal ℝ (s.atUnit b u ∘ hi) := by
  obtain ⟨h,o,e⟩ := s.unitDrawing f.unit
  let p := s.atUnit b u
  have perp (i j : D) (t : s.tie (atom (hi i)) (atom (lo j)) (atom (hi j))) :
      ⟪p (hi i),p (hi j)⟫ = 0 := by
    have g := h.equal t
    rw [h.neg_of_mid_zero o (f.ends j)] at g
    simpa using (neutral (p (hi i)) 0 (p (hi j))).mp (by simpa using g)
  constructor
  · intro i
    rcases f.radius i with r|t
    · simpa only [Function.comp_apply,r] using (show ‖s.atUnit b u u‖ = 1 from e)
    have g := h.equal t
    rw [o,dist_zero_left,dist_zero_left,e] at g
    exact g
  intro i j ne
  rcases f.cross i j ne with t|t
  · exact perp i j t
  rw [real_inner_comm]
  exact perp j i t

/-- The positive ends span a space whose dimension is the number of rulers. -/
theorem rank [Fintype D] :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (s.atUnit b u ∘ hi))) = Fintype.card D :=
  finrank_span_eq_card f.orthonormal.linearIndependent

/-- A label other than the center that ties the ends of every ruler lies outside the span of the
frame and raises its rank by one. -/
theorem new_direction [Fintype D] (ne : x ≠ b)
    (t : ∀ i, s.tie (atom x) (atom (lo i)) (atom (hi i))) :
    let p := s.atUnit b u
    p x ∉ Submodule.span ℝ (Set.range (p ∘ hi)) ∧
    Module.finrank ℝ (Submodule.span ℝ (Set.range
      (fun i : Option D => i.casesOn' (p x) (p ∘ hi)))) = Fintype.card D + 1 := by
  obtain ⟨h,o,_⟩ := s.unitDrawing f.unit
  have nz : s.atUnit b u x ≠ 0 := o ▸ h.1.ne ne
  have k (i : D) : dist (s.atUnit b u x) (-(s.atUnit b u ∘ hi) i) =
      dist (s.atUnit b u x) ((s.atUnit b u ∘ hi) i) := by
    rw [Function.comp_apply,← h.neg_of_mid_zero o (f.ends i)]
    exact h.equal (t i)
  exact ⟨outside_span nz k,increase f.orthonormal nz k⟩

/-- The sign is read even for a point outside the frame's span. -/
theorem side (i : D) (l : x ≠ lo i) (r : x ≠ hi i) :
    let p := s.atUnit b u
    (s.favors (atom x) (atom (hi i)) (atom (lo i)) ↔ 0 < ⟪p x,p (hi i)⟫) ∧
    (s.tie (atom x) (atom (lo i)) (atom (hi i)) ↔ ⟪p x,p (hi i)⟫ = 0) ∧
    (s.favors (atom x) (atom (lo i)) (atom (hi i)) ↔ ⟪p x,p (hi i)⟫ < 0) := by
  obtain ⟨h,o,_⟩ := s.unitDrawing f.unit
  have q := ask_atoms l r (f.ends i).ne.2.1
  dsimp only
  rw [h.favors q.rev,h.tie q,h.favors q,mark_atom,mark_atom,mark_atom,h.neg_of_mid_zero o (f.ends i),
      ← dist_sq_lt,← dist_sq_eq,← dist_sq_lt]
  have k := opposite (s.atUnit b u x) 0 (s.atUnit b u (hi i))
  rw [zero_sub,zero_add,sub_zero] at k
  constructor
  · constructor <;> intro <;> linarith
  constructor <;> constructor <;> intro <;> linarith

variable [Fintype D]

/-- Squared distances between grid points are sums of squared coordinate differences. -/
theorem grid_lengths (r t : D → ℝ) :
    let v := s.atUnit b u ∘ hi
    dist (grid v r) (grid v t) ^ 2 = ∑ i, (r i - t i)^2 :=
  grid_distance f.orthonormal r t

/-- The span of this frame has dimension at least three exactly when the
frame has three distinct rulers. The rank is that of the frame itself, even
when other labels lie outside its span. -/
theorem three :
    (3 ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range (s.atUnit b u ∘ hi)))) ↔
    ∃ i j k : D, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  rw [f.rank]
  exact Fintype.two_lt_card_iff

omit [Fintype D] in
/-- Any three distinct rulers of the frame supply the three participants. Using
their half-steps preserves the comparison of their endpoints. -/
theorem three_rulers {i j k : D} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Ask (two b (hi i)) (two b (hi j)) (two b (hi k)) ∧
      (s.r (two b (hi i)) (two b (hi j)) (two b (hi k)) ↔
        s.r (atom (hi i)) (atom (hi j)) (atom (hi k))) := by
  have ne (i : D) : hi i ≠ b := (f.ends i).ne.2.2.symm
  have inj : Function.Injective hi :=
    fun _ _ e => f.orthonormal.linearIndependent.injective (congrArg (s.atUnit b u) e)
  exact s.arms (ne i) (ne j) (ne k) (inj.ne ij) (inj.ne ik) (inj.ne jk)

end Frame
end ReasonSpace.Paper
