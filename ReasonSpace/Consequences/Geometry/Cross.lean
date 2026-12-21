module

public import ReasonSpace.Consequences.Decisions.Model
public import ReasonSpace.Consequences.Geometry.Square

@[expose] public section

/-! T6, §§37–40. The hypotheses of the square test are decisions from
§§12 and 14 of the main paper. The scale and angle are derived here. -/
noncomputable section
namespace ReasonSpace.Paper
open scoped RealInnerProductSpace
variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {s : Laws I} {p : I → V} {a b c d e r : I}

/-- With the midpoint at the origin, the two ends are opposite. -/
theorem RepresentsAll.neg_of_mid_zero (h : RepresentsAll p s) (o : p b = 0)
    (m : s.M (atom a) (atom b) (atom c)) : p a = -p c := by
  have k := h.mid_of m
  rw [mark_atom,mark_atom,mark_atom,o,midpoint_comm,extend_iff,smul_zero,zero_sub] at k
  exact k

/-- With A and C on either side of B, the mark of A reflects that of C through B. -/
theorem RepresentsAll.opposite_of_mid (h : RepresentsAll p s)
    (line : s.M (atom a) (atom b) (atom c)) : p a = p b - (p c - p b) := by
  have m := h.mid_of line
  rw [mark_atom,mark_atom,mark_atom,midpoint_comm,extend_iff] at m
  rw [m,two_smul]
  abel

/-- T6a. If B is the midpoint of AC and D ties A and C, then BD is perpendicular
to BC in every drawing. No decision fixes the length of BD. -/
theorem RepresentsAll.perpendicular (h : RepresentsAll p s)
    (line : s.M (atom a) (atom b) (atom c)) (tie : s.tie (atom d) (atom a) (atom c)) :
    ⟪p c - p b, p d - p b⟫ = 0 := by
  rw [real_inner_comm, ← neutral, ← h.opposite_of_mid line, add_sub_cancel]
  exact h.equal tie

/-- T6a. If B is the midpoint of AC and a label D other than B ties A and C, the
four marks span a plane in every drawing. No decision fixes the length of BD. -/
theorem RepresentsAll.plane_of_tie (h : RepresentsAll p s)
    (line : s.M (atom a) (atom b) (atom c)) (tie : s.tie (atom d) (atom a) (atom c))
    (bd : b ≠ d) : Module.finrank ℝ (vectorSpan ℝ ({p b,p a,p c,p d} : Set V)) = 2 := by
  let x := p c - p b
  let y := p d - p b
  have nx : x ≠ 0 := sub_ne_zero.mpr (h.1.ne line.ne.2.2.symm)
  have ny : y ≠ 0 := sub_ne_zero.mpr (h.1.ne bd.symm)
  have dot : ⟪x,y⟫ = 0 := h.perpendicular line tie
  let f (t : Bool) := if t then x else y
  have lin : LinearIndependent ℝ f := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i; cases i <;> simp [f,nx,ny]
    intro i j ne
    cases i <;> cases j <;> simp [f,dot] at ne ⊢
    rw [real_inner_comm,dot]
  have neg : p a - p b = -x := by rw [h.opposite_of_mid line]; unfold x; abel
  have img : Set.range f = {x,y} := by
    ext z
    constructor
    · rintro ⟨(_|_),rfl⟩ <;> simp [f]
    · rintro (rfl|rfl)
      · exact ⟨true,rfl⟩
      · exact ⟨false,rfl⟩
  have e : vectorSpan ℝ ({p b,p a,p c,p d} : Set V) = Submodule.span ℝ (Set.range f) := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert (p b) _),
      Set.image_insert_eq,Set.image_insert_eq,Set.image_insert_eq,Set.image_singleton]
    simp only [vsub_eq_sub,sub_self,neg]
    rw [img,Submodule.span_insert_zero,Submodule.span_insert_eq_span]
    exact Submodule.neg_mem _ (Submodule.subset_span (by simp [x]))
  rw [e,finrank_span_eq_card lin,Fintype.card_bool]

/-- The two ties for D in addition to the midpoint decisions for B. -/
structure Cross (s : Laws I) (a b c d : I) : Prop where
  line : s.M (atom a) (atom b) (atom c)
  radius : s.tie (atom b) (atom d) (atom a)
  bisector : s.tie (atom d) (atom a) (atom c)

namespace Cross
variable (f : Cross s a b c d)
include f

/-- The labels B, C and D are distinct. -/
theorem arms : b ≠ c ∧ b ≠ d ∧ c ≠ d :=
  ⟨f.line.ne.2.2,
   mt (congrArg atom) (s.domain f.radius.1).px,
   mt (congrArg atom) (s.domain f.bisector.1).py.symm⟩

/-- With B at the origin and BC as the unit, A is opposite C, and C and D are
orthogonal unit arms. -/
theorem coordinates :
    let q := s.atUnit b c
    RepresentsAll q s ∧ q b = 0 ∧ q a = -q c ∧
    ‖q c‖ = 1 ∧ ‖q d‖ = 1 ∧ ⟪q c,q d⟫ = 0 := by
  obtain ⟨h,o,u⟩ := s.unitDrawing f.arms.1
  have neg := h.neg_of_mid_zero o f.line
  have v := h.equal f.radius
  rw [o,dist_zero_left,dist_zero_left,neg,norm_neg,u] at v
  have t := h.equal f.bisector
  rw [neg] at t
  refine ⟨h,o,neg,u,v,?_⟩
  rw [real_inner_comm]
  simpa using (neutral (s.atUnit b c d) 0 (s.atUnit b c c)).mp (by simpa using t)

/-- The fourth corner is specified entirely by legal questions. The last
tie compares half of BR with half of CD. -/
theorem square (br : b ≠ r) (cr : c ≠ r) (dr : d ≠ r) :
    s.M (atom c) (two b r) (atom d) ↔
      s.tie (atom c) (atom r) (atom b) ∧ s.tie (atom d) (atom r) (atom b) ∧
      s.tie (two b c) (two r c) (two b d) := by
  obtain ⟨bc,bd,cd⟩ := f.arms
  obtain ⟨h,o,_,u,v,k⟩ := f.coordinates
  have j := ask_disjoint br bc bd dr.symm cd
  rw [h.square o u v k,h.tie (ask_atoms cr bc.symm br.symm),
      h.tie (ask_atoms dr bd.symm br.symm),h.tie j]
  simp only [mark_atom,two,mark_pair,mid_dist]
  rw [midpoint_comm _ (s.atUnit b c c),midpoint_comm _ (s.atUnit b c d),mid_dist,
      div_left_inj₀ (by norm_num : (2:ℝ) ≠ 0),o,dist_zero_right,dist_zero_right,u,v,
      dist_comm (s.atUnit b c c) (s.atUnit b c r),dist_comm (s.atUnit b c d) (s.atUnit b c r)]

/-- The fourth corner R is the sum of the two arms. -/
theorem corner (m : s.M (atom c) (two b r) (atom d)) :
    let q := s.atUnit b c
    q r = q c + q d := by
  obtain ⟨h,o,_,u,v,k⟩ := f.coordinates
  have g := (h.square o u v k).mp m
  rw [o] at g
  exact (square_iff u v k).mp g

/-- Extending DB to E, the corner R has squared distance five from A and from E. -/
theorem last_distances (y : s.M (atom d) (atom b) (atom e))
    (m : s.M (atom c) (two b r) (atom d)) :
    let q := s.atUnit b c
    q e = -q d ∧ dist (q r) (q a) ^ 2 = 5 ∧ dist (q r) (q e) ^ 2 = 5 := by
  obtain ⟨h,o,neg,u,v,k⟩ := f.coordinates
  have t := h.neg_of_mid_zero o y
  have z := neg_eq_iff_eq_neg.mp t.symm
  dsimp only
  rw [f.corner m,neg,z]
  exact ⟨rfl,opposite_corners u v k⟩

end Cross

/-- The paper-facing form of `RepresentsAll.flat` in the chosen model. -/
theorem Laws.flat (s : Laws I) {x y z f g : W I} (a : s.M x f y) (b : s.M x g z) :
    dist (mark s.point f) (mark s.point g) = dist (mark s.point y) (mark s.point z) / 2 :=
  s.model.represents.flat a b

/-- Paper §46. The parallelogram identity about the midpoint B, before
asking D whether it ties A and C. -/
theorem Laws.squared_distances (s : Laws I) (line : s.M (atom a) (atom b) (atom c)) (d : I) :
    s.length a d ^ 2 + s.length c d ^ 2 =
      2 * s.length a b ^ 2 + 2 * s.length b d ^ 2 := by
  have mid := (s.midpoint_iff (s.domain line.1.1) (s.domain line.2.1)).mp line
  simp only [mark_atom] at mid
  have half := mid_dist (s.point c) (s.point a) (s.point a)
  rw [midpoint_comm, ← mid, midpoint_self, dist_comm (s.point b),
    dist_comm (s.point c)] at half
  have h := median (s.point a) (s.point c) (s.point d)
  rw [← mid] at h
  unfold Laws.length
  rw [half]
  linarith

/-- T6a. If B is the midpoint of AC and D ties A and C, then AD² = AB² + BD².
No decision fixes the length of BD. -/
theorem Laws.pythagoras (s : Laws I) (line : s.M (atom a) (atom b) (atom c))
    (tie : s.tie (atom d) (atom a) (atom c)) :
    s.length a d ^ 2 = s.length a b ^ 2 + s.length b d ^ 2 := by
  have eq : s.length a d = s.length c d := by
    unfold Laws.length
    rw [dist_comm _ (s.point d), dist_comm (s.point c)]
    exact s.model.represents.equal tie
  have h := s.squared_distances line d
  rw [← eq] at h
  linarith

end ReasonSpace.Paper
