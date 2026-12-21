module

public import ReasonSpace.Consequences.Decisions.Comparisons
public import ReasonSpace.Consequences.Geometry.Axes

@[expose] public section

/-! §§37–40. No ambient dimension bound is needed for the two
prescriptions of the last corner to be equivalent. -/
noncomputable section
namespace ReasonSpace.Paper
open scoped RealInnerProductSpace
variable {I V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {u v r : V}

/-- With orthogonal unit vectors `u` and `v`, the square prescription determines
the corner `u + v`. -/
theorem square_iff (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (orth : ⟪u,v⟫ = 0) :
    (dist r u = 1 ∧ dist r v = 1 ∧ dist 0 r = dist u v) ↔ r = u + v := by
  have e := norm_sub_sq_real u v
  have k := norm_add_sq_real u v
  rw [hu,hv,orth] at e k
  simp only [dist_eq_norm,zero_sub,norm_neg]
  constructor
  · rintro ⟨a,b,c⟩
    have m := norm_sub_sq_real r u
    have n := norm_sub_sq_real r v
    rw [a,hu,c] at m
    rw [b,hv,c] at n
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have w := norm_sub_sq_real r (u+v)
    rw [inner_add_right,c] at w
    nlinarith [norm_nonneg (r-(u+v))]
  rintro rfl
  rw [add_sub_cancel_left,add_sub_cancel_right,hu,hv]
  exact ⟨rfl,rfl,by nlinarith [norm_nonneg (u+v),norm_nonneg (u-v)]⟩

/-- The corner `u + v` has squared distance five from `-u` and from `-v`. -/
theorem opposite_corners (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (orth : ⟪u,v⟫ = 0) :
    dist (u+v) (-u) ^ 2 = 5 ∧ dist (u+v) (-v) ^ 2 = 5 := by
  have g := norm_add_smul_sq orth 2
  have k := norm_add_smul_sq (show ⟪v,u⟫ = 0 by rw [real_inner_comm,orth]) 2
  simp only [hu,hv,two_smul] at g k
  rw [dist_eq_norm,dist_eq_norm,sub_neg_eq_add,sub_neg_eq_add,
    show u+v+u = v+(u+u) by abel,add_assoc]
  constructor <;> linarith

variable [Fintype I] {s : Laws I} {p : I → V} {b c d i : I}

/-- With B at the origin and orthogonal unit arms BC and BD, the midpoint test at
the Collection of B and R is the square prescription for R. -/
theorem RepresentsAll.square (h : RepresentsAll p s)
    (o : p b = 0) (hu : ‖p c‖ = 1) (hv : ‖p d‖ = 1) (orth : ⟪p c,p d⟫ = 0) :
    s.M (atom c) (two b i) (atom d) ↔
    dist (p i) (p c) = 1 ∧ dist (p i) (p d) = 1 ∧ dist (p b) (p i) = dist (p c) (p d) := by
  have bc : b ≠ c := by rintro rfl; simp [o] at hu
  have bd : b ≠ d := by rintro rfl; simp [o] at hv
  have cd : c ≠ d := by rintro rfl; rw [real_inner_self_eq_norm_sq,hu] at orth; norm_num at orth
  have a : Ask (two b i) (atom c) (atom d) :=
    { subject := two_valid .., first := atom_valid _, second := atom_valid _,
      px := (apart _ bc.symm (two_left_pos ..)).symm,
      py := (apart _ bd.symm (two_left_pos ..)).symm, xy := atom_inj.ne cd,
      reps := ⟨b,c,d,two_left_pos ..,pos_atom _,pos_atom _,bc,bd,cd⟩ }
  have j : Ask (atom c) (two b i) (two c d) := by
    refine { subject := atom_valid _, first := two_valid .., second := two_valid ..,
             px := a.px.symm, py := apart _ cd (two_right_pos ..), xy := ?_,
             reps := ⟨c,b,d,pos_atom _,two_left_pos ..,two_right_pos ..,bc.symm,cd,bd⟩ }
    unfold two
    rw [pair_comm (atom b)]
    exact two_apart bc bd _
  rw [h.mid a j,o,square_iff hu hv orth]
  simp only [two,mark_pair,mark_atom,o,midpoint_eq_smul_add,invOf_eq_inv,zero_add]
  exact (smul_right_injective V (by norm_num : (2:ℝ)⁻¹ ≠ 0)).eq_iff

/-- Two midpoints from a common end are half as far apart as the other ends. -/
theorem RepresentsAll.flat (h : RepresentsAll p s) {x y z f g : W I}
    (a : s.M x f y) (b : s.M x g z) :
    dist (mark p f) (mark p g) = dist (mark p y) (mark p z) / 2 := by
  rw [h.mid_of a,
    h.mid_of b,
    midpoint_comm (mark p x),midpoint_comm (mark p x),mid_dist]

/-- A tie at both ends of a segment holds at its midpoint. -/
theorem Laws.round (s : Laws I) {a b m x y : W I}
    (g : s.M a m b) (u : s.tie a x y) (v : s.tie b x y) (j : Ask m x y) :
    s.tie m x y := by
  obtain ⟨V,gr,ip,_,_,p,h⟩ := s.representation
  rw [h.tie (s.domain u.1)] at u
  rw [h.tie (s.domain v.1)] at v
  rw [h.tie j,h.mid_of g,← dist_sq_eq,
    median,median,u,v]

end ReasonSpace.Paper
