module

public import ReasonSpace.Foundations.Core
public import ReasonSpace.Representation.Euclidean
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

@[expose] public section

namespace ReasonSpace
open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- If both ends of a segment are strictly closer to `x` than to `y`, so is every
point of the segment. -/
theorem segment_prefers {a b x y t : V} (h : t ∈ segment ℝ a b)
    (p : dist a x < dist a y) (q : dist b x < dist b y) : dist t x < dist t y := by
  have eq (u : V) : dist u x < dist u y ↔
      2 * ⟪u,y-x⟫ < ‖y‖ ^ 2 - ‖x‖ ^ 2 := by
    rw [← dist_sq_lt,dist_eq_norm,dist_eq_norm,norm_sub_sq_real,norm_sub_sq_real,
      inner_sub_right]
    constructor <;> intro k <;> linarith
  have lin : IsLinearMap ℝ (fun u : V => 2 * ⟪u,y-x⟫) := by
    constructor
    · intro u v; rw [inner_add_left,mul_add]
    · intro r u; rw [real_inner_smul_left,smul_eq_mul]; ring
  exact (eq _).mpr ((convex_halfSpace_lt lin _).segment_subset
    ((eq _).mp p) ((eq _).mp q) h)

/-- The two endpoints, indexed by `true` and `false`. -/
def ends (a b : V) (i : Bool) := if i then a else b

/-- §32. Bisect the interval of parameters, recording each midpoint as
a finite expression on the two endpoints. -/
private theorem bisect_term (a b : V) {l u : ℝ} (hl : 0 ≤ l) (hu : u ≤ 1) (gap : l < u) :
    ∃ w : Term Bool, ∃ s, l < s ∧ s < u ∧
      w.eval (midpoint ℝ) (ends a b) = (1-s) • a + s • b := by
  let atParam (w : Term Bool) (s : ℝ) :=
    w.eval (midpoint ℝ) (ends a b) = (1-s) • a + s • b
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr gap) (by norm_num : (1/2:ℝ) < 1)
  have aux : ∀ k : ℕ, ∀ x y r t, r ≤ l → u ≤ t → atParam x r → atParam y t →
      (1/2:ℝ)^k * (t-r) < u-l → ∃ w s, l < s ∧ s < u ∧ atParam w s := by
    intro k
    induction k with
    | zero =>
      intro x y r t hr ht _ _ e
      rw [pow_zero,one_mul] at e
      linarith
    | succ k ih =>
      intro x y r t hr ht hx hy e
      have mid : atParam (.joint x y) ((r+t)/2) := by
        unfold atParam at *
        rw [Term.eval,hx,hy,midpoint_eq_smul_add,invOf_eq_inv]
        module
      rw [pow_succ] at e
      by_cases lo : (r+t)/2 ≤ l
      · exact ih _ _ _ _ lo ht mid hy (by linarith)
      by_cases hi : u ≤ (r+t)/2
      · exact ih _ _ _ _ hr hi hx mid (by linarith)
      exact ⟨_,_,lt_of_not_ge lo,lt_of_not_ge hi,mid⟩
  exact aux n (.point true) (.point false) 0 1 hl hu
    (by simp [atParam,Term.eval,ends]) (by simp [atParam,Term.eval,ends]) (by simpa using hn)

/-- Every open set meeting the segment contains the value of some finite term on
the two endpoints, distinct from both endpoints. -/
theorem interior_term {a b : V} (ne : a ≠ b) {S : Set V} (op : IsOpen S)
    {q : V} (hs : q ∈ S) (hq : q ∈ segment ℝ a b) :
    ∃ t : Term Bool, let z := t.eval (midpoint ℝ) (ends a b)
                     z ∈ S ∧ z ∈ segment ℝ a b ∧ z ≠ a ∧ z ≠ b := by
  rw [segment_eq_image] at hq
  obtain ⟨r,hr,rfl⟩ := hq
  let g := fun s : ℝ => (1-s) • a + s • b
  have o := op.preimage (show Continuous g by unfold g;fun_prop)
  obtain ⟨ε,he,k⟩ := Metric.isOpen_iff.mp o r hs
  let l := max 0 (r-ε)
  let u := min 1 (r+ε)
  have lu : l < u := by
    unfold l u
    rw [max_lt_iff,lt_min_iff,lt_min_iff]
    obtain ⟨h,j⟩ := hr
    exact ⟨⟨by norm_num,by linarith⟩,by linarith,by linarith⟩
  obtain ⟨t,s,ls,su,ez⟩ := bisect_term a b
    (show 0 ≤ l from le_max_left ..) (show u ≤ 1 from min_le_left ..) lu
  change _ = g s at ez
  rw [max_lt_iff] at ls
  rw [lt_min_iff] at su
  refine ⟨t,?_⟩
  dsimp only
  rw [ez]
  refine ⟨k ?_,?_,?_,?_⟩
  · rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [ls.2],by linarith [su.2]⟩
  · rw [segment_eq_image]
    exact ⟨s,⟨ls.1.le,su.1.le⟩,rfl⟩
  · intro e
    have h : s • (b-a) = 0 := by rw [show s • (b-a) = g s-a by unfold g;module,e,sub_self]
    exact smul_ne_zero ls.1.ne' (sub_ne_zero.mpr ne.symm) h
  · intro e
    have h : (1-s) • (a-b) = 0 := by
      rw [show (1-s) • (a-b) = g s-b by unfold g;module,e,sub_self]
    exact smul_ne_zero (sub_pos.mpr su.1).ne' (sub_ne_zero.mpr ne) h

/-- A disagreement witness needs only a finite term on the endpoints
and one further joint consideration with T. -/
theorem outside {a b t : V} (ne : a ≠ b) (out : t ∉ segment ℝ a b) :
    ∃ w : Term Bool, let u := w.eval (midpoint ℝ) (ends a b)
                     let v := midpoint ℝ u t
                     u ≠ a ∧ u ≠ b ∧ u ≠ t ∧ v ≠ a ∧ v ≠ b ∧ v ≠ t ∧ u ≠ v ∧
                      dist a u < dist a v ∧ dist b u < dist b v ∧ dist t v < dist t u := by
  have comp : IsCompact (segment ℝ a b) := by
    rw [segment_eq_image];exact isCompact_Icc.image (by fun_prop)
  have cv := convex_segment (𝕜 := ℝ) a b
  obtain ⟨q,hq,h⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨a,left_mem_segment ℝ a b⟩ comp.isComplete cv t
  have sep := (norm_eq_iInf_iff_real_inner_le_zero cv hq).mp h
  have tq : t ≠ q := by rintro rfl; contradiction
  have pref (x : V) (hx : x ∈ segment ℝ a b) : dist x q < dist x (midpoint ℝ q t) := by
    have k := sep x hx
    rw [real_inner_comm] at k
    rw [← dist_sq_lt,dist_comm x (midpoint ℝ q t),median,dist_comm q x,
      dist_comm t x,dist_comm q t,dist_eq_norm,dist_eq_norm,dist_eq_norm]
    rw [show x-t = (x-q)-(t-q) by abel,norm_sub_sq_real (x-q) (t-q)]
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr tq))]
  let S := fun x : V => {u : V | dist x u < dist x (midpoint ℝ u t)}
  have op (x : V) : IsOpen (S x) := by
    apply isOpen_lt (by fun_prop)
    simp only [midpoint_eq_smul_add]
    fun_prop
  obtain ⟨w,hw⟩ := interior_term ne ((op a).inter (op b))
    ⟨pref a (left_mem_segment ..),pref b (right_mem_segment ..)⟩ hq
  let u := w.eval (midpoint ℝ) (ends a b)
  have ut : u ≠ t := fun e => out (e ▸ hw.2.1)
  have p : dist a u < dist a (midpoint ℝ u t) := hw.1.1
  have j : dist b u < dist b (midpoint ℝ u t) := hw.1.2
  refine ⟨w,hw.2.2.1,hw.2.2.2,ut,?_,?_,mt (midpoint_eq_right_iff ℝ).mp ut,
    Ne.symm (mt (midpoint_eq_left_iff ℝ).mp ut),p,j,?_⟩
  · intro e;rw [e,dist_self] at p;exact p.not_ge dist_nonneg
  · intro e;rw [e,dist_self] at j;exact j.not_ge dist_nonneg
  · rw [dist_comm t,dist_comm t u]
    rw [dist_mid_right]
    exact half_lt_self (dist_pos.mpr ut)

end ReasonSpace
