module

public import ReasonSpace.Representation.Theorem
public import ReasonSpace.Consequences.Decisions.Rigidity

@[expose] public section

/-! §28. Two drawings of the same answers give the same ratios and isometric
normalized spans. -/

noncomputable section
namespace ReasonSpace.Paper
open Filter
open scoped RealInnerProductSpace
variable {I : Type*} [Fintype I] {s : Laws I}
  {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] {p : I → V} {q : I → U}
  {i j a b : I} {t x y : W I}

/-- Shifting `t` by a halved multiple of the change from `b` to `a` moves its mark by that
multiple of the length `ab`. -/
theorem shifted_dist (p : I → V) (t : W I) (a b : I) (m n k : ℕ) :
    dist (mark p t) (mark p (atShift t (cut n (cut m (k • diff (atom_valid a) (atom_valid b)))))) =
      share n * (share m * k) * dist (p a) (p b) := by
  have e (v : W I) (r : ℝ) :
      mark p (t+r • v) = mark p t + r • mark p v := by
    simp only [mark_eq_linearCombination,map_add,map_smul]
  have f : mark p (atom a-atom b) = p a-p b := by
    rw [mark_eq_linearCombination,map_sub,← mark_eq_linearCombination,
      ← mark_eq_linearCombination,mark_atom,mark_atom]
  rw [atShift,cut_val,cut_val,AddSubgroup.coe_nsmul,diff_eq,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_smul,smul_smul,e,f,dist_comm,dist_eq_norm,
    add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by unfold share; positivity),
    dist_eq_norm,mul_assoc (share n)]

/-- Shifting `t` by a halved change from `j` to `i` moves its mark by that fraction of the
length `ij`, in any drawing. -/
private theorem unit_shift (p : I → V) (t : W I) (i j : I) (n : ℕ) :
    dist (mark p t)
      (mark p (atShift t (cut n (cut 0 ((1:ℕ) • diff (atom_valid i) (atom_valid j))))))
      = share n * dist (p i) (p j) := by
  simpa only [share,pow_zero,Nat.cast_one,mul_one] using shifted_dist p t i j 0 n 1

omit [Fintype I] [InnerProductSpace ℝ V] in
/-- With only two labels `a` and `b`, every length between distinct labels is `ab`. -/
private theorem two_label_dist (two : ∀ x : I, x = a ∨ x = b) (ij : i ≠ j) (p : I → V) :
    dist (p i) (p j) = dist (p a) (p b) := by
  rcases two i with h|h <;> rcases two j with k|k <;> simp_all [dist_comm]

namespace RepresentsAll
/-- With at least three labels, a ratio of lengths in one drawing of the answers never
exceeds the same ratio in another. -/
theorem gap (hp : RepresentsAll p s) (hq : RepresentsAll q s) (N : 3 ≤ Fintype.card I)
    (ab : a ≠ b) :
    dist (p i) (p j) / dist (p a) (p b) ≤ dist (q i) (q j) / dist (q a) (q b) := by
  by_contra! h
  obtain ⟨m,k,l,r⟩ := dyadic_between (div_nonneg dist_nonneg dist_nonneg) h
  rw [div_lt_iff₀ (dist_pos.mpr (hq.1.ne ab))] at l
  rw [lt_div_iff₀ (dist_pos.mpr (hp.1.ne ab))] at r
  let _ : Nonempty I := ⟨i⟩
  obtain ⟨u,g⟩ := exists_full (I := I)
  let v := cut 0 ((1:ℕ) • diff (atom_valid i) (atom_valid j))
  let w := cut m (k • diff (atom_valid a) (atom_valid b))
  obtain ⟨n,c,d⟩ := ((g.shift v).and (g.shift w)).exists
  let X := atShift u (cut n v)
  let Y := atShift u (cut n w)
  have pos := share_pos n
  have e : dist (mark p u) (mark p Y) < dist (mark p u) (mark p X) := by
    rw [show dist (mark p u) (mark p X) = _ from unit_shift p u i j n,
      show dist (mark p u) (mark p Y) = _ from shifted_dist p u a b m n k,mul_assoc]
    exact mul_lt_mul_of_pos_left r pos
  have f : dist (mark q u) (mark q X) < dist (mark q u) (mark q Y) := by
    rw [show dist (mark q u) (mark q X) = _ from unit_shift q u i j n,
      show dist (mark q u) (mark q Y) = _ from shifted_dist q u a b m n k,mul_assoc]
    exact mul_lt_mul_of_pos_left l pos
  have ux : u ≠ X := fun z => dist_pos.mp (dist_nonneg.trans_lt e) (congrArg _ z)
  have uy : u ≠ Y := fun z => dist_pos.mp (dist_nonneg.trans_lt f) (congrArg _ z)
  have xy : X ≠ Y := by intro z;rw [z] at e;exact lt_irrefl _ e
  have ask := g.ask N c.toValid d.toValid ux uy xy
  exact e.not_ge ((hp.weak ask).mp ((hq.weak ask).mpr f.le))

/-- §28. Two representations of the very same permitted answers give
the same ratios, including when the universe has only two Entities. -/
theorem ratio (hp : RepresentsAll p s) (hq : RepresentsAll q s)
    (ab : a ≠ b) (i j : I) :
    dist (p i) (p j) / dist (p a) (p b) = dist (q i) (q j) / dist (q a) (q b) := by
  by_cases ij : i = j
  · simp [ij]
  by_cases N : 3 ≤ Fintype.card I
  · exact le_antisymm (hp.gap hq N ab) (hq.gap hp N ab)
  have two (x : I) : x = a ∨ x = b := or_iff_not_imp_left.mpr fun d =>
    of_not_not fun e => N (ask_atoms d e ab).three
  rw [two_label_dist two ij,two_label_dist two ij,div_self (dist_pos.mpr (hp.1.ne ab)).ne',
    div_self (dist_pos.mpr (hq.1.ne ab)).ne']

/-- The drawing translated to put `a` at the origin and scaled by the distance from `a` to `b`. -/
def normalized (p : I → V) (a b i : I) := (dist (p a) (p b))⁻¹ • (p i-p a)

omit [Fintype I] in
/-- Translating by o and scaling by c ≥ 0 scales every distance by c. -/
theorem dist_rescale {c : ℝ} (hc : 0 ≤ c) (o x y : V) :
    dist (c • (x - o)) (c • (y - o)) = c * dist x y := by
  rw [dist_smul₀,dist_sub_right,Real.norm_of_nonneg hc]

omit [Fintype I] in
/-- Distances in the normalized drawing are ratios to the length `ab`. -/
theorem unit_dist (p : I → V) (a b i j : I) : dist (normalized p a b i) (normalized p a b j) =
    dist (p i) (p j) / dist (p a) (p b) := by
  rw [normalized,normalized,dist_rescale (inv_nonneg.mpr dist_nonneg),div_eq_inv_mul]

/-- §28. Two drawings of the same answers have normalized spans related by an isometry
that matches the labels. -/
theorem rigid (hp : RepresentsAll p s) (hq : RepresentsAll q s) (ab : a ≠ b) :
    ∃ T : (spanOf (normalized p a b)) ≃ₗᵢ[ℝ] (spanOf (normalized q a b)),
      ∀ i, T (generator (normalized p a b) i) = generator (normalized q a b) i := by
  apply gram_rigid
  have d (i j : I) : dist (normalized p a b i) (normalized p a b j) =
      dist (normalized q a b i) (normalized q a b j) := by
    rw [unit_dist,unit_dist,hp.ratio hq ab]
  have n (i : I) : ‖normalized p a b i‖ = ‖normalized q a b i‖ := by
    simpa [normalized] using d i a
  intro i j
  have k := congrArg (fun x : ℝ => x^2) (d i j)
  simp only [dist_eq_norm,norm_sub_sq_real,n] at k
  linarith
end RepresentsAll
end ReasonSpace.Paper
