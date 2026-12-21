module

public import ReasonSpace.Consequences.Decisions.Certificates
public import ReasonSpace.Consequences.Geometry.Triangle

@[expose] public section

/-! A drawing obtained from T1. Choosing a witness lets later conclusions refer
to lengths and ranks without requiring a drawing from the Observer. -/
noncomputable section
namespace ReasonSpace.Paper
universe u
variable {I : Type u} [Fintype I]

/-- A finite-dimensional inner product space with a drawing of all the answers.
The bound on the dimension of the chosen space is the one from T1. It is a
property of this witness, not of every drawing. -/
structure Model (s : Laws I) where
  /-- The space holding the drawing. -/
  space : Type u
  /-- The norm on `space`. -/
  group : NormedAddCommGroup space
  /-- The inner product on `space`. -/
  inner : InnerProductSpace ℝ space
  /-- `space` is finite-dimensional. -/
  finite : FiniteDimensional ℝ space
  /-- The chosen space has dimension at most the number of labels minus one. -/
  rank : Module.finrank ℝ space ≤ Fintype.card I - 1
  /-- The drawing of the labels. -/
  point : I → space
  /-- The drawing represents all the answers of `s`. -/
  represents : RepresentsAll point s

attribute [instance] Model.group Model.inner Model.finite

/-- A drawing of the answers chosen from T1. -/
def Laws.model (s : Laws I) : Model s := Classical.choice (by
  obtain ⟨V,g,r,f,k,p,h⟩ := s.representation
  exact ⟨⟨V,g,r,f,k,p,h⟩⟩)

namespace Laws
variable (s : Laws I) {a b c d : I}
/-- The point of a label in the chosen model. -/
abbrev point := s.model.point
/-- The distance between two labels in the chosen model. -/
abbrev length (i j : I) := dist (s.point i) (s.point j)

/-- Lengths in the model are symmetric. -/
theorem length_comm (i j : I) : s.length i j = s.length j i := dist_comm ..

/-- Two labels are at positive length exactly when they are distinct. -/
theorem length_pos (i j : I) : 0 < s.length i j ↔ i ≠ j := by
  rw [length,dist_pos,s.model.represents.1.ne_iff]

/-- Lengths in the model obey the triangle inequality. -/
theorem length_triangle (i j k : I) : s.length i k ≤ s.length i j + s.length j k :=
  dist_triangle ..

/-- For three distinct labels, the lengths add along `i`, `j`, `k` exactly when `j` is
between `i` and `k`. -/
theorem length_add_iff (i j k : I) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    s.length i k = s.length i j + s.length j k ↔ s.between i j k := by
  rw [← not_iff_not,← s.model.represents.triangle ij ik jk]
  exact ⟨fun h => lt_of_le_of_ne (dist_triangle ..) h, fun h => h.ne⟩

/-- §28. Lengths in the model are symmetric, positive exactly between distinct labels and
obey the triangle inequality; for three distinct labels they add exactly at betweenness. -/
theorem distances :
    (∀ i j, s.length i j = s.length j i) ∧
    (∀ i j, 0 < s.length i j ↔ i ≠ j) ∧
    (∀ i j k, s.length i k ≤ s.length i j + s.length j k) ∧
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      (s.length i k = s.length i j + s.length j k ↔ s.between i j k)) :=
  ⟨s.length_comm,s.length_pos,s.length_triangle,s.length_add_iff⟩

/-- §28. From the Collection of `a` and `c`, comparing the Collections `bc` and `ad`
compares the lengths `ab` and `cd`. -/
theorem disjoint (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bd : b ≠ d) (cd : c ≠ d) :
    s.r (two a c) (two b c) (two a d) ↔ s.length a b ≤ s.length c d :=
  s.model.represents.disjoint ab ac ad bd cd

/-- The comparison law determines every ratio and the isometry class of
the normalized span. The other drawing is universally quantified here. -/
theorem shape (ab : a ≠ b) :
    ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (p : I → V),
      RepresentsAll p s →
      (∀ i j, s.length i j / s.length a b = dist (p i) (p j) / dist (p a) (p b)) ∧
      ∃ T : spanOf (RepresentsAll.normalized s.point a b) ≃ₗᵢ[ℝ]
          spanOf (RepresentsAll.normalized p a b),
        ∀ i, T (generator (RepresentsAll.normalized s.point a b) i) =
          generator (RepresentsAll.normalized p a b) i := by
  intro V _ _ p h
  exact ⟨s.model.represents.ratio h ab,s.model.represents.rigid h ab⟩

/-- §33. On permissible questions, the midpoint decisions hold exactly when the mark of
`t` is the midpoint of the marks of `x` and `y`. -/
theorem midpoint_iff {x t y : W I} (q : Ask t x y) (k : Ask x t (pair x y)) :
    s.M x t y ↔ mark s.point t = midpoint ℝ (mark s.point x) (mark s.point y) :=
  s.model.represents.mid q k

/-- §32. For distinct labels, `b` is between `a` and `c` exactly when its point lies
strictly inside the segment from `a` to `c`. -/
theorem betweenness (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    s.between a b c ↔ s.point b ∈ openSegment ℝ (s.point a) (s.point c) := by
  rw [s.model.represents.between ab ac bc]
  exact ⟨fun h => mem_openSegment_of_ne_left_right (s.model.represents.1.ne ab)
    (s.model.represents.1.ne bc.symm) h,fun h => openSegment_subset_segment ℝ _ _ h⟩

/-- §33. In a straight triple with `b` distinct from the ends, the point of `b` has a
unique parameter on the line through `a` and `c`. -/
theorem common_line (ac : a ≠ c) :
    ∀ b, a ≠ b → b ≠ c → s.straight a b c →
      ∃! r : ℝ, AffineMap.lineMap (s.point a) (s.point c) r = s.point b :=
  fun _ ab bc => s.model.represents.linear ab ac bc

/-- §33. A midpoint label `b` of `a` and `c` gives the same answers as subject as the
Collection of `a` and `c`. -/
theorem indistinguishable (m : s.M (atom a) (atom b) (atom c)) :
    SameAnswers s.r (atom b) (two a c) := s.model.represents.indistinguishable m

end Laws

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {s : Laws I} {p : I → V} {a b : I}

/-- Translation and choice of unit preserve the entire language. -/
theorem RepresentsAll.normalize (h : RepresentsAll p s) (ab : a ≠ b) :
    RepresentsAll (RepresentsAll.normalized p a b) s := by
  let f (x : V) := (dist (p a) (p b))⁻¹ • (x-p a)
  have pos := dist_pos.mpr (h.1.ne ab)
  have scale (x y : V) : dist (f x) (f y) = dist x y / dist (p a) (p b) := by
    rw [dist_rescale (inv_nonneg.mpr pos.le),div_eq_inv_mul]
  have affine (x : W I) (k : Valid x) : mark (f ∘ p) x = f (mark p x) := by
    simp only [mark,Function.comp_apply,f,smul_comm (x _ : ℝ) (dist (p a) (p b))⁻¹,
      ← Finset.smul_sum,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,k.mass,one_smul]
  change RepresentsAll (f ∘ p) s
  refine ⟨fun i j e => h.1 (sub_left_inj.mp (smul_right_injective V (inv_ne_zero pos.ne') e)),?_⟩
  rw [h.2]
  funext t x y
  apply propext
  unfold read Predict
  apply and_congr_right
  intro k
  rw [affine t k.subject,affine x k.first,affine y k.second,scale,scale,
    div_le_div_iff_of_pos_right pos]

/-- The chosen model translated to put `a` at the origin and scaled so that `b` is at distance one. -/
abbrev Laws.atUnit (s : Laws I) (a b : I) := RepresentsAll.normalized s.point a b

/-- The unit drawing represents all the answers, with `a` at the origin and `b` at norm one. -/
theorem Laws.unitDrawing (s : Laws I) (ab : a ≠ b) :
    RepresentsAll (s.atUnit a b) s ∧ s.atUnit a b a = 0 ∧ ‖s.atUnit a b b‖ = 1 := by
  have o : s.atUnit a b a = 0 := by simp [atUnit,RepresentsAll.normalized]
  refine ⟨s.model.represents.normalize ab,o,?_⟩
  have e := RepresentsAll.unit_dist s.point a b a b
  change dist (s.atUnit a b a) (s.atUnit a b b) = _ at e
  rw [div_self ((s.length_pos a b).mpr ab).ne',o,dist_zero_left] at e
  exact e


omit [Fintype I] in
/-- A nonzero common scale leaves the span of differences from `a` unchanged. -/
private theorem difference_span (hab : p a ≠ p b) :
    spanOf (RepresentsAll.normalized p a b) = spanOf (fun i => p i - p a) := by
  rw [spanOf_eq_span,spanOf_eq_span,show RepresentsAll.normalized p a b =
    fun i => (dist (p a) (p b))⁻¹ • (p i - p a) from rfl,Set.range_smul,
    Submodule.span_smul_eq_of_isUnit _ _ (inv_ne_zero (dist_pos.mpr hab).ne').isUnit]

omit [Fintype I] in
/-- The directions of the affine span are the span of differences from any one point `o`. -/
theorem vectorSpan_eq_spanOf {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (p : I → U) (o : I) : vectorSpan ℝ (Set.range p) = spanOf (fun i => p i - p o) := by
  rw [vectorSpan_range_eq_span_range_vsub_right ℝ p o, spanOf_eq_span]
  rfl

/-- §28. Every drawing of all the answers has the same affine dimension as the chosen model. -/
theorem Laws.dimension (s : Laws I) :
    ∀ {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (p : I → U),
      RepresentsAll p s →
      Module.finrank ℝ (vectorSpan ℝ (Set.range s.point)) =
      Module.finrank ℝ (vectorSpan ℝ (Set.range p)) := by
  intro U _ _ q k
  rcases subsingleton_or_nontrivial I with _ | _
  · rw [(vectorSpan_eq_bot_iff_subsingleton ℝ).mpr (Set.subsingleton_range _),
      (vectorSpan_eq_bot_iff_subsingleton ℝ).mpr (Set.subsingleton_range _),finrank_bot,finrank_bot]
  obtain ⟨o,b,ob⟩ := exists_pair_ne I
  obtain ⟨T,_⟩ := (s.shape ob q k).2
  rw [vectorSpan_eq_spanOf _ o,vectorSpan_eq_spanOf _ o,
    ← difference_span (s.model.represents.1.ne ob),← difference_span (k.1.ne ob)]
  exact T.toLinearEquiv.finrank_eq

/-- A tie between two labels is equality of their distances from the subject. -/
theorem RepresentsAll.equal {c d : I} (h : RepresentsAll p s)
    (t : s.tie (atom d) (atom a) (atom c)) : dist (p d) (p a) = dist (p d) (p c) := by
  simpa only [mark_atom] using h.tie_of t

end ReasonSpace.Paper
