module

public import ReasonSpace.Consequences.Decisions.Ratios
public import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex

@[expose] public section

/-! Paper §52. Measure figures in the representation, using the same unit in
each drawing. Only the selected vertex labels belong to the Observer's input. -/
noncomputable section
namespace ReasonSpace.Paper.Magnitude
open MeasureTheory RepresentsAll
open scoped ENNReal

universe u
variable {I : Type u} {V W : Type*} [Fintype I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {s : Laws I} {a b : I} {p : I → V} {q : I → W}

/-- The d-dimensional magnitude of the convex hull of the selected labels. -/
def content (d : ℕ) (v : I → V) (S : Set I) : ℝ≥0∞ :=
  letI := borel (spanOf v)
  letI : BorelSpace (spanOf v) := ⟨rfl⟩
  μHE[d] (convexHull ℝ (generator v '' S))

/-- All drawings agree when a and b are used to fix the unit. -/
theorem normalized_content (hp : RepresentsAll p s) (hq : RepresentsAll q s)
    (ab : a ≠ b) (S : Set I) (d : ℕ) :
    content d (normalized p a b) S = content d (normalized q a b) S := by
  obtain ⟨T, ht⟩ := hp.rigid hq ab
  let := borel (spanOf (normalized p a b))
  have : BorelSpace (spanOf (normalized p a b)) := ⟨rfl⟩
  let := borel (spanOf (normalized q a b))
  have : BorelSpace (spanOf (normalized q a b)) := ⟨rfl⟩
  unfold content
  have mapHull (A : Set (spanOf (normalized p a b))) :
      T '' (convexHull ℝ A) = convexHull ℝ (T '' A) :=
    T.toLinearEquiv.toLinearMap.image_convexHull A
  rw [← T.isometry.euclideanHausdorffMeasure_image, mapHull, Set.image_image, funext ht]

/-- The laws alone give a unique measure for the selected hull in units of ab.
The representation theorem supplies the first drawing. -/
theorem existsUnique_content (s : Laws I) (ab : a ≠ b) (S : Set I) (d : ℕ) :
    ∃! m : ℝ≥0∞, ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (p : I → E), RepresentsAll p s → content d (normalized p a b) S = m := by
  obtain ⟨E, g, r, _, _, p, hp⟩ := s.representation
  refine ⟨content d (normalized p a b) S, ?_, ?_⟩
  · intro F _ _ q hq
    exact normalized_content hq hp ab S d
  · intro m hm
    exact (hm p hp).symm

omit [Fintype I] in
theorem volume_of_labels {n : ℕ} (v : I → V) (L : Fin (n + 1) → I)
    (simplex : Affine.Simplex ℝ (spanOf v) n) (he : simplex.points = generator v ∘ L) :
    (content n v (Set.range L)).toReal = simplex.volume := by
  let := borel (spanOf v)
  have : BorelSpace (spanOf v) := ⟨rfl⟩
  unfold content
  rw [← Set.range_comp, ← he, simplex.convexHull_eq_closedInterior,
    simplex.volume_eq_euclideanHausdorffMeasure_real_closedInterior, measureReal_def]

/-- Specialization to the standard Mathlib volume of a simplex. -/
theorem determined_volume (hp : RepresentsAll p s) (hq : RepresentsAll q s)
    (ab : a ≠ b) (n : ℕ) (L : Fin (n + 1) → I)
    (x : Affine.Simplex ℝ (spanOf (normalized p a b)) n)
    (y : Affine.Simplex ℝ (spanOf (normalized q a b)) n)
    (hx : x.points = generator (normalized p a b) ∘ L)
    (hy : y.points = generator (normalized q a b) ∘ L) :
    x.volume = y.volume := by
  rw [← volume_of_labels _ _ _ hx, ← volume_of_labels _ _ _ hy, normalized_content hp hq ab]

section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable (d : ℕ) {A B C D : Set X}

/-- I. Equality to a common magnitude. -/
theorem equal_of_equal (ac : μHE[d] A = μHE[d] C) (bc : μHE[d] B = μHE[d] C) :
    μHE[d] A = μHE[d] B := ac.trans bc.symm

/-- II. A shared boundary is allowed if it has zero d-dimensional measure. -/
theorem join_equal (mb : MeasurableSet B) (md : MeasurableSet D)
    (ab : AEDisjoint μHE[d] A B) (cd : AEDisjoint μHE[d] C D)
    (ac : μHE[d] A = μHE[d] C) (bd : μHE[d] B = μHE[d] D) :
    μHE[d] (A ∪ B) = μHE[d] (C ∪ D) := by
  rw [measure_union₀ mb.nullMeasurableSet ab, measure_union₀ md.nullMeasurableSet cd, ac, bd]

/-- III. The removed pieces have the same finite magnitude. -/
theorem remove_equal (ba : B ⊆ A) (dc : D ⊆ C) (mb : MeasurableSet B) (md : MeasurableSet D)
    (fin : μHE[d] B ≠ ∞) (ac : μHE[d] A = μHE[d] C) (bd : μHE[d] B = μHE[d] D) :
    μHE[d] (A \ B) = μHE[d] (C \ D) := by
  rw [measure_sdiff ba mb.nullMeasurableSet fin, measure_sdiff dc md.nullMeasurableSet
    (bd ▸ fin), ac, bd]

/-- IV. A rigid superposition preserves the magnitude. -/
theorem coincide (f : X → X) (hf : Isometry f) (h : f '' A = B) :
    μHE[d] A = μHE[d] B := by
  rw [← h, hf.euclideanHausdorffMeasure_image]

/-- V. The remainder must have positive magnitude in the dimension at issue. -/
theorem part_lt_whole (ba : B ⊆ A) (mb : MeasurableSet B) (fin : μHE[d] B ≠ ∞)
    (remains : μHE[d] (A \ B) ≠ 0) : μHE[d] B < μHE[d] A := by
  have plus := measure_add_sdiff (mb.nullMeasurableSet (μ := μHE[d])) A
  rw [Set.union_eq_self_of_subset_left ba] at plus
  exact (ENNReal.lt_add_right fin remains).trans_eq plus

/-- A shared point contributes no length. Omitting a single corner likewise
leaves a solid's volume unchanged. -/
theorem omit_point {k : ℕ} (hk : 0 < k) (x : X) :
    μHE[k] ({x} : Set X) = 0 ∧ μHE[k] (A \ {x}) = μHE[k] A := by
  have zero : μHE[k] ({x} : Set X) = 0 := by
    apply (Measure.euclideanHausdorffMeasure_zero_or_top hk {x}).resolve_right
    rw [Measure.euclideanHausdorffMeasure_zero, Measure.hausdorffMeasure_zero_singleton]
    exact ENNReal.one_ne_top
  exact ⟨zero, measure_sdiff_null' (measure_mono_null Set.inter_subset_right zero)⟩

end

variable [MeasurableSpace V] [BorelSpace V]

/-- Two squares can meet along a segment without sharing any area. -/
theorem segment_area_zero (x y : V) : μHE[2] (segment ℝ x y) = 0 := by
  apply (Measure.euclideanHausdorffMeasure_zero_or_top (show 1 < 2 by decide)
    (segment ℝ x y)).resolve_right
  rw [Measure.euclideanHausdorffMeasure_def, smul_apply]
  simp only [Nat.cast_one, hausdorffMeasure_segment, ENNReal.smul_def, smul_eq_mul]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top x y)

variable [FiniteDimensional ℝ V]

/-- A compact proper part of a convex body with interior has strictly smaller volume. -/
theorem compact_part_lt_whole {A B : Set V} (ba : B ⊂ A)
    (ca : Convex ℝ A) (inside : (interior A).Nonempty) (kb : IsCompact B) :
    μHE[Module.finrank ℝ V] B < μHE[Module.finrank ℝ V] A := by
  apply part_lt_whole _ ba.1 kb.measurableSet kb.measure_ne_top
  have h : (interior A \ B).Nonempty := by
    apply Set.not_subset.mp
    intro sub
    apply ba.2
    have contain := closure_minimal sub kb.isClosed
    rw [ca.closure_interior_eq_closure_of_nonempty_interior inside] at contain
    exact subset_closure.trans contain
  have pos := (isOpen_interior.sdiff kb.isClosed).measure_pos μHE[Module.finrank ℝ V] h
  exact (pos.trans_le (measure_mono (Set.sdiff_subset_sdiff_left interior_subset))).ne'

end ReasonSpace.Paper.Magnitude
