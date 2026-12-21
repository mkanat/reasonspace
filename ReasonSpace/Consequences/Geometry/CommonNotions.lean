module

public import ReasonSpace.Consequences.Decisions.Model

@[expose] public section

/-! Euclid's five Common Notions for lengths in the drawing supplied by T1. -/
noncomputable section
namespace ReasonSpace.Paper.Laws
variable {I : Type*} [Fintype I] (s : Laws I) {a b c d e f : I}

/-- I. The segments need not share any endpoints. -/
theorem common_equal (h : s.length a b = s.length e f) (k : s.length c d = s.length e f) :
    s.length a b = s.length c d :=
  h.trans k.symm

/-- II and III. Given equal first parts, equality of the remaining parts
and equality of the wholes imply each other. -/
theorem common_join_cancel (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (de : d ≠ e) (df : d ≠ f) (ef : e ≠ f)
    (abc : s.between a b c) (def' : s.between d e f) (h : s.length a b = s.length d e) :
    s.length b c = s.length e f ↔ s.length a c = s.length d f := by
  rw [(s.length_add_iff a b c ab ac bc).mpr abc,
    (s.length_add_iff d e f de df ef).mpr def', h]
  exact ⟨congrArg (s.length d e + ·), add_left_cancel⟩

/-- IV. The endpoint marks can include Collections. For marks already
coincident in the drawing take the identity isometry. -/
theorem common_coincidence {x y u v : W I} (g : s.model.space → s.model.space)
    (hg : Isometry g) (hx : g (mark s.point x) = mark s.point u)
    (hy : g (mark s.point y) = mark s.point v) :
    dist (mark s.point x) (mark s.point y) = dist (mark s.point u) (mark s.point v) := by
  rw [← hx, ← hy, hg.dist_eq]

/-- V. Both parts are strictly shorter than the whole. -/
theorem common_part (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (abc : s.between a b c) :
    s.length a b < s.length a c ∧ s.length b c < s.length a c := by
  rw [(s.length_add_iff a b c ab ac bc).mpr abc]
  exact ⟨lt_add_of_pos_right _ ((s.length_pos b c).mpr bc),
    lt_add_of_pos_left _ ((s.length_pos a b).mpr ab)⟩

end ReasonSpace.Paper.Laws
