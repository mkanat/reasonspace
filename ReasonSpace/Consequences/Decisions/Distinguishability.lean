module

public import ReasonSpace.Representation.Theorem

@[expose] public section

/-! §28. Recover substitution in the alternative roles from answers as subjects. -/
noncomputable section
namespace ReasonSpace.Paper
universe u
variable {I : Type u} {V : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {s : Laws I} {p : I → V} {a b : W I}

/-- Use a full list strictly inside half the distance. The strict lower
bound keeps this alternative distinct even from a full subject. -/
private theorem close_offer (p : I → V) [Nonempty I] (ha : Valid a) (hb : Valid b)
    (ne : mark p a ≠ mark p b) :
    ∃ x, Full x ∧ 0 < dist (mark p a) (mark p x) ∧
      dist (mark p a) (mark p x) < dist (mark p a) (mark p b) / 2 := by
  obtain ⟨t,ht⟩ := exists_full (I := I)
  have e : dist (mark p a) (mark p (pair a b)) = dist (mark p a) (mark p b) / 2 := by
    rw [mark_pair, dist_left_mid]
  rw [← e]
  exact between_full ht ha (ha.pairing hb) p le_rfl (e.symm ▸ half_pos (dist_pos.mpr ne))

/-- §28.1. With at least three labels, two valid lists give the same answers as
subjects exactly when their marks coincide. -/
theorem RepresentsAll.sameAnswers_iff (h : RepresentsAll p s) (N : 3 ≤ Fintype.card I)
    (ha : Valid a) (hb : Valid b) :
    SameAnswers s.r a b ↔ mark p a = mark p b := by
  rw [h.2]
  refine ⟨fun same => ?_,sameAnswers_of_mark_eq p⟩
  by_contra ne
  let _ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x,hx,ax,dx⟩ := close_offer p ha hb ne
  obtain ⟨y,hy,by',dy⟩ := close_offer p hb ha (Ne.symm ne)
  rw [dist_comm (mark p b) (mark p a)] at dy
  have u : dist (mark p a) (mark p x) < dist (mark p a) (mark p y) := by
    linarith [dist_triangle_right (mark p a) (mark p b) (mark p y)]
  have v : dist (mark p b) (mark p y) < dist (mark p b) (mark p x) := by
    linarith [dist_triangle_right (mark p a) (mark p b) (mark p x)]
  have xy : x ≠ y := fun e => u.ne (by rw [e])
  have diff {q z : W I} (k : 0 < dist (mark p q) (mark p z)) : z ≠ q :=
    fun e => (dist_pos.mp k) (congrArg _ e.symm)
  have qa := (hx.ask N hy.toValid ha xy (diff ax) (diff (ax.trans u))).turn.turn
  have qb := (hx.ask N hy.toValid hb xy (diff (by'.trans v)) (diff by')).turn.turn
  exact v.not_ge ((same x y qa qb).mp ⟨qa,u.le⟩).2

/-- Agreement as subjects implies agreement in both remaining roles
whenever both questions are permissible. -/
theorem Laws.same_alternatives (s : Laws I) (same : SameAnswers s.r a b) :
    (∀ x y, Ask x a y → Ask x b y → (s.r x a y ↔ s.r x b y)) ∧
    (∀ x y, Ask x y a → Ask x y b → (s.r x y a ↔ s.r x y b)) := by
  obtain ⟨_,_,_,_,_,p,h⟩ := s.representation
  constructor
  · intro x y g k
    have e := (h.sameAnswers_iff g.three g.first k.first).mp same
    simp [h.2,read,Predict,g,k,e]
  intro x y g k
  have e := (h.sameAnswers_iff g.three g.second k.second).mp same
  simp [h.2,read,Predict,g,k,e]

end ReasonSpace.Paper
