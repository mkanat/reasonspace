module

public import ReasonSpace.Representation.Euclidean

@[expose] public section

/-! §34. Drawing a fresh label at an unoccupied point. -/
namespace ReasonSpace
variable {P V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- §34. The midpoint of a closest pair of labels is unoccupied. -/
theorem fresh_midpoint [Finite P] [Nontrivial P] (p : P → V) (hp : Function.Injective p) :
    ∃ a b, a ≠ b ∧ midpoint ℝ (p a) (p b) ∉ Set.range p := by
  obtain ⟨x,y,xy⟩ := exists_pair_ne P
  let pairs : Set (P × P) := {z | z.1 ≠ z.2}
  obtain ⟨⟨a,b⟩, ab, h⟩ := Set.exists_min_image pairs
    (fun z => dist (p z.1) (p z.2)) (Set.toFinite pairs) ⟨(x,y),xy⟩
  have ne := hp.ne (show a ≠ b from ab)
  refine ⟨a,b,ab,?_⟩
  rintro ⟨c,hc⟩
  have ac : a ≠ c := by
    rintro rfl
    exact ne ((midpoint_eq_left_iff ℝ).mp hc.symm)
  have low : dist (p a) (p b) ≤ dist (p a) (p c) := h (a,c) ac
  rw [hc,midpoint_comm] at low
  have d := mid_dist (p a) (p b) (p a)
  rw [midpoint_self] at d
  exact (half_lt_self (dist_pos.mpr ne)).not_ge (low.trans_eq d)

namespace System
variable {E : Type*}

/-- The drawing `p` with the new label `none` drawn at `x`. -/
def insert (p : P → E) (x : E) : Option P → E
  | none => x
  | some a => p a

/-- Drawing the new label at an unoccupied point keeps distinct labels at distinct points. -/
theorem insert_inj {p : P → E} (hp : Function.Injective p) {x : E}
    (hx : x ∉ Set.range p) : Function.Injective (insert p x) := by
  rintro (_|a) (_|b) h
  · rfl
  · exact (hx ⟨b,h.symm⟩).elim
  · exact (hx ⟨a,h⟩).elim
  · exact congrArg some (hp h)

end System
end ReasonSpace
