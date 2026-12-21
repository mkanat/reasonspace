module

public import ReasonSpace.Representation.Comparison.Direction

@[expose] public section

/-! §§14 and 16. Reflection conditions and substitution of tied alternatives at a full subject. -/
noncomputable section
namespace ReasonSpace.Paper
open Filter
variable {I : Type*} [Fintype I] {p x y a b : W I} {z u w : G I}

/-- All four shifts of `p` by `±(z-u)` and `±(z+u)` are full lists. -/
structure Box (p : W I) (z u : G I) : Prop where
  /-- The shift by `z-u`, the first alternative, is full. -/
  lo : Full (atShift p (z-u))
  /-- The shift by `z+u`, the second alternative, is full. -/
  hi : Full (atShift p (z+u))
  /-- The reflection of the first alternative about `p` is full. -/
  nlo : Full (atShift p (-(z-u)))
  /-- The reflection of the second alternative about `p` is full. -/
  nhi : Full (atShift p (-(z+u)))

/-- None of `z`, `u`, `z-u` and `z+u` is the zero change. -/
structure Guard (z u : G I) : Prop where
  /-- The first argument is nonzero. -/
  nz : z ≠ 0
  /-- The second argument is nonzero, so the alternatives differ. -/
  nu : u ≠ 0
  /-- The first alternative differs from the subject. -/
  sub : z-u ≠ 0
  /-- The second alternative differs from the subject. -/
  add : z+u ≠ 0

theorem Guard.sym (h : Guard z u) : Guard u z :=
  ⟨h.nu,h.nz,by rw [← neg_sub];exact neg_ne_zero.mpr h.sub,by rw [add_comm];exact h.add⟩

theorem Guard.neg (h : Guard z u) : Guard (-z) u :=
  ⟨neg_ne_zero.mpr h.nz,h.nu,by rw [show -z-u = -(z+u) by abel];exact neg_ne_zero.mpr h.add,
   by rw [show -z+u = -(z-u) by abel];exact neg_ne_zero.mpr h.sub⟩

/-- For nonzero `z` and `u`, every sufficiently halved `z` satisfies `Guard` with `u`. -/
theorem Guard.small (hz : z ≠ 0) (hu : u ≠ 0) :
    ∀ᶠ n in atTop, Guard (cut n z) u := by
  filter_upwards [cut_avoid z hu,cut_avoid z (neg_ne_zero.mpr hu)] with n a b
  exact ⟨cut_ne n hz,hu,sub_ne_zero.mpr a,by rwa [← sub_neg_eq_add,sub_ne_zero]⟩

theorem Box.sym (h : Box p z u) : Box p u z :=
  ⟨by rw [← neg_sub];exact h.nlo,by rw [add_comm];exact h.hi,
    by rw [neg_sub];exact h.lo,by rw [add_comm];exact h.nhi⟩

theorem Box.neg (h : Box p z u) : Box p (-z) u where
  lo := by rw [show -z-u = -(z+u) by abel]; exact h.nhi
  hi := by rw [show -z+u = -(z-u) by abel]; exact h.nlo
  nlo := by rw [show -(-z-u) = z+u by abel]; exact h.hi
  nhi := by rw [show -(-z+u) = z-u by abel]; exact h.lo

/-- The mean of the alternatives `p+z-u` and `p+z+u` is `p+z`. -/
theorem slots_center (p : W I) (z u : G I) :
    pair (atShift p (z-u)) (atShift p (z+u)) = atShift p z := by
  simp only [atShift,pair,AddSubgroup.coe_add,AddSubgroup.coe_sub];module

/-- The mean `p+z` of the two alternatives is full. -/
theorem Box.mean (h : Box p z u) : Full (atShift p z) := by
  rw [← slots_center p z u]; exact h.lo.left h.hi.toValid

/-- The base is the mean of two opposite full lists. -/
theorem Box.full (h : Box p z u) : Full p := by
  have f := h.mean.left h.neg.mean.toValid
  rwa [pair_atShift_neg] at f

/-- Halving the first argument preserves `Box`. -/
theorem Box.halve (h : Box p z u) : Box p (half z) u := by
  have e (v w : G I) : atShift p (half v + w) =
      pair (atShift p (v+w)) (atShift p w) := by
    simp only [atShift,pair,half_val,AddSubgroup.coe_add];module
  have t := h.sym.neg.mean
  have k : half (-z) = -half z := by ext1;simp
  constructor
  · rw [sub_eq_add_neg,e,← sub_eq_add_neg];exact h.lo.left t.toValid
  · rw [e];exact h.hi.left h.sym.mean.toValid
  · rw [neg_sub,sub_eq_add_neg,add_comm,← k,e,neg_add_eq_sub,← neg_sub z u]
    exact h.nlo.left h.sym.mean.toValid
  · rw [neg_add,← k,e,← neg_add];exact h.nhi.left t.toValid

/-- Halving the first argument any number of times preserves `Box`. -/
theorem Box.cutL (h : Box p z u) (n : ℕ) : Box p (cut n z) u := by
  induction n with
  | zero => exact h
  | succ n ih => rw [cut_succ];exact ih.halve

/-- Around a full list, move the subject by a halved `d` and halve both arguments
by the same factor. Eventually the moved subject satisfies `Box`. -/
theorem Full.box_at (h : Full p) (d z u : G I) :
    ∀ᶠ n in atTop, Box (atShift p (cut n d)) (cut n z) (cut n u) := by
  filter_upwards [h.shift (d+(z-u)),h.shift (d+(z+u)),
    h.shift (d+ -(z-u)),h.shift (d+ -(z+u))] with n a b c e
  simp only [cut_neg,cut_add,cut_sub] at a b c e
  exact ⟨by rw [atShift_add];exact a,by rw [atShift_add];exact b,
    by rw [atShift_add];exact c,by rw [atShift_add];exact e⟩

/-- At a full list, sufficiently halved arguments satisfy `Box`. -/
theorem Full.box (h : Full p) (z u : G I) : ∀ᶠ n in atTop, Box p (cut n z) (cut n u) := by
  simpa using h.box_at 0 z u

theorem sep_slots (z : G I) (h : u ≠ 0) : z-u ≠ z+u := by
  intro e
  have l : u+u = 0 := by rw [← sub_eq_zero.mpr e.symm]; abel
  exact h (by simpa [← two_nsmul] using l)

/-- Under `Box` and `Guard`, the subject `p` can be asked about `p+z-u` and `p+z+u`. -/
theorem Box.ask (h : Box p z u) (N : 3 ≤ Fintype.card I) (g : Guard z u) :
    Ask p (atShift p (z-u)) (atShift p (z+u)) :=
  h.full.ask N h.lo.toValid h.hi.toValid (atShift_ne p g.sub).symm (atShift_ne p g.add).symm
    ((atShift_inj p).ne (sep_slots _ g.nu))

namespace Laws
variable (s : Laws I)
/-- Lemma 14 with the tie given by Balance: at a full subject `p`, a weak preference for `x`
over `y` carries over to the reflection `a` of `x` about `p`. -/
theorem refl_aux (hp : Full p) (h : Ask p x y) (k : Ask p a y)
    (e : pair x a = p) : s.r p x y → s.r p a y := by
  intro r
  by_cases xa : a = x
  · rwa [xa]
  have z := hp.ask h.three k.first h.first k.px h.px xa
  exact s.trans (by rw [pair_comm] at e; exact e ▸ s.balance (by rw [e];exact z)) r k

/-- Lemma 14 with the tie given by Balance: at a full subject `p`, a weak preference for `x`
over `y` carries over to `x` over the reflection `b` of `y` about `p`. -/
theorem refl_aux' (hp : Full p) (h : Ask p x y) (k : Ask p x b)
    (e : pair y b = p) : s.r p x y → s.r p x b := by
  intro r
  by_cases yb : y = b
  · rwa [← yb]
  have z := hp.ask h.three h.second k.second h.py k.py yb
  exact s.trans r (e ▸ s.balance (by rw [e];exact z)) k

/-- Replacing both alternatives by their reflections about the full subject `p` leaves the answer
unchanged. -/
theorem refl_both (hp : Full p) (h : Ask p x y) (k : Ask p a b)
    (e : pair x a = p) (f : pair y b = p) : s.r p x y ↔ s.r p a b := by
  by_cases ay : a = y
  · subst a
    have xb : x = b := by
      apply sub_eq_zero.mp
      calc x-b = (2:ℝ) • (pair x y - pair y b) := by unfold pair;module
           _ = 0 := by rw [e,f,sub_self,smul_zero]
    subst b
    exact iff_of_true (e ▸ s.balance (by rw [e];exact h))
      ((pair_comm y x |>.trans e) ▸ s.balance (by rw [pair_comm,e];exact k))
  have t := hp.ask h.three k.first h.second k.px h.py ay
  exact ⟨(s.refl_aux' hp t k f) ∘ (s.refl_aux hp h t e),
    (s.refl_aux hp t h ((pair_comm ..).trans e)) ∘ (s.refl_aux' hp k t ((pair_comm ..).trans f))⟩

/-- The answer at `p` comparing the shifts by `z-u` and `z+u`. -/
def slot (p : W I) (z u : G I) := s.r p (atShift p (z-u)) (atShift p (z+u))

/-- §16: under the reflection conditions the answer `R_P(z,u)` equals `R_P(u,z)`. -/
theorem slot_sym (N : 3 ≤ Fintype.card I) (h : Box p z u) (g : Guard z u) :
    s.slot p z u ↔ s.slot p u z := by
  have t := h.ask N g
  have k := h.sym.ask N g.sym
  have e : pair (atShift p (z-u)) (atShift p (u-z)) = p := by
    simp only [pair,atShift,AddSubgroup.coe_sub];module
  unfold slot
  rw [add_comm u] at k ⊢
  exact ⟨s.refl_aux h.full t k e,s.refl_aux h.full k t ((pair_comm ..).trans e)⟩

/-- Under the reflection conditions, negating `z` reverses the alternatives of `slot p z u`. -/
theorem slot_neg (N : 3 ≤ Fintype.card I) (h : Box p z u) (g : Guard z u) :
    s.slot p (-z) u ↔ s.r p (atShift p (z+u)) (atShift p (z-u)) := by
  apply s.refl_both h.full (h.neg.ask N g.neg) (h.ask N g).rev <;>
    simp only [pair,atShift,AddSubgroup.coe_add,AddSubgroup.coe_sub,AddSubgroup.coe_neg] <;> module

end Laws
end ReasonSpace.Paper
