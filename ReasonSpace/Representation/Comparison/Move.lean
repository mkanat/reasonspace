module

public import ReasonSpace.Representation.Comparison.LocalSign

@[expose] public section

/-! §17. Invariance of the sign under shifts of the subject along either argument. -/
noncomputable section
namespace ReasonSpace.Paper
open Filter
variable {I : Type*} [Fintype I] {p q : W I} {z u : G I}

/-- Induction over a finite binary subdivision, with a condition at
the two endpoints which is closed under pairing. -/
theorem chain {C A : W I → Prop} (mid : ∀ {x y}, C x → C y → C (pair x y))
    (l : C p) (r : C q) (v : G I) (e : atShift p v = q) (k : ℕ)
    (step : ∀ {x y}, C x → C y → atShift x (cut k v) = y → (A x ↔ A y)) :
    A p ↔ A q := by
  induction k generalizing p q v with
  | zero => exact step l r e
  | succ k ih =>
    have m := mid l r
    have s : ∀ {x y}, C x → C y → atShift x (cut k (half v)) = y → (A x ↔ A y) := by
      rw [show cut k (half v) = cut (k+1) v from (cut_more k 1 v).symm]
      exact step
    exact (ih l m (half v) (by rw [pair_half,e,pair_comm]) s).trans
      (ih m r (half v) (by rw [← e];simp only [atShift,pair,half_val];module) s)

namespace Laws
variable (s : Laws I)
/-- Moving the subject by `half z` preserves the sign of `z` and `u` when both subjects meet the
reflection conditions. -/
theorem tiny_move (N : 3 ≤ Fintype.card I)
    (l : Box p z u) (r : Box q z u) (g : Guard z u) (d : Guard (half z) u)
    (e : atShift p (half z) = q) : s.Sign p z u ↔ s.Sign q z u := by
  rw [s.local_read l g,← s.sign_cut (z := z) (p := q) 1]
  change _ ↔ s.Sign q (half z) u
  rw [s.local_read r.halve d]
  have a := l.ask N g
  have b := r.halve.ask N d
  have x : atShift q (half z-u) = atShift p (z-u) := by
    rw [← e];simp only [atShift,half_val,AddSubgroup.coe_sub];module
  have y : atShift q (half z+u) = atShift p (z+u) := by
    rw [← e];simp only [atShift,half_val,AddSubgroup.coe_add];module
  unfold slot
  rw [x,y] at b ⊢
  apply s.ray a b (by rw [slots_center];exact l.mean) (i := 1) (j := 2)
    (by decide) (by decide)
  rw [slots_center,← e,one_smul,two_nsmul]
  simp only [atShift,half_val];module

/-- Special case of Lemma 17 along the first argument: shifting a full subject by `z` preserves
`F(z,u)`. The general shift, between any two full lists, is `Base.common_sign` in §21,
which builds on this lemma. -/
theorem move (N : 3 ≤ Fintype.card I) (hp : Full p) (hq : Full q)
    (e : atShift p z = q) (u : G I) : s.Sign p z u ↔ s.Sign q z u := by
  by_cases hz : z = 0
  · simp [hz,Sign]
  by_cases hu : u = 0
  · simp [hu,Sign]
  have hn : half z ≠ 0 := cut_ne 1 hz
  obtain ⟨i,g,d⟩ := ((Guard.small hu hz).and (Guard.small hu hn)).exists
  obtain ⟨k,l,r⟩ := ((hp.box z (cut i u)).and (hq.box z (cut i u))).exists
  let C := fun t => Box t (cut k z) (cut k (cut i u))
  refine chain (C := C) (A := fun t => s.Sign t z u) (fun a b => a.move b) l r z e (k+1) ?_
  intro x y a b f
  have t := d.sym.both k
  rw [cut_half] at t
  have reduce (j : W I) : s.Sign j z u ↔ s.Sign j (cut k z) (cut k (cut i u)) := by
    rw [s.sign_cut,s.sign_cut₂,s.sign_cut₂]
  exact (reduce x).trans ((s.tiny_move N a b (g.sym.both k) t
    (by rw [cut_succ] at f;exact f)).trans (reduce y).symm)

/-- Special case of Lemma 17 along the second argument: shifting a full subject by `u`
preserves `F(z,u)`. -/
theorem move₂ (N : 3 ≤ Fintype.card I) (hp : Full p) (hq : Full q)
    (e : atShift p u = q) (z : G I) : s.Sign p z u ↔ s.Sign q z u := by
  rw [s.sign_sym,s.move N hp hq e,s.sign_sym]

/-- Special case of Lemma 17: shifting a full subject by `z+u` preserves `F(z,u)`. -/
theorem detour (N : 3 ≤ Fintype.card I) (hp : Full p) (hq : Full q)
    (e : atShift p (z+u) = q) : s.Sign p z u ↔ s.Sign q z u := by
  obtain ⟨k,a,b⟩ := ((hp.shift z).and (hq.shift z)).exists
  let C := fun t => Full t ∧ Full (atShift t (cut k z))
  have m : ∀ {x y}, C x → C y → C (pair x y) := by
    intro x y l r
    exact ⟨l.1.left r.1.toValid,by
      rw [atShift_pair]
      exact l.2.left r.2.toValid⟩
  refine chain (C := C) (A := fun t => s.Sign t z u) m ⟨hp,a⟩ ⟨hq,b⟩ _ e k ?_
  intro x y l r h
  rw [cut_add,← atShift_add] at h
  rw [← s.sign_cut (p := x) k,s.move N l.1 l.2 rfl,s.sign_cut,
    ← s.sign_cut₂ k,s.move₂ N l.2 r.1 h,s.sign_cut₂]
end Laws
end ReasonSpace.Paper
