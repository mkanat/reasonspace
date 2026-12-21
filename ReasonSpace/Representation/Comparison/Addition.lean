module

public import ReasonSpace.Representation.Comparison.Move

@[expose] public section

/-! §§18–19. Addition of signs and the diagonal sign of a null change. -/
noncomputable section
namespace ReasonSpace.Paper
open Filter
variable {I : Type*} [Fintype I] {p q : W I} {z u w : G I}
theorem half_ne_zero (h : z ≠ 0) : half z ≠ 0 := cut_ne 1 h
theorem at_back (p : W I) (z : G I) : atShift (atShift p (-z)) z = p := by
  rw [atShift_add,neg_add_cancel,atShift_zero]
theorem pair_sum (p : W I) (z w : G I) :
    pair (atShift p (-z)) (atShift p (-w)) = atShift p (-half (z+w)) := by
  simp only [pair,atShift,AddSubgroup.coe_neg,AddSubgroup.coe_add,half_val];module

namespace Laws
variable (s : Laws I)

/-- §18: under the reflection conditions at `q`, the sign `F_P(z,u)` at `p = q+z` is the answer at
`q` about `p-u` and `p+u`. -/
theorem test_at (N : 3 ≤ Fintype.card I)
    (a : Box q z u) (g : Guard z u) (e : atShift q z = p) :
    s.Sign p z u ↔ s.r q (atShift p (-u)) (atShift p u) := by
  rw [← s.move N a.full (e ▸ a.mean) e,s.local_read a g]
  unfold slot
  rw [← e,atShift_add,atShift_add,sub_eq_add_neg]

/-- Under the reflection conditions at `q`, the subject `q` can be asked about `p-u` and `p+u`,
where `p = q+z`. -/
theorem test_ask (N : 3 ≤ Fintype.card I)
    (a : Box q z u) (g : Guard z u) (e : atShift q z = p) :
    Ask q (atShift p (-u)) (atShift p u) := by
  rw [← e,atShift_add,atShift_add,← sub_eq_add_neg]
  exact a.ask N g

/-- Addition of signs when `z`, `w` and their mean each satisfy `Guard` with `u`. -/
theorem add_small (N : 3 ≤ Fintype.card I) (hp : Full p)
    (hz : Guard z u) (hw : Guard w u) (hv : Guard (half (z+w)) u)
    (a : s.Sign p z u) (b : s.Sign p w u) : s.Sign p (z+w) u := by
  have good (v : G I) : ∀ᶠ i in atTop, Box (atShift p (-cut i v)) (cut i v) (cut i u) :=
    (hp.box_at (-v) v u).mono fun i h => by rwa [cut_neg] at h
  obtain ⟨i,c,d,f⟩ := ((good z).and ((good w).and (good (half (z+w))))).exists
  have read (v : G I) (g : Guard v u)
      (box : Box (atShift p (-cut i v)) (cut i v) (cut i u)) :
      s.Sign p v u ↔ s.r (atShift p (-cut i v)) (atShift p (-cut i u)) (atShift p (cut i u)) := by
    rw [← s.sign_cut i,← s.sign_cut₂ i]
    exact s.test_at N box (g.both i) (at_back ..)
  have e : pair (atShift p (-cut i z)) (atShift p (-cut i w)) =
      atShift p (-cut i (half (z+w))) := by
    rw [pair_sum,← cut_add,← cut_succ,cut_more i 1]
    rfl
  have h := (s.agree ((read _ hz c).mp a) ((read _ hw d).mp b)
    (by rw [e];exact test_ask N f (hv.both i) (at_back ..))).1
  rw [e] at h
  exact (s.sign_cut 1).mp ((read _ hv f).mpr h)

/-- Lemma 18: if `F_P(z,u)` and `F_P(w,u)` are nonnegative, so is `F_P(z+w,u)`. -/
theorem sign_add (N : 3 ≤ Fintype.card I) (hp : Full p)
    (a : s.Sign p z u) (b : s.Sign p w u) : s.Sign p (z+w) u := by
  by_cases hz : z = 0
  · simpa [hz]
  by_cases hw : w = 0
  · simpa [hw]
  by_cases hu : u = 0
  · exact .inr (.inl hu)
  by_cases hv : z+w = 0
  · exact .inl hv
  obtain ⟨i,g,h,k⟩ := ((Guard.small hu hz).and
    ((Guard.small hu hw).and (Guard.small hu (half_ne_zero hv)))).exists
  rw [← s.sign_cut₂ i] at a b ⊢
  exact s.add_small N hp g.sym h.sym k.sym a b

/-- Lemma 19: a change `z` whose diagonal sign `F_P(z,z)` is not positive has a nonnegative sign
with every change. -/
theorem sign_null (N : 3 ≤ Fintype.card I) (hp : Full p) (z : G I)
    (h : s.Sign p (-z) z) (w : G I) : s.Sign p z w := by
  by_cases a : z = 0
  · exact .inl a
  by_cases b : w = 0
  · exact .inr (.inl b)
  obtain ⟨i,g⟩ := (Guard.small a b).exists
  have small (v : G I) (hv : v ≠ 0) : Guard (v+half v) (half v) := by
    have h2 : half v + half v = v := by ext1; simp only [AddSubgroup.coe_add,half_val];module
    have hh : v+v ≠ 0 := fun e => hv (by simpa [← two_nsmul] using e)
    refine ⟨?_,half_ne_zero hv,by rw [add_sub_cancel_right];exact hv,by rw [add_assoc,h2];exact hh⟩
    intro e
    have j : (3:ℝ) • v.val = 0 := by
      calc _ = (2:ℝ) • (v+half v).val := by rw [AddSubgroup.coe_add,half_val];module
           _ = 0 := by rw [e];simp
    exact smul_ne_zero (by norm_num : (3:ℝ) ≠ 0) (fun f => hv (Subtype.ext f)) j
  have near : ∀ᶠ n in atTop, Box (atShift p (cut n (cut i z))) (-(cut n (cut i z))) (cut n w) :=
    (hp.box_at (cut i z) (-cut i z) w).mono fun n h => by rwa [cut_neg] at h
  obtain ⟨n,c,d,f⟩ := (near.and ((hp.shift (cut i z)).and
    (hp.box (cut i z + half (cut i z)) (half (cut i z))))).exists
  let v := cut n (cut i z)
  let y := cut n w
  have vn : v ≠ 0 := cut_ne n g.nz
  have gn : Guard v y := g.both n
  have gh := small (half v) (half_ne_zero vn)
  have t : Box p (half v + half (half v)) (half (half v)) := by
    have k : cut n (half (cut i z)) = half v := cut_half ..
    rw [cut_add,k] at f
    have eq (u : G I) : half (v+u) = half v + half u := by ext1;simp [smul_add]
    have r := (f.halve.sym.halve).sym
    rwa [eq] at r
  have j : s.Sign p (-(half v + half (half v))) (half (half v)) := by
    have base : s.Sign p (-v) (half (half v)) := by
      rw [show half (half v) = cut 2 v by rfl,s.sign_cut₂]
      unfold v
      rw [← cut_neg,← cut_neg,s.sign_cut,s.sign_cut,s.sign_cut₂,s.sign_cut₂]
      exact h
    have aux : s.Sign p (-half v) (half (half v)) :=
      by rw [show -half v = cut 1 (-v) by rw [cut_neg];rfl,s.sign_cut];exact base
    rw [neg_add]
    exact s.sign_add N hp aux (by
      rw [show -half (half v) = cut 1 (-half v) by rw [cut_neg];rfl,s.sign_cut]; exact aux)
  have ht := (s.local_neg N t gh).mp j
  have hv : half v + half (half v) + half (half v) = v := by
    ext1;simp only [AddSubgroup.coe_add,half_val];module
  rw [hv,add_sub_cancel_right, pair_half, pair_comm] at ht
  have e : SameAnswers s.r p (atShift p v) :=
    of_not_not fun k => s.affinity (s.domain ht).rev k ht
  have ap := c.ask N gn.neg
  change Ask (atShift p v) (atShift (atShift p v) (-v-y)) (atShift (atShift p v) (-v+y)) at ap
  have first : atShift (atShift p v) (-v-y) = atShift p (-y) := by rw [atShift_add];congr 1;abel
  have last : atShift (atShift p v) (-v+y) = atShift p y := by rw [atShift_add,add_neg_cancel_left]
  rw [first,last] at ap
  have pl := hp.ask N ap.second ap.first (atShift_ne _ gn.nu).symm
    (atShift_ne _ (neg_ne_zero.mpr gn.nu)).symm ap.xy.symm
  have mean : pair (atShift p y) (atShift p (-y)) = p := pair_atShift_neg p y
  have tie := (e _ _ pl ap.rev).mp (by
    have h0 := s.balance (x := atShift p y) (y := atShift p (-y)) (by rw [mean];exact pl)
    rw [mean] at h0;exact h0)
  have k := s.local_neg N c gn.neg
  change s.Sign (atShift p v) (- -v) y ↔ s.r (atShift p v) (atShift (atShift p v) (-v+y))
    (atShift (atShift p v) (-v-y)) at k
  rw [first,last,neg_neg,← s.move N hp d rfl] at k
  have t' := k.mpr tie
  unfold v y at t'
  rwa [s.sign_cut,s.sign_cut,s.sign_cut₂] at t'
end Laws
end ReasonSpace.Paper
