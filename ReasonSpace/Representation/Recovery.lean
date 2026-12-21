module

public import ReasonSpace.Representation.Boundary

@[expose] public section

/-! §23. Recovery of every answer. Steps 3–5 treat alternatives without full support. -/
noncomputable section
namespace ReasonSpace.Paper
open Filter Topology
universe u
variable {I : Type u} {V : Type*} [Fintype I] {s : Laws I} {c : Base s}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p : I → V} {t x y : W I}

/-- For `0 ≤ a` below the distance between the marks of `x` and `y`, some full list `u` has its
mark at a distance from the mark of `x` strictly between `a` and that distance. It supplies the
intermediate list `U` of §23 Step 3. -/
theorem between_full (b : Full t) {x y : W I} (h : Valid x) (g : Valid y) (p : I → V)
    {a : ℝ} (ha : 0 ≤ a) (lt : a < dist (mark p x) (mark p y)) :
    ∃ u, Full u ∧ a < dist (mark p x) (mark p u) ∧
      dist (mark p x) (mark p u) < dist (mark p x) (mark p y) := by
  let d := dist (mark p x) (mark p y)
  have hd : 0 < d := ha.trans_lt lt
  obtain ⟨n,k,l,r⟩ := dyadic_between (div_nonneg ha hd.le) ((div_lt_one hd).mpr lt)
  let α := share n * k
  have pos : 0 ≤ α := (div_nonneg ha hd.le).trans l.le
  let z := x + α • (y-x)
  have az : Valid z := by
    let v := cut n (k • diff g h)
    have eq : z = atShift x v := by
      simp only [atShift,v,cut_val,AddSubgroup.coe_nsmul,diff_eq,← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul];rfl
    refine ⟨by rw [eq];exact (tally I).add_mem h.count v.property.1,
      by rw [eq];simp [atShift,Finset.sum_add_distrib,h.mass,v.property.2],fun i => ?_⟩
    change 0 ≤ x i + α * (y i-x i)
    have k1 : α < 1 := r
    linarith [mul_nonneg (sub_nonneg.mpr k1.le) (h.nn i),mul_nonneg pos (g.nn i)]
  have m : dist (mark p x) (mark p z) = α*d := distance_move p x y pos
  have low : a < dist (mark p x) (mark p z) := by rw [m];exact (div_lt_iff₀ hd).mp l
  have high : dist (mark p x) (mark p z) < d := by rw [m];exact mul_lt_of_lt_one_left hd r
  have lim : Tendsto (fun n => mark p (mix t z n)) atTop (𝓝 (mark p z)) := by
    simpa [mix,weight_mark] using (tendsto_const_nhds (x := mark p z)).add
      (share_tendsto.smul (tendsto_const_nhds (x := mark p t-mark p z)))
  have w := (tendsto_const_nhds (x := mark p x)).dist lim
  obtain ⟨i,hi⟩ := (w.eventually (Ioo_mem_nhds low high)).exists
  exact ⟨_,b.mixed az i,hi⟩

namespace Base.Encodes
variable (H : c.Encodes p)
include H

/-- §23 Step 3. If the mark of `x` is strictly nearer the subject's mark than that of `y`,
the subject does not weakly favor `y` over `x`. -/
theorem strict (h : Ask t x y) (k : dist (mark p t) (mark p x) < dist (mark p t) (mark p y)) :
    ¬ s.r t y x := by
  obtain ⟨u,g,l,r⟩ := between_full c.hp h.subject h.second p dist_nonneg k
  have tu : t ≠ u := fun e => (dist_pos.mp (dist_nonneg.trans_lt l)) (congrArg _ e)
  have xu : x ≠ u := fun e => l.ne (by rw [e])
  have uy : u ≠ y := fun e => r.ne (by rw [e])
  have a := (g.ask h.three h.subject h.first tu.symm xu.symm h.px).turn
  have b := (g.ask h.three h.second h.subject uy tu.symm h.py.symm).turn.turn
  intro d
  exact l.not_ge ((H.left a.rev g).mp (s.trans ((H.left b g).mpr r.le) d a.rev))

/-- Lemma 23. Every permissible answer is the drawing's distance comparison. Steps 4 and 5
treat equal distances. -/
theorem recover (h : Ask t x y) : s.r t x y ↔ Predict p t x y := by
  by_cases hx : Full x
  · exact H.left h hx
  by_cases hy : Full y
  · exact H.right h hy
  refine ⟨fun r => le_of_not_gt (fun l => H.strict h.rev l r),fun k => ?_⟩
  by_contra ne
  obtain ⟨n,hn,a,d⟩ := s.stable h.rev ne
  have z : dist (mark p t) (mark p y) = 0 := by
    by_contra g
    have pos := dist_nonneg.lt_of_ne (Ne.symm g)
    apply H.strict a.rev _ ((s.total a).resolve_right d)
    rw [distance_mix p _ _]
    have j := share_pos n
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left k (sub_nonneg.mpr (share_lt_one hn.ne').le))
      (mul_lt_of_lt_one_left pos (by linarith))
  have mx : mark p t = mark p x := dist_eq_zero.mp (le_antisymm (k.trans z.le) dist_nonneg)
  have my := dist_eq_zero.mp z
  -- Any full subject weakly prefers either alternative, since both marks equal t's.
  have every {u a b : W I} (f : Full u) (w : Ask u a b) (ma : mark p t = mark p a)
      (mb : mark p t = mark p b) : s.r u a b := by
    by_contra j
    obtain ⟨l,hl,v,e⟩ := s.stable w.rev j
    apply e
    apply (H.left v.rev (f.mixed w.first _)).mpr
    unfold Predict
    rw [distance_mix p _ _,← ma,← mb]
    exact mul_le_of_le_one_left dist_nonneg (sub_le_self _ (share_pos _).le)
  have ask {u : W I} (f : Full u) : Ask u x y :=
    f.ask h.three h.first h.second (fun e => hx (e ▸ f)) (fun e => hy (e ▸ f)) h.xy
  have f := c.hp.right h.subject
  exact (s.agree ((s.total h).resolve_left ne) (every c.hp (ask c.hp).rev my mx)
    (ask f).rev).2 ne (every f (ask f) mx my)

end Base.Encodes
end ReasonSpace.Paper
