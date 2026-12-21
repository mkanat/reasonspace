module

public import ReasonSpace.Representation.Coordinates

@[expose] public section

/-! §23. Recovery when one or both alternatives have full support. -/
noncomputable section
namespace ReasonSpace.Paper
open Filter
universe u
variable {I : Type u} {V : Type*} [Fintype I] {s : Laws I} {c : Base s}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p : I → V}
  {t x y q : W I}

/-- Moving the subject toward the Collection of the alternatives leaves the drawing's
comparison unchanged. -/
theorem pred_mix (p : I → V) (t x y : W I) (n : ℕ) :
    Predict p (mix t (pair x y) n) x y ↔ Predict p t x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mix_succ,← ih]
    unfold Predict
    rw [mark_pair,← dist_sq_le,← dist_sq_le (a := mark p (mix t (pair x y) n)),
      median,median,tie_mid p x y]
    constructor <;> intro h <;> linarith

/-- If `y` is full, the reflection of `x` through the subject moved `k` times toward
`pair x y` is full for all large enough `k`. -/
theorem near_reflect (a : Full y) (h : Ask t x y) :
    ∀ᶠ k in atTop, Full ((2:ℝ) • mix t (pair x y) k - x) := by
  let v := diff h.subject (h.first.pairing h.second)
  filter_upwards [a.shift (v+v)] with k g
  have e : (2:ℝ) • mix t (pair x y) k - x = atShift y (cut k (v+v)) := by
    simp only [mix,pair,atShift,v,cut_val,AddSubgroup.coe_add,diff_eq];module
  rwa [e]

/-- If `pair x y` is full, the question about `x` and `y` stays permissible at the subject
moved `k` times toward `pair x y` for all large enough `k`. -/
theorem near_ask (f : Full (pair x y)) (h : Ask t x y) :
    ∀ᶠ k in atTop, Ask (mix t (pair x y) k) x y := by
  simpa only [atShift_cut,at_diff] using
    f.available (ask_center h f) (diff h.subject f.toValid)

omit [Fintype I] in
/-- Reflect one alternative through a mixed subject. Away from the center,
the reflection differs from the other alternative and from the subject. -/
private theorem reflect_ne {t x y : W I} (d : t ≠ pair x y) (n : ℕ)
    (mx : mix t (pair x y) n ≠ x) :
    (2:ℝ) • mix t (pair x y) n - x ≠ y ∧
      mix t (pair x y) n ≠ (2:ℝ) • mix t (pair x y) n - x := by
  refine ⟨fun e => ?_,fun e => mx ?_⟩
  · have eq : mix t (pair x y) n = pair x y := by
      calc _ = pair x ((2:ℝ) • mix t (pair x y) n - x) := by unfold pair; module
           _ = pair x y := by rw [e]
    have u : share n • (t-pair x y) = 0 := add_left_cancel (eq.trans (add_zero _).symm)
    exact smul_ne_zero (share_pos n).ne' (sub_ne_zero.mpr d) u
  calc mix t (pair x y) n = (2:ℝ) • mix t (pair x y) n - ((2:ℝ) • mix t (pair x y) n - x) := by
        rw [← e]; module
       _ = x := by module

namespace Base.Encodes
variable (H : c.Encodes p)
include H

/-- Reflection at a full subject: when `t`, `x`, `y` and both reflections `2t - x`, `2t - y`
are full, the answer is the drawing's comparison. -/
theorem small (h : Ask t x y) (a : Full t) (b : Full x) (d : Full y)
    (u : Full ((2:ℝ) • t-x)) (v : Full ((2:ℝ) • t-y)) :
    s.r t x y ↔ Predict p t x y := by
  let f : Base s := ⟨t,a,c.three⟩
  let i := diff h.first h.subject
  let j := diff h.second h.subject
  have X : atShift t i = x := at_diff ..
  have Y : atShift t j = y := at_diff ..
  have room {w : W I} (hw : Valid w) (g : Full w) (r : Full ((2:ℝ) • t-w)) :
      Room f.p (diff hw h.subject) := by
    refine ⟨by change Full (atShift t _); rwa [at_diff],?_⟩
    change Full (atShift t (-diff hw h.subject))
    rwa [show atShift t (-diff hw h.subject) = (2:ℝ) • t-w by
      simp only [atShift,diff_eq,AddSubgroup.coe_neg];module]
  have k : Room f.p i := room h.first b u
  have l : Room f.p j := room h.second d v
  have g := f.le_iff k l (fun e => h.px (by rw [← X,e,atShift_zero]))
    (fun e => h.py (by rw [← Y,e,atShift_zero])) (fun e => h.xy (by rw [← X,← Y,e]))
  change f.le i j ↔ s.r t (atShift t i) (atShift t j) at g
  rw [X,Y,f.common c,H h.first h.subject h.second h.subject,dist_comm _ (mark p t),
    dist_comm (mark p y)] at g
  exact g.symm

/-- §23 Step 1. When both alternatives are full, the answer is the drawing's comparison. -/
theorem full (h : Ask t x y) (a : Full x) (b : Full y) :
    s.r t x y ↔ Predict p t x y := by
  have f := a.left h.second
  have g := near_reflect a h.rev
  rw [pair_comm y x] at g
  obtain ⟨n,j,k,l,m⟩ := ((near_ask f h).and
    ((f.back h.subject).and ((near_reflect b h).and g))).exists
  exact (s.along h f n j).trans ((H.small j k a b l m).trans (pred_mix ..))

/-- §23 Step 2 for both answers. When the second alternative `y` is full, move the
subject toward `pair x y` and reflect `x` through it. Both answers about `x` and `y`
are then the drawing's comparisons. -/
private theorem full_right (h : Ask t x y) (b : Full y) :
    (s.r t x y ↔ Predict p t x y) ∧ (s.r t y x ↔ Predict p t y x) := by
  have f := b.right h.first
  by_cases d : t = pair x y
  · subst t
    exact ⟨iff_of_true (s.balance h) (tie_mid ..).le,iff_of_true
      (by rw [pair_comm]; exact s.balance (by rw [pair_comm]; exact h.rev)) (tie_mid ..).ge⟩
  obtain ⟨n,j,k,l⟩ := ((near_ask f h).and ((f.back h.subject).and (near_reflect b h))).exists
  let m := mix t (pair x y) n
  let z := (2:ℝ) • m - x
  have mid : pair x z = m := by unfold z pair;module
  obtain ⟨zy,mz⟩ := reflect_ne d n j.px
  have g := k.ask c.three l.toValid h.second mz j.py zy
  have a := tie_mid p x z
  rw [mid] at a
  have along : s.r t y x ↔ s.r m y x := by
    have e := s.along h.rev (by rw [pair_comm]; exact f) n (by rw [pair_comm]; exact j.rev)
    rwa [pair_comm y x] at e
  have pred : Predict p m y x ↔ Predict p t y x := by
    have e := pred_mix p t y x n
    rwa [pair_comm y x] at e
  constructor
  · have e : s.r m x y ↔ s.r m z y :=
      ⟨s.refl_aux k j g mid,s.refl_aux k g j ((pair_comm ..).trans mid)⟩
    refine (s.along h f n j).trans (e.trans ((H.full g l b).trans ?_))
    change Predict p m z y ↔ _
    unfold Predict
    rw [← a]
    exact pred_mix ..
  · have e : s.r m y x ↔ s.r m y z :=
      ⟨s.refl_aux' k j.rev g.rev mid,s.refl_aux' k g.rev j.rev ((pair_comm ..).trans mid)⟩
    refine along.trans (e.trans ((H.full g.rev b l).trans ?_))
    change Predict p m y z ↔ _
    unfold Predict
    rw [← a]
    exact pred

/-- §23 Step 2. When the second alternative `y` is full, the answer is the drawing's
comparison. -/
theorem right (h : Ask t x y) (b : Full y) : s.r t x y ↔ Predict p t x y :=
  (H.full_right h b).1

/-- §23 Step 2, reversed. When the first alternative `x` is full, the answer is the
drawing's comparison. -/
theorem left (h : Ask t x y) (a : Full x) : s.r t x y ↔ Predict p t x y :=
  (H.full_right h.rev a).2
end Base.Encodes
end ReasonSpace.Paper
