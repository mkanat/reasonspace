module

public import ReasonSpace.Representation.Comparison.Ray

@[expose] public section

/-! §15. Constancy of an answer along a ray of subjects. -/
noncomputable section
namespace ReasonSpace.Paper
open Filter
variable {I : Type*} [Fintype I] {p q m x y : W I}

/-- If a full subject `m` can be asked about `x` and `y`, so can every sufficiently small shift of
`m`. -/
theorem Full.available (hm : Full m) (h : Ask m x y) (v : G I) :
    ∀ᶠ n in atTop, Ask (atShift m (cut n v)) x y := by
  have a := cut_avoid v (show diff h.first h.subject ≠ 0 from fun e =>
    h.px.symm (sub_eq_zero.mp (congrArg Subtype.val e)))
  have b := cut_avoid v (show diff h.second h.subject ≠ 0 from fun e =>
    h.py.symm (sub_eq_zero.mp (congrArg Subtype.val e)))
  filter_upwards [hm.shift v,a,b] with n g j k
  exact g.ask h.three h.first h.second
    (((atShift_inj m).ne j).trans_eq (at_diff ..))
    (((atShift_inj m).ne k).trans_eq (at_diff ..)) h.xy

/-- Shifting by half a change gives the mean of the list and its full shift. -/
theorem pair_half (p : W I) (v : G I) :
    atShift p (half v) = pair (atShift p v) p := by
  unfold atShift pair;rw [half_val];module

namespace Laws
variable (s : Laws I)

/-- Moving the subject `n` halvings toward the mean of the alternatives preserves the answer
whenever the question stays permissible. -/
theorem along (a : Ask p x y) (f : Full (pair x y)) (n : ℕ)
    (g : Ask (mix p (pair x y) n) x y) :
    s.r p x y ↔ s.r (mix p (pair x y) n) x y := by
  let c := pair x y
  have z := ask_center a f
  have mix1 (p : W I) (n : ℕ) :
      mix p c (n+1) = mix (pair p c) c n := by
    induction n with
    | zero => rw [mix_succ,mix_zero,mix_zero]
    | succ n ih => rw [mix_succ _ _ (n+1),ih,mix_succ]
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [mix1] at g ⊢
      by_cases b : Ask (pair p c) x y
      · exact (s.halve a z b).trans (ih n (by omega) b g)
      have step : Ask (pair (pair p c) c) x y ∧
          (s.r p x y ↔ s.r (pair (pair p c) c) x y) := by
        by_cases e : pair p c = x
        · rw [e]
          exact ⟨(s.skip a f e).2.2,(s.skip a f e).1⟩
        have d : pair p c = y := of_not_not fun h =>
          b ((f.right a.subject).ask a.three a.first a.second e h a.xy)
        rw [d]
        have k := s.skip a.rev (by rw [pair_comm];exact f)
          (by rw [pair_comm y x];exact d)
        rw [pair_comm y x] at k
        exact ⟨k.2.2.rev,k.2.1⟩
      cases n with
      | zero => rw [mix_zero] at g; contradiction
      | succ n =>
        rw [mix1] at g ⊢
        exact step.2.trans (ih n (by omega) step.1 g)

/-- Along a ray from the mean of the alternatives, the answers of nearby subjects are eventually
constant. -/
theorem near (h : Ask (pair x y) x y) (f : Full (pair x y)) (v : G I) :
    ∃ b : Prop, ∀ᶠ n in atTop,
      Ask (atShift (pair x y) (cut n v)) x y ∧ (s.r (atShift (pair x y) (cut n v)) x y ↔ b) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (f.available h v)
  refine ⟨s.r (atShift (pair x y) (cut k v)) x y,eventually_atTop.mpr ⟨k,fun n hn => ⟨hk n hn,?_⟩⟩⟩
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hn
  have id : atShift (pair x y) (cut (k+l) v) =
      mix (atShift (pair x y) (cut k v)) (pair x y) l := by
    rw [Nat.add_comm,cut_more,atShift_cut]
  rw [id]
  exact (s.along (hk k le_rfl) f l (by rw [← id];exact hk _ hn)).symm

/-- A subject on a ray from the mean of the alternatives answers like the nearby subjects on that
ray. -/
theorem toward_sign (a : Ask p x y) (f : Full (pair x y)) (v : G I)
    (e : atShift (pair x y) v = p) :
    ∀ᶠ n in atTop, s.r (atShift (pair x y) (cut n v)) x y ↔ s.r p x y := by
  filter_upwards [f.available (ask_center a f) v] with n g
  have id : atShift (pair x y) (cut n v) = mix p (pair x y) n := by
    rw [← e,atShift_cut]
  rw [id] at g ⊢
  exact (s.along a f n g).symm

/-- Two subjects that give the same answer give it also at their Collection, when that question is
permissible. -/
theorem both (a : Ask p x y) (b : Ask q x y) (g : Ask (pair p q) x y)
    (e : s.r p x y ↔ s.r q x y) :
    s.r (pair p q) x y ↔ s.r p x y := by
  refine ⟨?_,fun r => (s.agree r (e.mp r) g).1⟩
  intro r
  by_contra h
  exact (s.agree ((s.total a).resolve_left h)
    ((s.total b).resolve_left (mt e.mpr h)) g.rev).2 h r

/-- Near the mean, subjects along the ray of `k • v` eventually answer like those along the ray of
`v`. -/
theorem near_nat (h : Ask (pair x y) x y) (f : Full (pair x y)) (v : G I)
    {k : ℕ} (hk : k ≠ 0) :
    ∀ᶠ n in atTop, s.r (atShift (pair x y) (cut n (k • v))) x y ↔
      s.r (atShift (pair x y) (cut n v)) x y := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    by_cases z : k = 0
    · simp [z]
    obtain ⟨b,hb⟩ := s.near h f ((k+1) • v)
    filter_upwards [ih z,f.available h (k • v),f.available h v,hb,
      (tendsto_add_atTop_nat 1).eventually hb] with n a c d u w
    have id : atShift (pair x y) (cut (n+1) ((k+1) • v)) =
        pair (atShift (pair x y) (cut n (k • v))) (atShift (pair x y) (cut n v)) := by
      rw [cut_succ,succ_nsmul,cut_add]
      unfold atShift pair
      rw [half_val,AddSubgroup.coe_add];module
    rw [u.2,← w.2]
    have g := w.1
    rw [id] at g ⊢
    exact (s.both c d g a).trans a

/-- §15. Two permissible subjects on one open ray from the full mean `pair x y` answer alike.
The ray condition is written with positive integers as
`i • (p - pair x y) = j • (q - pair x y)`. -/
theorem ray (a : Ask p x y) (b : Ask q x y) (f : Full (pair x y))
    {i j : ℕ} (hi : i ≠ 0) (hj : j ≠ 0)
    (e : i • (p - pair x y) = j • (q - pair x y)) : s.r p x y ↔ s.r q x y := by
  have u := ask_center a f
  let v := diff a.subject u.subject
  let w := diff b.subject u.subject
  have d : i • v = j • w := Subtype.ext e
  obtain ⟨n,r,t,g,l⟩ := ((s.toward_sign a f v (at_diff ..)).and
    ((s.toward_sign b f w (at_diff ..)).and
    ((s.near_nat u f v hi).and (s.near_nat u f w hj)))).exists
  rw [d] at g
  exact r.symm.trans (g.symm.trans (l.trans t))

end Laws
end ReasonSpace.Paper
