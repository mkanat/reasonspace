module

public import ReasonSpace.Representation.Measurement.LocalMeasure

@[expose] public section

/-! §21. The ranking of changes is independent of the full base. -/
noncomputable section
namespace ReasonSpace.Paper
open Filter
variable {I : Type*} [Fintype I] {s : Laws I} {e v x y : G I}

/-- A positive dyadic number lies strictly between a nonnegative `a` and any larger `b`. -/
theorem dyadic_between {a b : ℝ} (ha : 0 ≤ a) (ab : a < b) :
    ∃ n k : ℕ, a < share n * k ∧ share n * k < b := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr ab) (by norm_num : (2:ℝ)⁻¹ < 1)
  change share n < b-a at hn
  have h := share_pos n
  refine ⟨n,⌊a / share n⌋₊ + 1,?_⟩
  rw [Nat.cast_add,Nat.cast_one,mul_comm]
  have g := Nat.floor_le (div_nonneg ha h.le)
  rw [le_div_iff₀ h] at g
  exact ⟨(div_lt_iff₀ h).mp (Nat.lt_floor_add_one _),by linarith⟩

namespace Base
variable (c d : Base s)

/-- If `e` shifts base `c` to base `d`, then `e` is non-null at `c` exactly when it is non-null at
`d`. -/
theorem active (hs : atShift c.p e = d.p) : c.proj e ≠ 0 ↔ d.proj e ≠ 0 := by
  have g (b : Base s) : b.proj e ≠ 0 ↔ ¬b.le (e+e) e := by
    refine ⟨fun h => b.grow h,fun h a => h ?_⟩
    apply (b.rank_le ..).mp
    rw [map_add,a,add_zero]
  rw [g,g,c.shift_eq d hs]

/-- If a non-null `e` shifts base `c` to base `d`, both bases give every change the same size in
units of `e`. As in the text, `e` is the unit and `v` the measured change. -/
theorem ratio (hs : atShift c.p e = d.p) (h : c.proj e ≠ 0) (v : G I) :
    c.size e v = d.size e v := by
  have t := (c.active d hs).mp h
  have r (b : Base s) (a : b.proj e ≠ 0) (n k : ℕ) :
      b.le (cut n (k • v)) e ↔ share n*k*b.size e v ≤ 1 := by
    rw [← b.cmp e a]
    change b.size e _ ≤ b.size e e ↔ _
    rw [b.unit a,b.size_cut _ a,b.size_scale _ a,mul_assoc]
  have eq (n k : ℕ) : share n*k*c.size e v ≤ 1 ↔ share n*k*d.size e v ≤ 1 := by
    rw [← r c h,← r d t,c.shift_eq d hs]
  have aux (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
      ∃ n k : ℕ, share n*k*a ≤ 1 ∧ 1 < share n*k*b := by
    have hb := ha.trans_lt hab
    by_cases z : a = 0
    · obtain ⟨k,hk⟩ := exists_nat_gt (1/b)
      refine ⟨0,k,by simp [z],?_⟩
      simpa [share] using (div_lt_iff₀ hb).mp hk
    have p := ha.lt_of_ne (Ne.symm z)
    obtain ⟨n,k,l,u⟩ := dyadic_between (by positivity : 0 ≤ 1/b)
      (one_div_lt_one_div_of_lt p hab)
    exact ⟨n,k,((lt_div_iff₀ p).mp u).le,(div_lt_iff₀ hb).mp l⟩
  by_contra ne
  rcases lt_or_gt_of_ne ne with l|l
  · obtain ⟨n,k,a,b⟩ := aux _ _ (c.nonneg _ _) l
    exact b.not_ge ((eq n k).mp a)
  obtain ⟨n,k,a,b⟩ := aux _ _ (d.nonneg _ _) l
  exact b.not_ge ((eq n k).mpr a)

/-- If a non-null change shifts base `c` to base `d`, both bases compare changes alike. -/
theorem cross (hs : atShift c.p e = d.p) (h : c.proj e ≠ 0) (x y : G I) :
    c.le x y ↔ d.le x y := by
  rw [← c.cmp _ h,← d.cmp _ ((c.active d hs).mp h)]
  change c.size e x ≤ c.size e y ↔ d.size e x ≤ d.size e y
  rw [c.ratio d hs h x,c.ratio d hs h y]

/-- Two full bases compare changes alike when some change is non-null at the first. -/
theorem across (u : G I) (hu : c.proj u ≠ 0) (x y : G I) : c.le x y ↔ d.le x y := by
  let w := diff d.hp.toValid c.hp.toValid
  have k : atShift c.p w = d.p := at_diff ..
  by_cases h : c.proj w = 0
  · obtain ⟨n,hn⟩ := (d.hp.shift u).exists
    let f : Base s := ⟨_,hn,c.three⟩
    have e : atShift c.p (w+cut n u) = f.p := by rw [← atShift_add,k]
    have a : c.proj (cut n u) ≠ 0 := by
      intro g
      have j := congrArg c.proj (cut_double n u)
      rw [map_nsmul,g,smul_zero] at j
      exact hu j.symm
    have b : c.proj (w + cut n u) ≠ 0 := by rw [map_add,h,zero_add];exact a
    have m : f.proj (cut n u) ≠ 0 := by
      rw [Ne, f.vanishes,← f.null,← c.cross f e b,c.null,← c.vanishes]
      exact a
    have j : atShift d.p (cut n u) = f.p := rfl
    exact (c.cross f e b x y).trans
      (d.cross f j ((d.active f j).mpr m) x y).symm
  exact c.cross d k h x y

/-- §21. Any two full bases rank every pair of changes alike. No comparability across
subjects is assumed. -/
theorem common (x y : G I) : c.le x y ↔ d.le x y := by
  by_cases h : c.proj x = 0
  · by_cases k : d.proj x = 0
    · apply iff_of_true
      · apply (c.rank_le ..).mp; rw [h];exact c.model.least (c.proj y)
      · apply (d.rank_le ..).mp; rw [k];exact d.model.least (d.proj y)
    exact (d.across c x k x y).symm
  exact c.across d x h x y

/-- Two full bases give every pair of changes the same sign (§21). -/
theorem common_sign (x y : G I) : c.Sign x y ↔ d.Sign x y := by
  rw [← c.decomp,← d.decomp,c.common d]

end Base
end ReasonSpace.Paper
