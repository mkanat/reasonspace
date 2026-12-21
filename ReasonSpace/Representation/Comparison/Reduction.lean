module

public import ReasonSpace.Representation.Comparison.Slots

@[expose] public section

/-! §16. Separate scaling of the answer `R_P(z,u)` at a full subject. -/
noncomputable section
namespace ReasonSpace.Paper
open Filter
variable {I : Type*} [Fintype I] {p : W I} {z u : G I}

/-- Halving a nonzero change often enough avoids any given change. -/
theorem cut_miss (hz : z ≠ 0) (y : G I) : ∀ᶠ n in atTop, cut n z ≠ y := by
  by_cases e : y = 0
  · subst y;exact Eventually.of_forall fun n => cut_ne n hz
  exact cut_avoid z e

namespace Laws
variable (s : Laws I)

/-- Under the reflection conditions, the answer `slot p z u` is unchanged when `z` is halved often
enough. -/
theorem slot_reduce (N : 3 ≤ Fintype.card I)
    (h : Box p z u) (g : Guard z u) :
    ∀ᶠ n in atTop, s.slot p z u ↔ s.slot p (cut n z) u := by
  filter_upwards [Guard.small g.nz g.nu,cut_miss g.nz (u+u-z),
    cut_miss g.nz (-(u+u)-z)] with n gn d e
  let w := cut n z
  let q := pair (atShift p z) (atShift p (-w))
  have t : Box p w u := h.cutL n
  have f : Full q := h.mean.left t.neg.mean.toValid
  have low : pair (atShift p (z-u)) (atShift p (-w+u)) = q := by
    simp only [q,pair,atShift,AddSubgroup.coe_add,AddSubgroup.coe_sub,AddSubgroup.coe_neg];module
  have high : pair (atShift p (z+u)) (atShift p (-w-u)) = q := by
    simp only [q,pair,atShift,AddSubgroup.coe_add,AddSubgroup.coe_sub,AddSubgroup.coe_neg];module
  have ne₁ : atShift p (z-u) ≠ atShift p (-w+u) := by
    intro j
    have m := atShift_inj _ j
    exact d (show w = u+u-z by rw [show u+u-z = u-(z-u) by abel,m];abel)
  have ne₂ : atShift p (z+u) ≠ atShift p (-w-u) := by
    intro j
    have m := atShift_inj _ j
    exact e (show w = -(u+u)-z by rw [show -(u+u)-z = -u-(z+u) by abel,m];abel)
  have a := h.ask N g
  have b := t.neg.ask N gn.neg
  have aq := f.ask N a.first a.second (low.symm.trans_ne (left_ne ne₁))
    (high.symm.trans_ne (left_ne ne₂)) a.xy
  have bq := f.ask N b.second b.first (low.symm.trans_ne (right_ne ne₁))
    (high.symm.trans_ne (right_ne ne₂)) b.xy.symm
  have j : (2^n : ℕ) • w.val = z.val := congrArg Subtype.val (cut_double n z)
  rw [← Nat.cast_smul_eq_nsmul ℝ] at j
  push_cast at j
  have r := s.ray a aq (by rw [slots_center];exact h.mean)
    (i := 2^n+1) (j := 2*2^n) (by positivity) (by positivity) (by
      rw [slots_center,← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ]
      push_cast
      unfold q pair atShift
      rw [AddSubgroup.coe_neg]
      conv_lhs => rhs;rw [← j]
      conv_rhs => rhs;rw [← j]
      module)
  have l := s.ray b.rev bq (by rw [pair_comm,slots_center];exact t.neg.mean)
    (i := 2^n+1) (j := 2) (by positivity) (by decide) (by
      rw [pair_comm,slots_center,← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ]
      push_cast
      unfold q pair atShift
      rw [AddSubgroup.coe_neg,← j]
      module)
  exact r.trans ((s.refl_both f aq bq low high).trans (l.symm.trans
    (s.refl_both h.full b.rev (t.ask N gn)
      (by simp only [pair,atShift,AddSubgroup.coe_add,AddSubgroup.coe_sub,
          AddSubgroup.coe_neg];module)
      (by simp only [pair,atShift,AddSubgroup.coe_add,AddSubgroup.coe_sub,
          AddSubgroup.coe_neg];module))))

/-- Halving the first argument `k` times preserves the answer while the reflection conditions
hold. -/
theorem slot_cut (N : 3 ≤ Fintype.card I) (h : Box p z u)
    (g : Guard z u) {k : ℕ} (d : Guard (cut k z) u) :
    s.slot p z u ↔ s.slot p (cut k z) u := by
  obtain ⟨n,a,b⟩ := (((tendsto_add_atTop_nat k).eventually (s.slot_reduce N h g)).and
    (s.slot_reduce N (h.cutL k) d)).exists
  rw [cut_more] at a
  exact a.trans b.symm

/-- Halving the second argument `k` times preserves the answer while the reflection conditions
hold. -/
theorem slot_cut₂ (N : 3 ≤ Fintype.card I) (h : Box p z u)
    (g : Guard z u) {k : ℕ} (d : Guard z (cut k u)) :
    s.slot p z u ↔ s.slot p z (cut k u) :=
  (s.slot_sym N h g).trans ((s.slot_cut N h.sym g.sym d.sym).trans
    (s.slot_sym N (h.sym.cutL k) d.sym))

/-- Lemma 16: halving `z` and `u` different numbers of times preserves the answer while the
reflection conditions hold. -/
theorem slot_cuts (N : 3 ≤ Fintype.card I) (h : Box p z u)
    (g : Guard z u) {i j : ℕ} (d : Guard (cut i z) (cut j u)) :
    s.slot p z u ↔ s.slot p (cut i z) (cut j u) := by
  obtain ⟨n,a,b⟩ := (((tendsto_add_atTop_nat i).eventually (Guard.small g.nz g.nu)).and
    (Guard.small d.nz d.nu)).exists
  have r := s.slot_cut N h g a
  rw [cut_more] at r a
  exact r.trans ((s.slot_cut₂ N ((h.cutL i).cutL n) a b).trans
    (s.slot_cut N ((h.cutL i).sym.cutL j).sym d b).symm)

end Laws
end ReasonSpace.Paper
