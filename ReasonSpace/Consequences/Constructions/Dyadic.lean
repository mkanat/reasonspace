module

public import ReasonSpace.Consequences.Constructions.Grid

@[expose] public section

/-! §36. The exact expressive power of bisection and reflection on one ruler. -/
namespace ReasonSpace.Paper

/-- Every reachable coordinate still has an integral count at all sufficiently
fine dyadic scales. This uses the same count invariant as finite descriptions. -/
private theorem ruler_count {x : ℝ} (h : Reach (fun _ : Unit => (1 : ℝ)) x) :
    (fun _ : Unit => x) ∈ tally Unit := by
  induction h with
  | origin => exact (tally Unit).zero_mem
  | unit => exact Filter.Eventually.of_forall fun n _ => ⟨2^n, by simp⟩
  | mean _ _ a b =>
    rw [midpoint_eq_smul_add,invOf_eq_inv]
    exact tally_half ((tally Unit).add_mem a b)
  | extend _ _ a b =>
    rw [two_smul]
    exact (tally Unit).sub_mem ((tally Unit).add_mem b b) a

/-- Bisection and reflection from zero and one reach exactly the signed dyadic rationals. -/
theorem Reach.iff_dyadic (x : ℝ) :
    Reach (fun _ : Unit => (1 : ℝ)) x ↔ ∃ (m : ℤ) (n : ℕ), x = m / (2:ℝ)^n := by
  constructor
  · intro h
    obtain ⟨n,g⟩ := (show ∀ᶠ n : ℕ in Filter.atTop, ∀ _ : Unit,
      ∃ m : ℤ, (m:ℝ) = 2^n * x from ruler_count h).exists
    obtain ⟨m,e⟩ := g ()
    exact ⟨m,n,(eq_div_iff (by positivity)).mpr (by rw [e,mul_comm])⟩
  rintro ⟨m,n,rfl⟩
  simpa [share,div_eq_mul_inv,mul_comm] using
    Reach.ruler (v := fun _ : Unit => (1:ℝ)) () m n

/-- Bisection and reflection from zero and one never reach one third. -/
theorem ruler_limit {x : ℝ} (g : Reach (fun _ : Unit => (1:ℝ)) x) : x ≠ 1/3 := by
  rintro rfl
  obtain ⟨m,n,e⟩ := (Reach.iff_dyadic _).mp g
  have r : (2:ℤ)^n = 3 * m := by
    have k := (div_eq_div_iff (by norm_num) (by positivity)).mp e
    rw [one_mul,mul_comm (m:ℝ)] at k
    exact_mod_cast k
  have t := congrArg Int.natAbs r
  rw [Int.natAbs_pow,Int.natAbs_mul] at t
  exact (by decide : ¬ 3 ∣ (2:ℕ)) (Nat.prime_three.dvd_of_dvd_pow (n := n) ⟨m.natAbs,t⟩)

end ReasonSpace.Paper
