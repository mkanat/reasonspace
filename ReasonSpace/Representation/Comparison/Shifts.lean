module

public import ReasonSpace.Foundations.Questions

@[expose] public section

/-! §13. Changes between lists and small shifts of a full list. -/
noncomputable section
namespace ReasonSpace.Paper
open Filter Topology
variable {I : Type*} [Fintype I]

/-- Changes of a list that keep a power-of-two denominator and total mass. -/
def shifts (I : Type*) [Fintype I] : AddSubgroup (W I) where
  carrier := {v | v ∈ tally I ∧ ∑ i, v i = 0}
  zero_mem' := ⟨(tally I).zero_mem,by simp⟩
  add_mem' := fun a b => ⟨(tally I).add_mem a.1 b.1,by simp [Finset.sum_add_distrib,a.2,b.2]⟩
  neg_mem' := fun a => ⟨(tally I).neg_mem a.1,by simp [a.2]⟩

/-- The group of changes between valid lists. -/
abbrev G (I : Type*) [Fintype I] := ↥(shifts I)
variable {p q : W I} {x y : G I}

/-- The change from `q` to `p`. -/
def diff (a : Valid p) (b : Valid q) : G I :=
  ⟨p-q,(tally I).sub_mem a.count b.count,by simp [Finset.sum_sub_distrib,a.mass,b.mass]⟩

theorem diff_eq (a : Valid p) (b : Valid q) : (diff a b).val = p-q := rfl

/-- Half of a change. -/
def half (x : G I) : G I :=
  ⟨(2:ℝ)⁻¹ • x.val,tally_half x.property.1,by
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,x.property.2,mul_zero]⟩

@[simp] theorem half_val (x : G I) : (half x).val = (2:ℝ)⁻¹ • x.val := rfl
@[simp] theorem half_double (x : G I) : half (x+x) = x := by
  ext1; simp only [half_val,AddSubgroup.coe_add];module

/-- The change `x` halved `n` times. -/
def cut (n : ℕ) (x : G I) := half^[n] x
@[simp] theorem cut_zero (x : G I) : cut 0 x = x := rfl
theorem cut_succ (n : ℕ) (x : G I) : cut (n+1) x = half (cut n x) := Function.iterate_succ_apply' ..
@[simp] theorem cut_one (x : G I) : cut 1 x = half x := rfl
/-- The entries of `cut n x` are those of `x` scaled by `2^-n`. -/
theorem cut_val (n : ℕ) (x : G I) : (cut n x).val = share n • x.val := by
  induction n with
  | zero => simp [share]
  | succ k ih => rw [cut_succ,half_val,ih,smul_smul];simp [share,pow_succ']
theorem cut_add (n : ℕ) (x y : G I) : cut n (x+y) = cut n x + cut n y := by
  ext1; simp [cut_val,smul_add]
theorem cut_neg (n : ℕ) (x : G I) : cut n (-x) = -cut n x := by ext1;simp [cut_val]
theorem cut_nat (n k : ℕ) (x : G I) : cut n (k • x) = k • cut n x := by
  ext1;simp [cut_val,smul_comm]
theorem cut_sub (n : ℕ) (x y : G I) : cut n (x-y) = cut n x - cut n y := by
  rw [sub_eq_add_neg,cut_add,cut_neg,sub_eq_add_neg]
theorem cut_more (n m : ℕ) (x : G I) : cut (n+m) x = cut n (cut m x) :=
  Function.iterate_add_apply ..
/-- Nested halvings flatten into one. This is the normalizing direction of `cut_more`. -/
theorem cut_cut (n m : ℕ) (x : G I) : cut n (cut m x) = cut (n+m) x := (cut_more n m x).symm
/-- Halving commutes with repeated halving. -/
theorem cut_half (n : ℕ) (x : G I) : cut n (half x) = half (cut n x) :=
  (cut_more n 1 x).symm.trans (cut_succ n x)
/-- Halving the same number of times is injective on changes. -/
theorem cut_inj (n : ℕ) : Function.Injective (cut n (I := I)) := by
  intro a b e
  apply Subtype.ext
  have g := congrArg Subtype.val e
  rw [cut_val,cut_val] at g
  exact smul_right_injective _ (share_pos n).ne' g

@[simp] theorem cut_of_zero (n : ℕ) : cut n (0 : G I) = 0 := by ext1;simp [cut_val]

@[simp] theorem cut_eq_zero {n : ℕ} : cut n x = 0 ↔ x = 0 :=
  ⟨fun h => cut_inj n (h.trans (cut_of_zero n).symm),fun h => by rw [h,cut_of_zero]⟩

theorem cut_ne (n : ℕ) (h : x ≠ 0) : cut n x ≠ 0 := mt cut_eq_zero.mp h

/-- Doubling `cut n x` a total of `n` times recovers `x`. -/
theorem cut_double (n : ℕ) (x : G I) : (2^n:ℕ) • cut n x = x := by
  ext1; simp only [AddSubgroup.coe_nsmul,cut_val,← Nat.cast_smul_eq_nsmul ℝ,share]
  push_cast;rw [smul_smul,inv_pow,mul_inv_cancel₀ (by positivity),one_smul]

/-- Repeated halving of a change tends to the zero change. -/
theorem tendsto_cut (x : G I) : Tendsto (fun n => (cut n x).val) atTop (𝓝 0) := by
  simpa [cut_val] using share_tendsto.smul (tendsto_const_nhds (x := x.val))

/-- The list `p` moved by the change `v`. -/
def atShift (p : W I) (v : G I) := p + v.val
@[simp] theorem atShift_zero (p : W I) : atShift p 0 = p := by simp [atShift]
theorem atShift_add (p : W I) (v w : G I) : atShift (atShift p v) w = atShift p (v+w) := by
  simp [atShift,add_assoc]
theorem atShift_inj (p : W I) : Function.Injective (atShift p) :=
  fun _ _ e => Subtype.ext (add_left_cancel e)
theorem atShift_ne (p : W I) (ne : x ≠ 0) : atShift p x ≠ p :=
  ((atShift_inj p).ne ne).trans_eq (atShift_zero p)
/-- Shifting a Collection shifts both members. -/
theorem atShift_pair (p q : W I) (x : G I) :
    atShift (pair p q) x = pair (atShift p x) (atShift q x) := by
  unfold pair atShift; module
/-- Opposite shifts of a list average back to the list. -/
theorem pair_atShift_neg (p : W I) (x : G I) : pair (atShift p x) (atShift p (-x)) = p := by
  simp only [pair,atShift,AddSubgroup.coe_neg]; module
theorem at_diff (a : Valid p) (b : Valid q) : atShift q (diff a b) = p := by
  simp [atShift,diff_eq]
/-- Shifting by a change halved `n` times is mixing the shifted list `n` times toward the base. -/
theorem atShift_cut (q : W I) (v : G I) (n : ℕ) : atShift q (cut n v) = mix (atShift q v) q n := by
  simp [atShift,cut_val,mix]
/-- Mixing the base `k` times toward a shifted list shifts it by the change less its `k`-fold
halving. -/
theorem mix_atShift (q : W I) (v : G I) (k : ℕ) :
    mix q (atShift q v) k = atShift q (v - cut k v) := by
  simp only [mix,atShift,AddSubgroup.coe_sub,cut_val]; module

/-- A full list stays full after a shift by any sufficiently halved change. -/
theorem Full.shift (a : Full p) (x : G I) :
    ∀ᶠ n in atTop, Full (atShift p (cut n x)) := by
  have l : Tendsto (fun n => atShift p (cut n x)) atTop (𝓝 p) := by
    simpa [atShift] using (tendsto_const_nhds (x := p)).add (tendsto_cut x)
  have h : ∀ᶠ n in atTop, ∀ i, 0 < atShift p (cut n x) i :=
    eventually_all.mpr fun i => ((tendsto_pi_nhds.mp l) i).eventually (lt_mem_nhds (a.pos i))
  filter_upwards [h] with n hn
  exact ⟨⟨(tally I).add_mem a.count (cut n x).property.1,
    by simp [atShift,Finset.sum_add_distrib,a.mass,(cut n x).property.2],fun i => (hn i).le⟩,hn⟩

/-- Repeated halving of a change eventually avoids any given nonzero change. -/
theorem cut_avoid (x : G I) (hy : y ≠ 0) : ∀ᶠ n in atTop, cut n x ≠ y := by
  have e : y.val ≠ 0 := fun h => hy (Subtype.ext h)
  filter_upwards [(tendsto_cut x).eventually (eventually_ne_nhds e.symm)] with n hn
  exact fun h => hn (congrArg Subtype.val h)

/-- The lists `mix q p n`, moving from the full list `p` toward the valid list `q`, are eventually
full. -/
theorem Full.back (a : Full p) (b : Valid q) :
    ∀ᶠ n in atTop, Full (mix q p n) := by
  simpa only [atShift_cut,at_diff] using a.shift (diff b a.toValid)

end ReasonSpace.Paper
