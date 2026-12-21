module

public import ReasonSpace.Representation.InnerProduct.Extension

@[expose] public section

/-! §24. The reflection and exchange laws for the extended measure. -/
namespace ReasonSpace.OrderModel.Ext
variable {P G R : Type*} [Fintype P] [AddCommGroup G] [PartialOrder R]
variable {m : OrderModel G R} {e : G} {p : P → G} (f : m.Ext e p)

/-- Separate scaling for real lists: if `F (x-y) < F (x+y)`, then `F (x-n•y) ≤ F (x+n•y)`
for every natural `n`. -/
theorem compare_nat (x y : X P) (n : ℕ) :
    f.F (x+y) ≤ f.F (x-y) ∨ f.F (x-(n:ℝ) • y) ≤ f.F (x+(n:ℝ) • y) := by
  let C := fun z : X P × X P => f.F (z.1+z.2) ≤ f.F (z.1-z.2) ∨
    f.F (z.1-(n:ℝ) • z.2) ≤ f.F (z.1+(n:ℝ) • z.2)
  refine Dense.induction ((Code.dense (P := P)).prod (Code.dense (P := P)))
    (P := C) ?_ ?closed (x,y)
  case closed =>
    exact IsClosed.union (isClosed_le (f.cont.comp (continuous_fst.add continuous_snd))
      (f.cont.comp (continuous_fst.sub continuous_snd)))
      (isClosed_le (f.cont.comp (show Continuous (fun z : X P × X P => z.1-(n:ℝ) • z.2) by
          fun_prop))
        (f.cont.comp (show Continuous (fun z : X P × X P => z.1+(n:ℝ) • z.2) by fun_prop)))
  rintro ⟨u,v⟩ ⟨hu,hv⟩
  obtain ⟨a,b,h⟩ := Code.common hu hv
  have read {z : X P} (c : Code z) (k : a.n = c.n) :
      f.F (u-z) ≤ f.F (u+z) ↔ m.Sign (a.eval p) (c.eval p) := by
    rw [sub_eq_add_neg,f.read (a.add c.neg (show a.n = c.neg.n from k)),f.read (a.add c k),
        Code.add_eval a c.neg k,
      Code.add_eval,Code.neg_eval,← sub_eq_add_neg]
    exact (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr a.pos)).trans (m.compares f.st f.he _ _)
  change f.F (u+v) ≤ f.F (u-v) ∨ f.F (u-(n:ℝ) • v) ≤ f.F (u+(n:ℝ) • v)
  by_cases j : n = 0
  · simp [j]
  rcases le_total (f.F (u+v)) (f.F (u-v)) with t|t
  · exact Or.inl t
  right
  have q := (read b h).mp t
  have l := read (b.mult (n:ℤ)) h
  simp only [Int.cast_natCast,Code.mult_eval,Nat.cast_smul_eq_nsmul] at l
  rw [m.sym,m.natural _ _ j,m.sym] at l
  simpa only [Nat.cast_smul_eq_nsmul] using l.mpr q

/-- Adding a null list leaves the extended measure unchanged. -/
theorem null {x : X P} (hx : f.F x = 0) (y : X P) : f.F (y+x) = f.F y := by
  have h := f.add y x
  have k := f.add (y+x) ((-1:ℝ) • x)
  rw [f.smul,neg_one_smul,add_neg_cancel_right] at k
  rw [hx,mul_zero] at k
  linarith

/-- A tie `F (x-y) = F (x+y)` gives `F (x-n•y) ≤ F (x+n•y)` for every natural `n`. -/
theorem reflects_nat {x y : X P} (h : f.F (x-y) = f.F (x+y)) (n : ℕ) :
    f.F (x-(n:ℝ) • y) ≤ f.F (x+(n:ℝ) • y) := by
  by_cases g : f.F (x+y) = 0
  · have z : f.F x = 0 := by
      have t := f.null g (x-y)
      rw [show x-y+(x+y) = (2:ℝ) • x by module,f.smul,h,g] at t
      norm_num at t
      exact t
    rw [sub_eq_add_neg,add_comm x,add_comm x,f.null z,f.null z,← neg_one_smul ℝ,f.smul]
    norm_num
  let a := fun r : ℝ => x + r • (x+y)
  let b := fun r : ℝ => y + r • (x+y)
  have c : IsClosed {r | f.F (a r-(n:ℝ) • b r) ≤ f.F (a r+(n:ℝ) • b r)} := by
    unfold a b
    exact isClosed_le (f.cont.comp (by fun_prop)) (f.cont.comp (by fun_prop))
  have k : Set.Ioi (0:ℝ) ⊆ {r | f.F (a r-(n:ℝ) • b r) ≤ f.F (a r+(n:ℝ) • b r)} := by
    intro r hr
    change 0 < r at hr
    apply (f.compare_nat (a r) (b r) n).resolve_left
    rw [show a r+b r = (1+2*r) • (x+y) by unfold a b;module,
      show a r-b r = x-y by unfold a b;abel, f.smul, abs_of_pos (by positivity), h]
    nlinarith [(f.nonneg (x+y)).lt_of_ne (Ne.symm g)]
  have e := closure_minimal k c (show (0:ℝ) ∈ closure (Set.Ioi 0) by simp [closure_Ioi])
  simpa [a,b] using (show f.F (a 0-(n:ℝ) • b 0) ≤ f.F (a 0+(n:ℝ) • b 0) from e)

/-- Lemma 24, reflection law: a tie between `x - y` and `x + y` persists for every real
multiple of `y`. -/
theorem reflects {x y : X P} (h : f.F (x-y) = f.F (x+y)) (r : ℝ) :
    f.F (x-r • y) = f.F (x+r • y) := by
  have aux {u v : X P} (t : f.F (u-v) = f.F (u+v)) (k : ℤ) :
      f.F (u-(k:ℝ) • v) = f.F (u+(k:ℝ) • v) := by
    have pos (n : ℕ) : f.F (u-(n:ℝ) • v) = f.F (u+(n:ℝ) • v) := by
      apply le_antisymm (f.reflects_nat t n)
      have q := f.reflects_nat (x := u) (y := -v) (by rw [sub_neg_eq_add,← sub_eq_add_neg,t]) n
      rwa [smul_neg,sub_neg_eq_add,← sub_eq_add_neg] at q
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · simpa using pos n
    · rw [Int.cast_neg,Int.cast_natCast,neg_smul,sub_neg_eq_add,← sub_eq_add_neg]
      exact (pos _).symm
  refine Rat.denseRange_cast.induction_on
    (p := fun t : ℝ => f.F (x-t • y) = f.F (x+t • y)) r ?_ ?_
  · exact isClosed_eq (f.cont.comp (by fun_prop)) (f.cont.comp (by fun_prop))
  intro q
  have z : f.F ((q.den:ℝ) • x-y) = f.F ((q.den:ℝ) • x+y) := by
    have g := aux (u := y) (v := x) (by
      rw [← neg_sub x y,← neg_one_smul ℝ,f.smul,h,add_comm x];norm_num) q.den
    rw [Int.cast_natCast,add_comm y] at g
    rw [← neg_sub y,← neg_one_smul ℝ,f.smul,g];norm_num
  apply mul_left_cancel₀ (Nat.cast_pos (α := ℝ) |>.mpr q.den_pos).ne'
  rw [← f.nat,← f.nat,smul_sub,smul_add,smul_smul,Rat.cast_def,
    mul_div_cancel₀ _ (by positivity : (q.den:ℝ) ≠ 0)]
  exact aux z q.num

/-- The extended measure is even. -/
theorem neg (x : X P) : f.F (-x) = f.F x := by simpa using f.smul x (-1)

/-- The reflection law scaled: a tie between `x - y` and `x + y` persists for every real
combination `u • x ∓ v • y`. -/
theorem reflects_smul {x y : X P} (h : f.F (x-y) = f.F (x+y)) (u v : ℝ) :
    f.F (u • x - v • y) = f.F (u • x + v • y) := by
  by_cases e : u = 0
  · simp [e,f.neg]
  have k := congrArg (fun t => |u| * t) (f.reflects h (v/u))
  change |u| * _ = |u| * _ at k
  rwa [← f.smul,← f.smul,smul_sub,smul_add,smul_smul,mul_div_cancel₀ _ e] at k

/-- Lemma 24, exchange law: for lists of equal measure, exchanging the two coefficients of a
combination keeps its measure. -/
theorem swap {x y : X P} (h : f.F x = f.F y) (a b : ℝ) :
    f.F (a • x + b • y) = f.F (a • y + b • x) := by
  have k : f.F ((x+y)-(y-x)) = f.F ((x+y)+(y-x)) := by
    rw [show x+y-(y-x) = (2:ℝ) • x by module,show x+y+(y-x) = (2:ℝ) • y by module,
      f.smul,f.smul,h]
  convert f.reflects_smul k ((a+b)/2) ((a-b)/2) using 2 <;> module

end ReasonSpace.OrderModel.Ext
