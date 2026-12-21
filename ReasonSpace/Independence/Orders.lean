module

public import ReasonSpace.Independence.Three

@[expose] public section

/-! Two orders on the same pair of squared coordinate differences. -/
noncomputable section
namespace ReasonSpace.Paper.Independence
open Rule

/-- The squared distance from `p` to `x` in the coordinate `i`, minus that to `y`. -/
def gap (p x y : Point) (i : Label) := (x i - p i)^2 - (y i - p i)^2

/-- Both gaps are nonpositive. -/
def both (a b : ℝ) := a ≤ 0 ∧ b ≤ 0
/-- The lexicographic order: `(a, b) ≤ (0, 0)` comparing `a` first. -/
def firstThenSecond (a b : ℝ) := a < 0 ∨ (a = 0 ∧ b ≤ 0)

/-- A comparison closed under addition and halving that never holds for a
nonzero pair of nonnegative gaps. -/
structure Cone (K : ℝ → ℝ → Prop) : Prop where
  /-- Adding two passing pairs of gaps gives a passing pair. -/
  add : ∀ {a b c d}, K a b → K c d → K (a+c) (b+d)
  /-- The comparison is invariant under halving both gaps. -/
  half : ∀ a b, K (a/2) (b/2) ↔ K a b
  /-- Two zero gaps pass. -/
  zero : K 0 0
  /-- Nonnegative gaps with one positive never pass. -/
  positive : ∀ {a b}, 0 ≤ a → 0 ≤ b → 0 < a ∨ 0 < b → ¬K a b

/-- Prefer `x` to `y` at `p` when the pair of gaps passes `K`, on permissible questions. -/
def compareBy (K : ℝ → ℝ → Prop) : Relation :=
  restrictToQuestions (fun p x y => K (gap p x y 0) (gap p x y 1))

namespace Cone
variable {K : ℝ → ℝ → Prop} (h : Cone K)
include h

/-- A cone comparison satisfies Transitivity. -/
theorem chain : Holds (compareBy K) Rule.trans := by
  intro p x y z u v g
  have e (i : Label) : gap p x z i = gap p x y i + gap p y z i := by unfold gap; ring
  refine ⟨g,?_⟩
  simp only [e]
  exact h.add u.2 v.2

/-- A cone comparison satisfies Agreement. -/
theorem agree : Holds (compareBy K) agreement := by
  intro p q x y _ u v g
  have e (i : Label) : gap (pair p q) x y i = (gap p x y i + gap q x y i)/2 := by
    simp only [gap,pair_apply]; ring
  refine ⟨⟨g,?_⟩,?_⟩
  · simp only [e,h.half]
    exact h.add u.2 v.2
  intro t k
  have l := k.2
  have f (i : Label) : gap (pair p q) y x i = (gap p y x i + gap q y x i)/2 := by
    simp only [gap,pair_apply]; ring
  simp only [f,h.half] at l
  have r := h.add l v.2
  have m (i : Label) : gap p y x i + gap q y x i + gap q x y i = gap p y x i := by
    unfold gap; ring
  rw [m,m] at r
  exact t ⟨u.1.rev,r⟩

/-- A cone comparison satisfies Balance. -/
theorem tie : Holds (compareBy K) balance := by
  intro x y q
  have e (i : Label) : gap (pair x y) x y i = 0 := by simp only [gap,pair_apply]; ring
  exact ⟨q,by simpa only [e] using h.zero⟩

/-- A cone comparison satisfies Affinity. -/
theorem strict : Holds (compareBy K) affinity := by
  intro x y q _ k
  have e (i : Label) : gap x y (pair x y) i = 3/4 * (y i - x i)^2 := by
    simp only [gap,pair_apply]; ring
  have t := k.2
  simp only [e] at t
  apply h.positive (by positivity) (by positivity) _ t
  rcases coords_ne q.subject q.second q.py with ne|ne
  · exact Or.inl (mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne.symm)))
  exact Or.inr (mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne.symm)))

end Cone

/-- Requiring both squared coordinate differences to be no larger breaks only totality.
At `O`, neither `A` nor `B` is weakly favored over the other. -/
theorem totality_independent : OmitsOnly (compareBy both) total := by
  have c : Cone both := by
    constructor
    · exact fun x y => ⟨add_nonpos x.1 y.1,add_nonpos x.2 y.2⟩
    · intro a b; simp [both,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    · exact ⟨le_rfl,le_rfl⟩
    · rintro a b _ _ (x|x) t
      · exact x.not_ge t.1
      exact x.not_ge t.2
  check_omission
  · exact restricted_domain _
  · intro h
    have q : Ask O A B := by legal3 2 0 1
    rcases h q with t|t <;> have := t.2 <;> norm_num [both,gap,O,A,B] at this
  · exact c.chain
  · exact c.agree
  · apply separates
    all_goals norm_num [Different,near,mix,share,both,gap]
  · exact c.tie
  · exact c.strict
  · apply closed_stable
    intro p x
    exact (isClosed_le (show Continuous (fun y => gap p y x 0) by unfold gap; fun_prop)
      continuous_const).inter
      (isClosed_le (show Continuous (fun y => gap p y x 1) by unfold gap; fun_prop)
        continuous_const)

/-- The lexicographic comparison breaks only Stability. At `O`, `pair A O` is strictly favored
over `pair A B`, yet every mix of `O` toward `pair A B` wins on the first coordinate. -/
theorem stability_independent : OmitsOnly (compareBy firstThenSecond) stable := by
  have c : Cone firstThenSecond := by
    constructor
    · rintro a b c d (u|⟨u,v⟩) (w|⟨w,t⟩)
      · exact Or.inl (add_neg u w)
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
      exact Or.inr ⟨by linarith,add_nonpos v t⟩
    · intro a b; simp [firstThenSecond,div_le_iff₀ (by norm_num : (0:ℝ) < 2),
        div_lt_iff₀ (by norm_num : (0:ℝ) < 2)]
    · exact Or.inr ⟨rfl,le_rfl⟩
    · rintro a b u v (p|p) (t|⟨t,g⟩) <;> linarith
  check_omission
  · exact restricted_domain _
  · intro p x y q
    have rev (i : Label) : gap p y x i = -gap p x y i := by unfold gap;ring
    rcases lt_trichotomy (gap p x y 0) 0 with a|a|a
    · exact Or.inl ⟨q,Or.inl a⟩
    · rcases le_total (gap p x y 1) 0 with b|b
      · exact Or.inl ⟨q,Or.inr ⟨a,b⟩⟩
      exact Or.inr ⟨q.rev,Or.inr ⟨by rw [rev,a,neg_zero],by rw [rev];exact neg_nonpos.mpr b⟩⟩
    exact Or.inr ⟨q.rev,Or.inl (by rw [rev];exact neg_neg_of_pos a)⟩
  · exact c.chain
  · exact c.agree
  · apply separates
    all_goals norm_num [Different,near,mix,share,firstThenSecond,gap]
  · exact c.tie
  · exact c.strict
  · intro h
    have q : Ask O (pair A O) (pair A B) := by legal3 2 0 1
    have strict : ¬compareBy firstThenSecond O (pair A B) (pair A O) := by
      intro g
      have := g.2
      norm_num [firstThenSecond,gap,O,A,B] at this
    obtain ⟨k,_,ask,ne⟩ := h q strict
    apply ne
    refine ⟨ask.rev,Or.inl ?_⟩
    have pos := share_pos k
    have le : share k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    norm_num [gap,mix,A,B,O]
    nlinarith [mul_le_mul_of_nonneg_left le pos.le]

end ReasonSpace.Paper.Independence
