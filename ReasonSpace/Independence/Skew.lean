module

public import ReasonSpace.Independence.Three

@[expose] public section

/-! Keep the midpoint tie, varying the orientation and sense of comparison. -/
noncomputable section
namespace ReasonSpace.Paper.Independence
open Rule

/-- The squared distance after projecting onto the first two shares, which
determine the third (`coords_ne`). -/
def sqDist (p x : Point) := (x 0 - p 0)^2 + (x 1 - p 1)^2

/-- A weighted sum of the difference of squared distances and the signed area
spanned by the two alternatives as seen from `p`. The area term breaks symmetry. -/
def score (a b : ℝ) (p x y : Point) :=
  a * (sqDist p y - sqDist p x) +
    b * ((x 0 - p 0)*(y 1 - p 1) - (x 1 - p 1)*(y 0 - p 0))

/-- Prefer `x` to `y` at `p` when the score is nonnegative, on permissible questions. -/
def ranked (a b : ℝ) : Relation := restrictToQuestions (fun p x y => 0 ≤ score a b p x y)

variable (a b : ℝ)

private theorem swap (p x y : Point) : score a b p y x = -score a b p x y := by
  unfold score
  ring

private theorem rank_total : Holds (ranked a b) total := by
  intro p x y h
  rcases le_total 0 (score a b p x y) with k|k
  · exact Or.inl ⟨h,k⟩
  exact Or.inr ⟨h.rev,by dsimp only; rw [swap]; exact neg_nonneg.mpr k⟩

private theorem rank_agree : Holds (ranked a b) agreement := by
  intro p q x y _ h k j
  have avg : score a b (pair p q) x y = (score a b p x y + score a b q x y)/2 := by
    simp only [score,sqDist,pair_apply]
    ring
  refine ⟨⟨j,by dsimp only; rw [avg]; exact div_nonneg (add_nonneg h.2 k.2) (by norm_num)⟩,?_⟩
  intro t z
  apply t
  refine ⟨h.1.rev,?_⟩
  have e := z.2
  dsimp only at e ⊢
  rw [swap,avg] at e
  rw [swap]
  linarith [k.2]

private theorem rank_mid : Holds (ranked a b) balance := by
  intro x y h
  refine ⟨h,le_of_eq ?_⟩
  simp only [score,sqDist,pair_apply]
  ring

private theorem rank_stable : Holds (ranked a b) stable := by
  apply closed_stable
  intro p x
  exact isClosed_le continuous_const (by unfold score sqDist; fun_prop)

private theorem rank_affinity : Holds (ranked 1 b) affinity := by
  intro x y h _ k
  have e : score 1 b x y (pair x y) = -(3/4)*sqDist x y := by
    simp only [score,sqDist,pair_apply]
    ring
  have t := k.2
  simp only [e,sqDist] at t
  rcases coords_ne h.subject h.second h.py with g|g
  · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr g.symm),sq_nonneg (y 1 - x 1)]
  · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr g.symm),sq_nonneg (y 0 - x 0)]

/-- A determinant term gives a strict cycle around an interior subject. -/
theorem transitivity_independent : OmitsOnly (ranked 1 4) Rule.trans := by
  check_omission
  · exact restricted_domain _
  · exact rank_total _ _
  · intro h
    let p := pair O (pair A B)
    have u : Ask p A B := by unfold p; legal3 2 0 1
    have v : Ask p B O := by unfold p; legal3 0 1 2
    have w : Ask p A O := by unfold p; legal3 1 0 2
    have k := h (p := p) (x := A) (y := B) (z := O)
      ⟨u,by norm_num [p,A,B,O,score,sqDist]⟩ ⟨v,by norm_num [p,A,B,O,score,sqDist]⟩ w
    have := k.2
    norm_num [p,A,B,O,score,sqDist] at this
  · exact rank_agree _ _
  · apply separates
    all_goals norm_num [Different,near,mix,share,score,sqDist]
  · exact rank_mid _ _
  · exact rank_affinity _
  · exact rank_stable _ _

/-- Reversing squared distances preserves ties but reverses the strict
comparison between an endpoint and its midpoint. -/
theorem affinity_independent : OmitsOnly (ranked (-1) 0) affinity := by
  have sep : Holds (ranked (-1) 0) separation := by
    apply separates
    all_goals norm_num [Different,near,mix,share,score,sqDist]
  check_omission
  · exact restricted_domain _
  · exact rank_total _ _
  · intro p x y z h k g
    refine ⟨g,?_⟩
    have l := h.2
    have m := k.2
    simp only [score] at l m ⊢
    linarith
  · exact rank_agree _ _
  · exact sep
  · exact rank_mid _ _
  · intro h
    have t := mid_ask.turn.rev
    have ne : ¬ SameAnswers (ranked (-1) 0) A (pair B O) := by
      intro g
      have u : Ask A B (pair A O) := by legal3 0 1 2
      have v : Ask (pair B O) B (pair A O) := by legal3 2 1 0
      have k := g _ _ u v
      simp only [ranked,restrictToQuestions,u,v,true_and] at k
      norm_num [A,B,O,score,sqDist] at k
    exact h t ne ⟨t.rev,by norm_num [A,B,O,score,sqDist]⟩
  · exact rank_stable _ _

end ReasonSpace.Paper.Independence
