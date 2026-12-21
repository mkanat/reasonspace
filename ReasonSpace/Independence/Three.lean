module

public import ReasonSpace.Independence.Criteria

@[expose] public section

/-! Common legal tests over three labels. All the rules below still range
over arbitrary finite descriptions, including arbitrarily deep Collections. -/
noncomputable section
namespace ReasonSpace.Paper.Independence
open Rule

/-- The first label. -/
abbrev A : Point := atom 0
/-- The second label. -/
abbrev B : Point := atom 1
/-- The third label, often the subject or the far point. -/
abbrev O : Point := atom 2

/-- The first two shares determine the third. -/
theorem coords_ne {x y : Point} (hx : Valid x) (hy : Valid y) (ne : x ≠ y) :
    x 0 ≠ y 0 ∨ x 1 ≠ y 1 := by
  by_contra! h
  have a := hx.mass
  have b := hy.mass
  rw [Fin.sum_univ_three] at a b
  apply ne
  funext i
  fin_cases i
  · exact h.1
  · exact h.2
  dsimp
  linarith [h.1,h.2]

/-- Mostly `i`, with a 1/8 share of `k`. -/
def near (i k : Label) := mix (atom k) (atom i) 3

private theorem near_ask {i j k : Label} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Ask (atom i) (near i k) (near j k) := by
  have v (t : Label) : Valid (near t k) := (atom_valid k).mixed (atom_valid t) _
  have a : 0 < near i k k := by norm_num [near,mix,share,ik]
  have b : 0 < near j k j := by norm_num [near,mix,share,jk.symm]
  have c : near i k ≠ near j k := by
    intro e
    have h := congrFun e j
    norm_num [near,mix,share,ij,jk.symm] at h
  exact { subject := atom_valid _, first := v _, second := v _, px := apart _ ik a,
          py := apart _ ij b, xy := c, reps := ⟨i,k,j,pos_atom _,a,b,ik,ij,jk.symm⟩ }

/-- The subjects `atom i` and `atom j` answer the question about `near i k` and
`near j k` differently. -/
def Different (f : Relation) (i j k : Label) :=
  ¬ (f (atom i) (near i k) (near j k) ↔ f (atom j) (near i k) (near j k))

/-- A restricted relation satisfies Separation when the `near` test distinguishes each
pair of labels. -/
theorem separates (f : Relation) (a : Different f 0 1 2) (b : Different f 0 2 1)
    (c : Different f 1 2 0) : Holds (restrictToQuestions f) separation := by
  have test {i j k : Label} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      (d : Different f i j k) :
      ¬ SameAnswers (restrictToQuestions f) (atom i) (atom j) := by
    intro h
    have u := near_ask ij ik jk
    have v := (near_ask ij.symm jk ik).rev
    apply d
    simpa only [restrictToQuestions,u,v,true_and] using h _ _ u v
  have ab := test (by decide) (by decide) (by decide) a
  have ao := test (by decide) (by decide) (by decide) b
  have bo := test (by decide) (by decide) (by decide) c
  intro _ i j ne h
  fin_cases i <;> fin_cases j <;>
    first | exact ne rfl | exact ab h | exact ao h | exact bo h |
            exact ab h.symm | exact ao h.symm | exact bo h.symm

/-- Prove that a numerical question is permissible by giving its three
representatives explicitly. -/
macro "legal3 " i:term:max j:term:max k:term:max : tactic =>
  `(tactic| (
    refine ⟨?_,?_,?_,?_,?_,?_, $i, $j, $k, ?_,?_,?_,by decide,by decide,by decide⟩
    all_goals solve
      | repeat' (first | apply Valid.pairing | apply atom_valid)
      | norm_num [A,B,O,two]
      | intro e; have t := congrFun e (0 : Label); norm_num [A,B,O,two] at t
      | intro e; have t := congrFun e (1 : Label); norm_num [A,B,O,two] at t))

/-- The Collection of `A` and `pair B O` can ask about its two members. -/
theorem mid_ask : Ask (pair A (pair B O)) A (pair B O) := by legal3 1 0 2

end ReasonSpace.Paper.Independence
