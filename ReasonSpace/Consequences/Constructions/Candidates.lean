module

public import Mathlib.Data.Fintype.Card

@[expose] public section

/-! The labels a search may query: every listed label except the two endpoints.
The fraction search and the bisection and extension searches share this count. -/
namespace ReasonSpace.Paper.FiniteSearch
variable {I : Type*} [DecidableEq I] {a b : I}

/-- The listed labels other than the endpoints `a` and `b`. -/
def candidates (a b : I) (xs : List I) : List I :=
  xs.filter fun t => decide (a ≠ t ∧ t ≠ b)

/-- One question per remaining label in the worst case. The single decision
on creation is separate. -/
theorem candidate_count [Fintype I] (ab : a ≠ b) (xs : List I)
    (nodup : xs.Nodup) (full : ∀ i, i ∈ xs) :
    (candidates a b xs).length = Fintype.card I - 2 := by
  have e : (candidates a b xs).toFinset = Finset.univ \ {a,b} := by
    ext i
    simp [candidates,full,ne_comm (a := a)]
  rw [← List.toFinset_card_of_nodup (show (candidates a b xs).Nodup from nodup.filter _),
    e,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Finset.card_pair ab]

end ReasonSpace.Paper.FiniteSearch
