module

public import ReasonSpace.Foundations.Questions

@[expose] public section

/-! §5. Records: finite lists of decisions about permissible questions. -/
namespace ReasonSpace.Paper
variable {I : Type*} [Fintype I]

/-- The two bits are weak preference in the named and reversed orders.
Both true encodes a tie. An entry must pass Participation. -/
structure Entry (I : Type*) [Fintype I] where
  /-- The subject of the question. -/
  subject : W I
  /-- The first alternative. -/
  first : W I
  /-- The second alternative. -/
  second : W I
  /-- The question passes Participation. -/
  legal : Ask subject first second
  /-- Whether the subject weakly favors `first` over `second`. -/
  forward : Bool
  /-- Whether the subject weakly favors `second` over `first`. -/
  backward : Bool
  /-- At least one bit is true, as totality requires. -/
  answer : forward ∨ backward

/-- The entry records the answers of `r`: each bit is the corresponding weak preference. -/
def Entry.holds (e : Entry I) (r : Weak I) :=
  (e.forward ↔ r e.subject e.first e.second) ∧ (e.backward ↔ r e.subject e.second e.first)

/-- The relation `r` agrees with every entry of the record. -/
def Fits (r : Weak I) (l : List (Entry I)) := ∀ e ∈ l, e.holds r

end ReasonSpace.Paper
