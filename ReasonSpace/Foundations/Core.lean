module

public import ReasonSpace.Language.Descriptions
public import Mathlib.Tactic.TypeStar

@[expose] public section

/-! §8. The algebra used to prove the regrouping criterion. -/
namespace ReasonSpace

/-- Each input has equal influence. A redundant fork just keeps its input.
Algebraically this is an idempotent, commutative and medial binary operation. -/
structure Grouping (E : Type*) where
  /-- Join two effects. -/
  j : E → E → E
  /-- A redundant fork keeps its input. -/
  idem : ∀ x, j x x = x
  /-- The order of the two inputs does not matter. -/
  comm : ∀ x y, j x y = j y x
  /-- Exchanging the inner members of two joined pairs keeps the effect. -/
  medial : ∀ a b c d, j (j a b) (j c d) = j (j a c) (j b d)

end ReasonSpace
