module

public import ReasonSpace.Language.Descriptions

@[expose] public section

/-! §§4, 8 and 9. The premises of Euclidean representation.
A description names a participant. Regrouping changes only its name. -/
namespace ReasonSpace.Paper
open Term
universe u
variable {I : Type u}

/-- The label occurs at a leaf of the description. -/
def occurs (i : I) : Term I → Prop
  | point j => j = i
  | joint x y => occurs i x ∨ occurs i y

/-- Participation requires distinct participants and three distinct labels,
one drawn from each description. -/
def Permitted (p x y : Term I) : Prop :=
  ¬ Regroup p x ∧ ¬ Regroup p y ∧ ¬ Regroup x y ∧
    ∃ i j k, occurs i p ∧ occurs j x ∧ occurs k y ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k

/-- Pair the subject with the alternative, then keep pairing the result
with that alternative. Each derivation ends after finitely many pairings. -/
inductive RepeatedPair (p y : Term I) : Term I → Prop where
  /-- The first pairing. -/
  | first : RepeatedPair p y (joint p y)
  /-- One more pairing. -/
  | next {z} : RepeatedPair p y z → RepeatedPair p y (joint z y)

/-- The answer `r p x y` says that p is at least as similar to x as to y.
Reversing x and y gives the other half of the answer. -/
abbrev Answers (I : Type u) := Term I → Term I → Term I → Prop

/-- Both subjects agree on every question that they can both answer. -/
def Indistinguishable (r : Answers I) (p q : Term I) : Prop :=
  ∀ x y, Permitted p x y → Permitted q x y → (r p x y ↔ r q x y)

/-- The rules for a complete system of answers on finite descriptions. -/
structure Rules (r : Answers I) : Prop where
  /-- §8. Uniqueness of Collections allows substitution in every role. -/
  regroup : ∀ {p x y a b c}, Regroup p a → Regroup x b → Regroup y c → r p x y → r a b c
  /-- Only permissible questions have answers. -/
  domain : ∀ {p x y}, r p x y → Permitted p x y
  /-- Universal Similarity. Both directions hold at a tie. -/
  total : ∀ {p x y}, Permitted p x y → r p x y ∨ r p y x
  /-- Transitivity applies when the concluding question is permissible. -/
  trans : ∀ {p x y z}, r p x y → r p y z → Permitted p x z → r p x z
  /-- Agreement. Swapping the members covers strict preference by the second. -/
  agreement : ∀ {p q x y}, ¬ Regroup p q → r p x y → r q x y → Permitted (joint p q) x y →
    r (joint p q) x y ∧ (¬ r p y x → ¬ r (joint p q) y x)
  /-- Separation applies once three distinct labels exist. -/
  separation : (∃ i j k : I, i ≠ j ∧ i ≠ k ∧ j ≠ k) →
    ∀ {i j : I}, i ≠ j → ¬ Indistinguishable r (point i) (point j)
  /-- Balance. Applying this in both orders gives a tie. -/
  balance : ∀ {x y}, Permitted (joint x y) x y → r (joint x y) x y
  /-- Affinity requires distinguishable members. -/
  affinity : ∀ {x y}, Permitted x (joint x y) y → ¬ Indistinguishable r x y → ¬ r x y (joint x y)
  /-- Stability requires a permissible question at some positive finite step. -/
  stable : ∀ {p x y}, Permitted p x y → ¬ r p y x →
    ∃ z, RepeatedPair p y z ∧ Permitted p x z ∧ ¬ r p z x

end ReasonSpace.Paper
