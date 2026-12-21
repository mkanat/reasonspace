module

import ReasonSpace.Language.Comparisons

/-! Check the public premises directly, without importing the numerical proof. -/
open ReasonSpace ReasonSpace.Paper ReasonSpace.Term
universe u
variable {I : Type u}

example {E : Type u} (f : E → E → E) (p : I → E) (i : I) : (point i).eval f p = p i := rfl
example {E : Type u} (f : E → E → E) (p : I → E) (x y : Term I) :
    (joint x y).eval f p = f (x.eval f p) (y.eval f p) := rfl
example (i j : I) : occurs i (point j) ↔ j = i := Iff.rfl
example (i : I) (x y : Term I) : occurs i (joint x y) ↔ occurs i x ∨ occurs i y := Iff.rfl
example (p x y : Term I) : Permitted p x y ↔
    ¬ Regroup p x ∧ ¬ Regroup p y ∧ ¬ Regroup x y ∧
    ∃ i j k, occurs i p ∧ occurs j x ∧ occurs k y ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := Iff.rfl
example (p y : Term I) : RepeatedPair p y (joint p y) := RepeatedPair.first
example (p y z : Term I) : RepeatedPair p y z → RepeatedPair p y (joint z y) := RepeatedPair.next
example (r : Answers I) (p q : Term I) : Indistinguishable r p q ↔
    ∀ x y, Permitted p x y → Permitted q x y → (r p x y ↔ r q x y) := Iff.rfl

-- A new premise in the rules must fail this check.
example (r : Term I → Term I → Term I → Prop) :
    (∀ {p x y a b c}, Regroup p a → Regroup x b → Regroup y c → r p x y → r a b c) →
    (∀ {p x y}, r p x y → Permitted p x y) →
    (∀ {p x y}, Permitted p x y → r p x y ∨ r p y x) →
    (∀ {p x y z}, r p x y → r p y z → Permitted p x z → r p x z) →
    (∀ {p q x y}, ¬ Regroup p q → r p x y → r q x y → Permitted (joint p q) x y →
      r (joint p q) x y ∧ (¬ r p y x → ¬ r (joint p q) y x)) →
    ((∃ i j k : I, i ≠ j ∧ i ≠ k ∧ j ≠ k) →
      ∀ {i j : I}, i ≠ j → ¬ Indistinguishable r (point i) (point j)) →
    (∀ {x y}, Permitted (joint x y) x y → r (joint x y) x y) →
    (∀ {x y}, Permitted x (joint x y) y → ¬ Indistinguishable r x y → ¬ r x y (joint x y)) →
    (∀ {p x y}, Permitted p x y → ¬ r p y x →
      ∃ z, RepeatedPair p y z ∧ Permitted p x z ∧ ¬ r p z x) →
    Rules r := @Rules.mk I r
