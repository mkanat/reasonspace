module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Euclidean representation from similarity comparisons

The labels are finite, but the binary descriptions have no depth bound.
Each answer compares two alternatives at one subject. The rules below
specify which questions are allowed and how their answers interact.
A global order on pairs, a distance function and a dimension are all absent
from the hypotheses. The two theorem statements are the Comparator targets.
-/

@[expose] public section

/-! §§3 and 8. Finite descriptions over the existing labels. -/
namespace ReasonSpace
universe u v

/-- A term can only mention the supplied point labels. -/
inductive Term (P : Type u) where
  /-- A single point label. -/
  | point : P → Term P
  /-- Two terms joined into one description. -/
  | joint : Term P → Term P → Term P

/-- Evaluate a term with the operation `j`, sending each point label through `p`. -/
def Term.eval {P : Type u} {E : Type v} (j : E → E → E) (p : P → E) : Term P → E
  | .point a => p a
  | .joint t u => j (t.eval j p) (u.eval j p)

end ReasonSpace

/-! Paper §31. A term is a written description. Two references to the
same participant can occupy slots in a description, but they never form a
Collection together. The rules on descriptions use no numerical weights. -/
namespace ReasonSpace.Paper
open Term
universe u
variable {I : Type u}

/-- The rewrites of written descriptions: the equivalence closure of keeping a
repeated reference, swapping, exchanging and rewriting inside a join. -/
inductive Regroup : Term I → Term I → Prop where
  /-- A description regroups into itself. -/
  | refl (x) : Regroup x x
  /-- Regrouping works in either direction. -/
  | symm {x y} : Regroup x y → Regroup y x
  /-- Two regroupings in sequence give a regrouping. -/
  | trans {x y z} : Regroup x y → Regroup y z → Regroup x z
  /-- Both sides of a join can be regrouped. -/
  | inside {x y u v} : Regroup x u → Regroup y v → Regroup (joint x y) (joint u v)
  /-- A join of a description with itself keeps that description. -/
  | keep (x) : Regroup (joint x x) x
  /-- The two sides of a join can be swapped. -/
  | swap (x y) : Regroup (joint x y) (joint y x)
  /-- The inner members of two joined pairs can be exchanged. -/
  | exchange (x y u v) :
      Regroup (joint (joint x y) (joint u v)) (joint (joint x u) (joint y v))

end ReasonSpace.Paper

/-! §§4, 8 and 9. The premises of Euclidean representation.
A description names a participant. Regrouping changes only its name. -/
namespace ReasonSpace.Paper
open Term
universe u
variable {I : Type u}

-- The library defines occurs and Term.eval in separate modules. Keep Lean's
-- matcher for this predicate separate here too, so Comparator sees the same names.
set_option bootstrap.genMatcherCode false in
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

namespace ReasonSpace.Paper
universe u v
variable {I : Type u} {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Read a drawing directly. A leaf marks its label and a branch marks the
midpoint of its two children. A forbidden question has no answer. -/
def drawingAnswers (p : I → V) : Answers I := fun a x y =>
  Permitted a x y ∧
    dist (a.eval (midpoint ℝ) p) (x.eval (midpoint ℝ) p) ≤
    dist (a.eval (midpoint ℝ) p) (y.eval (midpoint ℝ) p)

open Term
open scoped Classical

/-- Compare AB with CD from the answers alone. A repeated endpoint has
length zero. Equal or reversed pairs tie. For a shared endpoint, ask there.
Otherwise ask at AC about BC and AD. Here XY denotes a join of two leaves. -/
def pairLE (r : Answers I) (a b c d : I) : Prop :=
  if a = b then True
  else if c = d then False
  else if a = c then b = d ∨ r (point a) (point b) (point d)
  else if a = d then b = c ∨ r (point a) (point b) (point c)
  else if b = c then r (point b) (point a) (point d)
  else if b = d then r (point b) (point a) (point c)
  else r (joint (point a) (point c)) (joint (point b) (point c))
    (joint (point a) (point d))

variable [Finite I]

/-- Euclidean Representation Theorem (T1, §10 of the mathematical formalization). The rules hold exactly
when a single Euclidean drawing reproduces every answer, including ties. -/
theorem representationIff (r : Answers I) :
    Rules r ↔
      ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E),
        FiniteDimensional ℝ E ∧ Module.finrank ℝ E ≤ Nat.card I - 1 ∧
        ∃ p : I → E, Function.Injective p ∧ r = drawingAnswers p := by sorry

/-- The local answers determine a total preorder on all label pairs,
including disjoint pairs. Every injective drawing giving those answers
induces exactly that order, ties included. -/
theorem globalOrder (r : Answers I) (h : Rules r) :
    (∀ a b c d, pairLE r a b c d ∨ pairLE r c d a b) ∧
    (∀ a b c d e f, pairLE r a b c d → pairLE r c d e f → pairLE r a b e f) ∧
    ∀ (p : I → V), Function.Injective p → r = drawingAnswers p →
      ∀ a b c d, pairLE r a b c d ↔ dist (p a) (p b) ≤ dist (p c) (p d) := by sorry

end ReasonSpace.Paper
