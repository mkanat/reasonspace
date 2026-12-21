module

import ReasonSpace.Consequences.Decisions.Certificates
import ReasonSpace.Consequences.Constructions.Creation
import ReasonSpace.Consequences.Constructions.Steps
import ReasonSpace.Consequences.Decisions.SimpleQuestions
import ReasonSpace.Independence.Criteria

/-! Check the meanings of the predicates used in the theorem statements.
These tests are separate from the proofs and from the checks on Laws.mk. -/
open ReasonSpace.Paper
open scoped Matrix

section
variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (p : I → V) (a x y : W I) (s : Laws I)

-- Representation and its converse (§§7, 10).
example : mark p a = ∑ i, a i • p i := rfl
example : ReasonSpace.Paper.read p a x y ↔
    Ask a x y ∧ dist (mark p a) (mark p x) ≤ dist (mark p a) (mark p y) := Iff.rfl
example : RepresentsAll p s ↔ Function.Injective p ∧ s.r = ReasonSpace.Paper.read p := Iff.rfl
example (inj : Function.Injective p) : RepresentsAll p (ofDrawing p inj) := converse p inj

-- Both recorded bits and the entire matrix criterion (§§5, 29).
example : ∀ a x y : W I, Ask a x y → ∀ f b : Bool, (f ∨ b) → Entry I := @Entry.mk I _
example (r : Weak I) (e : Entry I) : e.holds r ↔
    ((e.forward ↔ r e.subject e.first e.second) ∧
     (e.backward ↔ r e.subject e.second e.first)) := Iff.rfl
example (r : Weak I) (l : List (Entry I)) : Fits r l ↔ ∀ e ∈ l, e.holds r := Iff.rfl
example (G : Matrix I I ℝ) : quad G x y = star (x-y) ⬝ᵥ G *ᵥ (x-y) := rfl
example (G : Matrix I I ℝ) : bits G a x y ↔ Ask a x y ∧ quad G a x ≤ quad G a y := Iff.rfl
example (G : Matrix I I ℝ) (l : List (Entry I)) : Certifies G l ↔
    G.PosSemidef ∧ (∀ i j : I, i ≠ j → 0 < quad G (atom i) (atom j)) ∧
    Fits (bits G) l := Iff.rfl

-- Creation (§34) adds one label and preserves every old answer.
example : keep a none = 0 := rfl
example (i : I) : keep a (some i) = a i := rfl
example (next : Laws (Option I)) : Extends s next ↔
    ∀ t x y, next.r (keep t) (keep x) (keep y) ↔ s.r t x y := Iff.rfl
example : Continues 0 s ↔ True := by rw [Continues]
example (n : ℕ) : Continues (n+1) s ↔
    ∃ next : Laws (Option I), Extends s next ∧ Continues n next := by rw [Continues]

-- The two tie decisions in the midpoint test (§33).
example : s.tie a x y ↔ s.r a x y ∧ s.r a y x := Iff.rfl
example : s.M x a y ↔ s.tie a x y ∧ s.tie x a (pair x y) := Iff.rfl
end

-- §34. The plan reads a description and the current names of its leaves.
-- Its target is fixed for every drawing before the scan takes any branch.
section
open ReasonSpace FiniteSearch
variable {I J V : Type} [Fintype I] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

example (t : Term I) (f : I → J) (p : J → V) :
    Certified p (t.eval (.pair .bisect) (fun i => .leaf (f i))) (mark (p ∘ f) (weights t)) :=
  mark_plan t f p

-- A matching pair of bits alone would allow returning arbitrary repeated
-- labels chosen according to the answer. Require all three original marks.
example (d : Display.{0} V) {u x y : W d.labels} (q : Ask u x y) :
    ∃ (e : Display.{0} V) (_ : d.History e) (i j k : e.labels),
      e.drawing i = mark d.drawing u ∧
      e.drawing j = mark d.drawing x ∧
      e.drawing k = mark d.drawing y ∧
      (d.decisions.r u x y ↔ Display.comparePoints e.decisions i j k) ∧
      (d.decisions.r u y x ↔ Display.comparePoints e.decisions i k j) :=
  d.recover_question q

example (s : Laws I) {u x y : W I} (q : Ask u x y) :
    ∃ (e : Display.{0} s.model.space) (_ : s.display.History e) (i j k : e.labels),
      e.drawing i = mark s.point u ∧
      e.drawing j = mark s.point x ∧
      e.drawing k = mark s.point y ∧
      (s.r u x y ↔ Display.comparePoints e.decisions i j k) ∧
      (s.r u y x ↔ Display.comparePoints e.decisions i k j) :=
  s.recover q

-- Only a comparison of three distinct individuals may consult the answers.
open scoped Classical in
example (s : Laws I) (i j k : I) :
    Display.comparePoints s i j k ↔
      if i = j ∨ j = k then True else if i = k then False else s.r (atom i) (atom j) (atom k) :=
  Iff.rfl

-- §34.1. Check both directions of each permitted comparison.
example (s t : Laws I) : SameSimple s t ↔
    ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
      (s.r (atom i) (atom j) (atom k) ↔ t.r (atom i) (atom j) (atom k)) ∧
      (s.r (atom i) (atom j) (two i k) ↔ t.r (atom i) (atom j) (two i k)) ∧
      (s.r (atom i) (two i k) (atom j) ↔ t.r (atom i) (two i k) (atom j)) := Iff.rfl

example : ∃ s t r : Laws (Fin 4), SameSimple s t ∧ SameSimple t r ∧
    s.favors (two 0 2) (two 1 2) (two 0 3) ∧
    t.tie (two 0 2) (two 1 2) (two 0 3) ∧
    r.favors (two 0 2) (two 0 3) (two 1 2) :=
  SimpleQuestions.three_answers
end

-- The dimensional ladder (§42). The last frame has exactly the requested rank, and
-- each step makes two successive extensions. The new ruler's ends are spelled out
-- here independently of `liftEnd`: the first fresh label is a low end and the
-- second a high end, and both old ends are kept.
section
variable {I : Type} [Fintype I] (s : Laws I) (b u : I) {D : Type} (lo hi : D → I)

example (n : ℕ) : Frame.Ladder 0 n s b u lo hi ↔ Frame s b u lo hi ∧
    Module.finrank ℝ (Submodule.span ℝ (Set.range (s.atUnit b u ∘ hi))) = n := Iff.rfl
example (k n : ℕ) : Frame.Ladder (k+1) n s b u lo hi ↔
    ∃ (w : Laws (Option I)) (z : Laws (Option (Option I))), Extends s w ∧ Extends w z ∧
      Frame.Ladder k n z (some (some b)) (some (some u))
        (fun j : Option D => j.map fun d => some (lo d))
        (fun j : Option D => some (j.map hi)) := by
  have l : Frame.liftEnd none lo = fun j : Option D => j.map fun d => some (lo d) := by
    funext j; cases j <;> rfl
  have h : Frame.liftEnd (some none) hi = fun j : Option D => some (j.map hi) := by
    funext j; cases j <;> rfl
  rw [← l, ← h]; exact Iff.rfl

-- Every label, not only the origin and unit, is normalized by the same map.
example (i : I) : s.atUnit b u i = (dist (s.point b) (s.point u))⁻¹ • (s.point i - s.point b) :=
  rfl
end

-- Independence (§44) requires the exact content of each clause individually.
-- An exhaustive match also catches any new constructor.
open ReasonSpace.Paper.Independence in
example (r : Weak (Fin 3)) (rule : Rule) : Holds r rule ↔
    match rule with
    | .domain => ∀ {p x y}, r p x y → Ask p x y
    | .total => ∀ {p x y}, Ask p x y → r p x y ∨ r p y x
    | .trans => ∀ {p x y z}, r p x y → r p y z → Ask p x z → r p x z
    | .agreement => ∀ {p q x y}, p ≠ q → r p x y → r q x y → Ask (pair p q) x y →
        r (pair p q) x y ∧ (¬ r p y x → ¬ r (pair p q) y x)
    | .separation => 3 ≤ Fintype.card (Fin 3) → ∀ {i j : Fin 3}, i ≠ j →
        ¬ SameAnswers r (atom i) (atom j)
    | .balance => ∀ {x y}, Ask (pair x y) x y → r (pair x y) x y
    | .affinity => ∀ {x y}, Ask x (pair x y) y → ¬ SameAnswers r x y → ¬ r x y (pair x y)
    | .stable => ∀ {p x y}, Ask p x y → ¬ r p y x →
        ∃ k, 0 < k ∧ Ask p x (mix p y k) ∧ ¬ r p (mix p y k) x := by
  cases rule <;> exact Iff.rfl
