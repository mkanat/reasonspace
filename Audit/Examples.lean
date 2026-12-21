module

import ReasonSpace.Consequences.Constructions.Thirds
import ReasonSpace.Consequences.Constructions.Fractions
import ReasonSpace.Consequences.Constructions.Dyadic
import ReasonSpace.Consequences.Decisions.RationalWitness
meta import ReasonSpace.Consequences.Constructions.FiniteSearch
meta import ReasonSpace.Consequences.Constructions.Fractions
meta import ReasonSpace.Consequences.Decisions.RationalWitness

/-! Regression tests for the ruler, one-tie construction and rational checker. -/
open ReasonSpace ReasonSpace.Paper ReasonSpace.Paper.RationalWitness

example (x : ℝ) : Reach (fun _ : Unit => (1:ℝ)) x ↔
    ∃ (m : ℤ) (n : ℕ), x = m / (2:ℝ)^n := Reach.iff_dyadic x

example {I : Type} [Fintype I] (s : Laws I) (f : Fraction) {a b : I} (ab : a ≠ b) :
    (∃! t, a ≠ t ∧ t ≠ b ∧ f.test s a t b) ∨
    ∃ next : Laws (Option I), Extends s next ∧ f.test next (some a) none (some b) :=
  f.possible s ab

private def line (r : ℚ) : Fin 3 → Fin 1 → ℚ := ![![0],![r],![1]]

private def fractionTie (f : Fraction) : Decision (Fin 3) :=
  let q := f.question 0 1 2
  ⟨q.1,q.2,.joint q.1 q.2,.eq⟩

private def third : Fraction := ⟨1,3,by decide,by decide,by decide⟩
private def twoFifths : Fraction := ⟨2,5,by decide,by decide,by decide⟩
private def closer : Decision (Fin 3) := ⟨.point 1,.point 0,.point 2,.lt⟩
private def farther : Decision (Fin 3) := ⟨.point 1,.point 2,.point 0,.gt⟩

-- Accept the third and both strict comparisons, two fifths, a negative
-- fraction and a fraction beyond the unit.
#guard check (line (1/3)) [fractionTie third,closer,farther]
#guard check (line (2/5)) [fractionTie twoFifths]
#guard check (line (-2/3)) [fractionTie ⟨-2,3,by decide,by decide,by decide⟩]
#guard check (line (7/4)) [fractionTie ⟨7,4,by decide,by decide,by decide⟩]

-- Reject a false tie, coincident labels, a question without three
-- representatives and identical alternatives written in different orders.
#guard !check (line (1/3)) [closer,fractionTie twoFifths]
#guard !check (line 0) []
#guard !check (line (1/2)) [⟨.point 0,.point 1,.joint (.point 0) (.point 1),.gt⟩]
#guard !check (line (1/2)) [⟨.point 1,.joint (.point 0) (.point 2),.joint (.point 2) (.point 0),.eq⟩]

-- The fraction search reuses a matching label or reports that none matches.
private def scan (r : ℚ) := twoFifths.search (0 : Fin 3) 2 [0,1,2] fun z x y =>
  accepts (line r) ⟨z,x,y,.eq⟩
#guard scan (2/5) == some 1
#guard scan (1/3) == none

-- The two-question scan skips endpoints and requires both ties.
private def tree := FiniteSearch.scan .bisect (0 : Fin 4) 3 (by decide) [0,1,2,3]
#guard tree.bound == 4
#guard tree.run (fun q => (true, q.t == 2)) == some 2
#guard tree.run (fun _ => (false,true)) == none

-- The endpoints alone give a zero-question scan.
private def emptyScan := FiniteSearch.scan .bisect (0 : Fin 2) 1 (by decide) [1,0]
#guard emptyScan.bound == 0
#guard emptyScan.run (fun _ => (true,true)) == none

-- Accept the comparisons of a square.
#guard check ![![0,0],![1,0],![0,1],![1,1]]
  [⟨.point 0,.point 1,.point 2,.eq⟩,⟨.point 1,.point 0,.point 2,.lt⟩]
