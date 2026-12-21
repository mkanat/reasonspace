module

public import ReasonSpace.Representation.Theorem
public import ReasonSpace.Consequences.Decisions.Comparisons

@[expose] public section

namespace ReasonSpace.Paper
universe u v
variable {I : Type u} {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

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

private theorem shared (p : I → V) {a b d : I} (ab : a ≠ b) (ad : a ≠ d) :
    (b = d ∨ drawingAnswers p (point a) (point b) (point d)) ↔
      dist (p a) (p b) ≤ dist (p a) (p d) := by
  by_cases bd : b = d
  · subst d
    simp
  let := Fintype.ofFinite I
  have ok : Permitted (point a) (point b) (point d) :=
    (permitted_iff ..).mpr (ask_atoms ab ad bd)
  simp [bd, drawingAnswers, ok, Term.eval]

private theorem readPairs (p : I → V) (inj : Function.Injective p) (a b c d : I) :
    pairLE (drawingAnswers p) a b c d ↔ dist (p a) (p b) ≤ dist (p c) (p d) := by
  unfold pairLE
  split
  · subst b
    simp
  next ab =>
    split
    · subst d
      simp [dist_pos.mpr (inj.ne ab) |>.not_ge]
    next cd =>
      split
      · subst c
        exact shared p ab cd
      next ac =>
        split
        · subst d
          rw [dist_comm (p c)]
          exact shared p ab ac
        next ad =>
          split
          · subst c
            rw [dist_comm (p a), ← shared p (Ne.symm ab) cd, or_iff_right ad]
          next bc =>
            split
            · subst d
              rw [dist_comm (p a), dist_comm (p c), ← shared p (Ne.symm ab) bc, or_iff_right ac]
            next bd =>
              let := Fintype.ofFinite I
              have ok : Permitted (joint (point a) (point c)) (joint (point b) (point c))
                  (joint (point a) (point d)) :=
                (permitted_iff ..).mpr (ask_disjoint ab ac ad bd cd)
              simp only [drawingAnswers, ok, true_and, Term.eval, mid_dist]
              rw [midpoint_comm (p a) (p c), midpoint_comm (p a) (p d), mid_dist]
              exact div_le_div_iff_of_pos_right (by norm_num)

/-- Euclidean Representation Theorem (T1, §10 of the mathematical formalization). The rules hold exactly
when a single Euclidean drawing reproduces every answer, including ties. -/
theorem representationIff (r : Answers I) :
    Rules r ↔
      ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E),
        FiniteDimensional ℝ E ∧ Module.finrank ℝ E ≤ Nat.card I - 1 ∧
        ∃ p : I → E, Function.Injective p ∧ r = drawingAnswers p :=
  euclideanRepresentation r

/-- The local answers determine a total preorder on all label pairs,
including disjoint pairs. Every injective drawing giving those answers
induces exactly that order, ties included. -/
theorem globalOrder (r : Answers I) (h : Rules r) :
    (∀ a b c d, pairLE r a b c d ∨ pairLE r c d a b) ∧
    (∀ a b c d e f, pairLE r a b c d → pairLE r c d e f → pairLE r a b e f) ∧
    ∀ (p : I → V), Function.Injective p → r = drawingAnswers p →
      ∀ a b c d, pairLE r a b c d ↔ dist (p a) (p b) ≤ dist (p c) (p d) := by
  obtain ⟨E, g, j, _, _, p, inj, rfl⟩ := h.representation
  refine ⟨?_, ?_, ?_⟩
  · intro a b c d
    rw [readPairs p inj, readPairs p inj]
    exact le_total _ _
  · intro a b c d e f
    rw [readPairs p inj, readPairs p inj, readPairs p inj]
    exact le_trans
  · intro q hq eq
    rw [eq]
    exact readPairs q hq

end ReasonSpace.Paper
