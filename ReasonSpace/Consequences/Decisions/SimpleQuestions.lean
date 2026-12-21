module

public import ReasonSpace.Consequences.Decisions.Comparisons

@[expose] public section

/-! §34.1. The four-label counterexample of @59thProfile. -/
namespace ReasonSpace.Paper

/-- Agreement on the two kinds of questions allowed in the midpoint search.
Swapping j and k covers the reverse of the individual question. For the
Collection question we include both weak bits explicitly. -/
def SameSimple {I : Type*} [Fintype I] (s t : Laws I) : Prop :=
  ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
    (s.r (atom i) (atom j) (atom k) ↔ t.r (atom i) (atom j) (atom k)) ∧
    (s.r (atom i) (atom j) (two i k) ↔ t.r (atom i) (atom j) (two i k)) ∧
    (s.r (atom i) (two i k) (atom j) ↔ t.r (atom i) (two i k) (atom j))

namespace SimpleQuestions
open scoped Matrix

private def line (p : Fin 4 → ℤ) (i : Fin 4) : ℝ := p i

private theorem agree {p q : Fin 4 → ℤ} {s t : Laws (Fin 4)}
    (a : RepresentsAll (line p) s) (b : RepresentsAll (line q) t)
    (h : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      (|p i - p j| ≤ |p i - p k| ↔ |q i - q j| ≤ |q i - q k|) ∧
      (2 * |p i - p j| ≤ |p i - p k| ↔ 2 * |q i - q j| ≤ |q i - q k|) ∧
      (|p i - p k| ≤ 2 * |p i - p j| ↔ |q i - q k| ≤ 2 * |q i - q j|)) :
    SameSimple s t := by
  intro i j k ij ik jk
  have u := ask_atoms ij ik jk
  have v := (midpoint_questions ij ik jk).2
  rw [a.weak u,b.weak u,a.weak v,b.weak v,a.weak v.rev,b.weak v.rev]
  simp only [two,mark_pair,mark_atom,dist_left_mid,Real.dist_eq,line,
    le_div_iff₀ (by norm_num : (0:ℝ) < 2), div_le_iff₀ (by norm_num : (0:ℝ) < 2),
    mul_comm _ (2:ℝ)]
  exact_mod_cast h i j k ij ik jk

private theorem injective {p : Fin 4 → ℤ} (h : ∀ i j, p i = p j → i = j) :
    Function.Injective (line p) := by
  intro i j eq
  exact h i j (Int.cast_injective (α := ℝ) eq)

/-- Even the entire restricted language on the old labels leaves all three
answers open for one fixed permissible question comparing AB with CD. -/
theorem three_answers :
    ∃ s t r : Laws (Fin 4), SameSimple s t ∧ SameSimple t r ∧
      s.favors (two 0 2) (two 1 2) (two 0 3) ∧
      t.tie (two 0 2) (two 1 2) (two 0 3) ∧
      r.favors (two 0 2) (two 0 3) (two 1 2) := by
  have a := converse _ (injective (p := ![0,1,7,9]) (by decide))
  have b := converse _ (injective (p := ![0,1,7,8]) (by decide))
  have c := converse _ (injective (p := ![0,2,7,8]) (by decide))
  have q : Ask (two (0 : Fin 4) 2) (two 1 2) (two 0 3) :=
    ask_disjoint (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨_,_,_,agree a b (by decide),agree b c (by decide),?_⟩
  rw [a.favors q,b.tie q,c.favors q.rev]
  simp only [two,mark_pair,mark_atom,mid_dist]
  norm_num [line, Real.dist_eq,midpoint_eq_smul_add]

end SimpleQuestions
end ReasonSpace.Paper
