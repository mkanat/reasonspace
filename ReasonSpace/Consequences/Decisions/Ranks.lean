module

public import ReasonSpace.Representation.Euclidean
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-! §30. Realize any symmetric ranking of pairs of distinct points by distances. -/

noncomputable section
namespace ReasonSpace
open scoped RealInnerProductSpace

/-- §30. This is a different construction from the text, which perturbs equal squared
distances to `1 + εr`. A private coordinate for each point gives independence. A
shared coordinate for each edge controls just its two endpoints' inner
product. The private coordinates equalize the norms. -/
theorem all_orders {P : Type*} [Fintype P] (r : P → P → ℝ) (sym : ∀ i j, r i j = r j i) :
    ∃ p : P → EuclideanSpace ℝ (P ⊕ (P × P)), AffineIndependent ℝ p ∧
      ∀ i j k l, i ≠ j → k ≠ l →
        (dist (p i) (p j) ≤ dist (p k) (p l) ↔ r i j ≤ r k l) := by
  classical
  let w (e : P × P) := Real.exp (-r e.1 e.2)
  let edge (i : P) (e : P × P) := if i = e.1 ∨ i = e.2 then w e else 0
  let C := 1 + ∑ e, w e ^ 2
  let c (i : P) := C - ∑ e, edge i e ^ 2
  have pos (i : P) : 0 < c i := by
    apply sub_pos.mpr
    have k : ∑ e, edge i e ^ 2 ≤ ∑ e, w e ^ 2 := by
      apply Finset.sum_le_sum
      intro e _
      unfold edge
      split <;> simp [sq_nonneg]
    unfold C
    linarith
  let p (i : P) : EuclideanSpace ℝ (P ⊕ (P × P)) :=
    WithLp.toLp 2 (Sum.elim (fun j => if i = j then Real.sqrt (c i) else 0) (edge i))
  have coord (i j : P) : (p i).ofLp (.inl j) = if i = j then Real.sqrt (c i) else 0 := rfl
  have ip (i j : P) : ⟪p i,p j⟫ =
      (∑ a, (p i).ofLp (.inl a) * (p j).ofLp (.inl a)) + ∑ e, edge i e * edge j e := by
    rw [PiLp.inner_apply,Fintype.sum_sum_type]
    simp only [Real.inner_apply]
    rfl
  have norm (i : P) : ‖p i‖^2 = C := by
    rw [← real_inner_self_eq_norm_sq,ip]
    have a (j : P) : (p i).ofLp (.inl j) * (p i).ofLp (.inl j) = if i = j then c i else 0 := by
      rw [coord];split <;> simp [← sq,Real.sq_sqrt (pos i).le]
    simp only [a,Finset.sum_ite_eq,Finset.mem_univ,ite_true,← sq]
    exact sub_add_cancel _ _
  have dot (i j : P) (ne : i ≠ j) : ⟪p i,p j⟫ = 2 * Real.exp (-r i j)^2 := by
    have a (k : P) : (p i).ofLp (.inl k) * (p j).ofLp (.inl k) = 0 := by
      rw [coord,coord]; by_cases h : i = k
      · subst k; simp [Ne.symm ne]
      · simp [h]
    have b (e : P × P) : edge i e * edge j e =
        (if e = (i,j) then w (i,j)^2 else 0) + (if e = (j,i) then w (j,i)^2 else 0) := by
      obtain ⟨u,v⟩ := e
      simp only [edge,Prod.mk.injEq,sq]
      split_ifs <;> grind
    rw [ip]
    simp only [a,b,Finset.sum_const_zero,zero_add,Finset.sum_add_distrib,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    simp [w,sym j i,two_mul]
  refine ⟨p,LinearIndependent.affineIndependent ℝ ?_,?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g h i
    have t := congrArg (fun x : EuclideanSpace ℝ (P ⊕ P × P) => ⟪x,EuclideanSpace.single
      (.inl i) (1:ℝ)⟫) h
    simp [sum_inner,EuclideanSpace.inner_single_right,coord] at t
    exact t.resolve_right (Real.sqrt_pos.mpr (pos i)).ne'
  · intro i j k l ij kl
    rw [← dist_sq_le,dist_eq_norm,dist_eq_norm,norm_sub_sq_real,norm_sub_sq_real,
      norm,norm,norm,norm,dot i j ij,dot k l kl]
    have e := pow_le_pow_iff_left₀ (Real.exp_pos (-r k l)).le (Real.exp_pos (-r i j)).le
      (by decide : (2:ℕ) ≠ 0)
    rw [Real.exp_le_exp,neg_le_neg_iff] at e
    rw [← e]
    constructor <;> intro h <;> linarith

end ReasonSpace
