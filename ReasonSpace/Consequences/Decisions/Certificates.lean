module

public import ReasonSpace.Consequences.Decisions.Comparisons
public import ReasonSpace.Consequences.Decisions.Records
public import ReasonSpace.Consequences.Decisions.Ranks
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

/-! §§14, 28–30. Certificates use the matrix indexed by the existing
labels. The comparison bits need only be checked on the given entries. -/
noncomputable section
namespace ReasonSpace.Paper
open scoped Matrix RealInnerProductSpace
variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {s : Laws I} {p : I → V} {t x y z : W I}

/-- §14. Tied alternatives are interchangeable: against a third alternative `z`, the
subject `t` answers the same for `x` as for `y` in both orders. -/
theorem Laws.substitute (s : Laws I) (a : s.tie t x y) (b : Ask t x z) (c : Ask t y z) :
    (s.r t x z ↔ s.r t y z) ∧ (s.r t z x ↔ s.r t z y) :=
  ⟨⟨fun h => s.trans a.2 h c,fun h => s.trans a.1 h b⟩,
    ⟨fun h => s.trans h a.1 c.rev,fun h => s.trans h a.2 b.rev⟩⟩

/-- Among finitely many pairwise permissible alternatives, one is weakly preferred by the
subject `t` to every other. The induction uses only Universal Similarity and
Transitivity, not the representation. -/
theorem Laws.most (s : Laws I) (l : Finset (W I)) (u : l.Nonempty)
    (g : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → Ask t x y) :
    ∃ x ∈ l, ∀ y ∈ l, x ≠ y → s.r t x y := by
  classical
  induction l using Finset.induction_on with
  | empty => exact absurd u Finset.not_nonempty_empty
  | insert a l na ih =>
    rcases l.eq_empty_or_nonempty with rfl | ne
    · exact ⟨a,by simp,fun y hy d => absurd (by simpa using hy) (Ne.symm d)⟩
    obtain ⟨m,hm,k⟩ := ih ne fun x hx y hy => g x (by simp [hx]) y (by simp [hy])
    have am : a ≠ m := fun e => na (e ▸ hm)
    rcases s.total (g a (by simp) m (by simp [hm]) am) with h | h
    · -- The newcomer wins against the old winner, hence against every old member.
      refine ⟨a,by simp,fun y hy d => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact absurd rfl d
      by_cases ym : m = y
      · exact ym ▸ h
      exact s.trans h (k y hy ym) (g a (by simp) y (by simp [hy]) d)
    · refine ⟨m,by simp [hm],fun y hy d => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact h
      exact k y hy d

/-- §28, Figure 4. Three labels cannot each strictly prefer the next label over the
third one in a cycle. -/
theorem Laws.no_cycle (s : Laws I) (a b c : I)
    (x : s.favors (atom a) (atom b) (atom c))
    (y : s.favors (atom b) (atom c) (atom a)) :
    ¬s.favors (atom c) (atom a) (atom b) := by
  intro z
  obtain ⟨V,gr,ip,_,_,p,h⟩ := s.representation
  rw [h.favors (s.domain x.1)] at x
  rw [h.favors (s.domain y.1)] at y
  rw [h.favors (s.domain z.1)] at z
  rw [dist_comm _ (mark p (atom a))] at y
  rw [dist_comm,dist_comm (mark p (atom c))] at z
  exact (x.trans z).not_ge y.le

/-- The squared length of `x - y` in the form given by `G`. -/
def quad (G : Matrix I I ℝ) (x y : W I) := star (x-y) ⬝ᵥ G *ᵥ (x-y)

/-- The form given by the Gram matrix of a drawing measures squared distances between marks. -/
theorem gram_quad (p : I → V) (x y : W I) :
    quad (Matrix.gram ℝ p) x y = dist (mark p x) (mark p y)^2 := by
  rw [quad,Matrix.star_dotProduct_gram_mulVec,real_inner_self_eq_norm_sq,dist_eq_norm]
  simp only [mark,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]

/-- The weak answers predicted by the form `G` on permissible questions. -/
def bits (G : Matrix I I ℝ) : Weak I :=
  fun a x y => Ask a x y ∧ quad G a x ≤ quad G a y

/-- The Gram matrix of a drawing predicts exactly the drawing's own answers. -/
theorem gram_bits (p : I → V) : bits (Matrix.gram ℝ p) = read p := by
  funext a x y
  simp [bits,gram_quad,read,Predict,dist_sq_le]

/-- `G` is a positive semidefinite matrix on the labels that separates distinct
labels and predicts both bits of every entry in the list. -/
def Certifies (G : Matrix I I ℝ) (l : List (Entry I)) :=
  G.PosSemidef ∧ (∀ i j : I, i ≠ j → 0 < quad G (atom i) (atom j)) ∧ Fits (bits G) l

/-- §29. A finite record extends to a complete system of laws exactly when a
matrix indexed by the given labels certifies it. -/
theorem certificate (l : List (Entry I)) :
    (∃ s : Laws I, Fits s.r l) ↔ ∃ G : Matrix I I ℝ, Certifies G l := by
  constructor
  · rintro ⟨s,g⟩
    obtain ⟨V,gr,ip,_,_,p,h⟩ := s.representation
    refine ⟨_,Matrix.posSemidef_gram ℝ p,?_,by rwa [gram_bits,← h.2]⟩
    intro i j d
    rw [gram_quad,mark_atom,mark_atom]
    exact sq_pos_of_pos (dist_pos.mpr (h.1.ne d))
  rintro ⟨G,pos,ne,g⟩
  obtain ⟨p,rfl⟩ := vectors pos
  have inj : Function.Injective p := by
    intro i j e
    by_contra d
    have w := ne i j d
    simp [gram_quad,e] at w
  rw [gram_bits] at g
  exact ⟨ofDrawing p inj,g⟩

/-- Any symmetric ranking of the pairs of labels is the order of distances of an
affinely independent drawing. -/
theorem full_order (r : I → I → ℝ) (sym : ∀ i j, r i j = r j i) :
    ∃ (s : Laws I) (p : I → EuclideanSpace ℝ (I ⊕ I × I)),
      RepresentsAll p s ∧ AffineIndependent ℝ p ∧
      ∀ i j k l, i ≠ j → k ≠ l →
        (dist (p i) (p j) ≤ dist (p k) (p l) ↔ r i j ≤ r k l) := by
  obtain ⟨p,h,g⟩ := all_orders r sym
  exact ⟨_,p,converse p h.injective,h,g⟩

/-- An affinely independent family spans one dimension fewer than its size. -/
theorem simplex_rank (h : AffineIndependent ℝ p) :
    Module.finrank ℝ (vectorSpan ℝ (Set.range p)) = Fintype.card I - 1 := by
  rcases isEmpty_or_nonempty I with _ | _
  · rw [Set.range_eq_empty p, vectorSpan_empty, finrank_bot, Fintype.card_eq_zero]
  exact AffineIndependent.finrank_vectorSpan h (by have := Fintype.card_pos (α := I); omega)

omit [Fintype I] in
/-- Labels at a common positive distance from each other are affinely independent. -/
theorem equilateral {d : ℝ} (hd : 0 < d)
    (eq : ∀ i j, i ≠ j → dist (p i) (p j) = d) : AffineIndependent ℝ p := by
  classical
  rcases isEmpty_or_nonempty I with _ | ⟨⟨o⟩⟩
  · exact affineIndependent_of_subsingleton ℝ p
  rw [affineIndependent_iff_linearIndependent_vsub ℝ p o]
  apply Matrix.linearIndependent_of_posDef_gram (𝕜 := ℝ)
  have e : Matrix.gram ℝ (fun i : {x // x ≠ o} => p i -ᵥ p o) =
      (d^2/2) • (1 + Matrix.gram ℝ (fun _ : {x // x ≠ o} => (1:ℝ))) := by
    ext i j
    have g := norm_sub_sq_real (p i - p o) (p j - p o)
    rw [show p i - p o - (p j - p o) = p i - p j by abel,← dist_eq_norm,← dist_eq_norm,
      ← dist_eq_norm,eq _ _ i.property,eq _ _ j.property] at g
    by_cases ij : i = j
    · subst ij; simp [Matrix.gram_apply,← dist_eq_norm,eq _ _ i.property]; ring
    · rw [eq _ _ (mt Subtype.ext ij)] at g
      simp [Matrix.gram_apply,ij]; linarith
  rw [e]
  exact (Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_gram ℝ _)).smul (by positivity)

end ReasonSpace.Paper
