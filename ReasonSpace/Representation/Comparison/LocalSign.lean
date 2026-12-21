module

public import ReasonSpace.Representation.Comparison.Reduction

@[expose] public section

/-! §16. The sign `F_P(z,u)` obtained by scaling the two arguments separately. -/
noncomputable section
namespace ReasonSpace.Paper
open Filter
variable {I : Type*} [Fintype I] {p q : W I} {z u : G I}

/-- Halving both arguments the same number of times preserves `Guard`. -/
theorem Guard.both (a : Guard z u) (n : ℕ) : Guard (cut n z) (cut n u) :=
  ⟨cut_ne n a.nz,cut_ne n a.nu, by rw [← cut_sub];exact cut_ne n a.sub,
    by rw [← cut_add];exact cut_ne n a.add⟩

/-- If two subjects satisfy `Box` for `z` and `u`, so does their mean. -/
theorem Box.move (h : Box p z u) (g : Box q z u) : Box (pair p q) z u where
  lo := by rw [atShift_pair]; exact h.lo.left g.lo.toValid
  hi := by rw [atShift_pair]; exact h.hi.left g.hi.toValid
  nlo := by rw [atShift_pair]; exact h.nlo.left g.nlo.toValid
  nhi := by rw [atShift_pair]; exact h.nhi.left g.nhi.toValid

namespace Laws
variable (s : Laws I)

/-- §16. The sign `F_P(z,u) ≥ 0`. It holds trivially when `z` or `u` is zero.
Otherwise it is the weak answer `slot` after halving `z` and `u` separately until
`Box` and `Guard` hold, so no participant is ever asked about itself. -/
def Sign (p : W I) (z u : G I) : Prop :=
  z = 0 ∨ u = 0 ∨ ∃ i j, Box p (cut i z) (cut j u) ∧
    Guard (cut i z) (cut j u) ∧ s.slot p (cut i z) (cut j u)

/-- Wherever scaled arguments meet the reflection conditions, the sign is the answer `slot` at those
arguments. -/
theorem sign_iff_slot {i j : ℕ} (h : Box p (cut i z) (cut j u)) (g : Guard (cut i z) (cut j u)) :
    s.Sign p z u ↔ s.slot p (cut i z) (cut j u) := by
  refine ⟨?_,fun r => .inr (.inr ⟨i,j,h,g,r⟩)⟩
  rintro (a|b|⟨k,l,t,d,r⟩)
  · exact (g.nz (by rw [a,cut_of_zero])).elim
  · exact (g.nu (by rw [b,cut_of_zero])).elim
  have N := (s.domain r).three
  obtain ⟨m,f⟩ := (Guard.small (cut_ne k g.nz) (cut_ne l g.nu)).exists
  have e : Guard (cut m (cut i (cut k z))) (cut j (cut l u)) := by
    simp only [cut_cut] at f ⊢; rwa [Nat.add_comm i k,Nat.add_comm j l]
  have a := s.slot_cuts N h g (i := m+k) (j := l) (by rw [cut_more];exact f)
  have b := s.slot_cuts N t d (i := m+i) (j := j) (by rw [cut_more];exact e)
  simp only [cut_cut] at a b
  rw [show m+k+i = m+i+k by omega,Nat.add_comm l j] at a
  exact a.mpr (b.mp r)

/-- Halving the first argument preserves the sign. -/
theorem sign_cut (k : ℕ) : s.Sign p (cut k z) u ↔ s.Sign p z u := by
  have nz : cut k z = 0 ↔ z = 0 := cut_eq_zero
  unfold Sign
  rw [nz]
  apply or_congr_right
  apply or_congr_right
  constructor
  · rintro ⟨i,j,h,g,r⟩
    exact ⟨i+k,j,by rw [cut_more];exact ⟨h,g,r⟩⟩
  rintro ⟨i,j,h,g,r⟩
  have t : Guard (cut k (cut i z)) (cut k (cut j u)) := g.both k
  have q := (h.cutL k).sym.cutL k
  have n := (s.domain r).three
  have v := (s.slot_cuts n h g t).mp r
  refine ⟨i,k+j,?_⟩
  rw [← cut_more i k,Nat.add_comm i k,cut_more k i,cut_more k j]
  exact ⟨q.sym,t,v⟩

/-- The sign is symmetric in its two arguments. -/
theorem sign_sym : s.Sign p z u ↔ s.Sign p u z := by
  have imp (a b : G I) : s.Sign p a b → s.Sign p b a := by
    rintro (h|h|⟨i,j,t,d,r⟩)
    · exact .inr (.inl h)
    · exact .inl h
    exact .inr (.inr ⟨j,i,t.sym,d.sym,(s.slot_sym (s.domain r).three t d).mp r⟩)
  exact ⟨imp z u,imp u z⟩

/-- Halving the second argument preserves the sign. -/
theorem sign_cut₂ (k : ℕ) :
    s.Sign p z (cut k u) ↔ s.Sign p z u := by rw [s.sign_sym,s.sign_cut,s.sign_sym]

/-- Under the reflection conditions, the sign is the answer `slot p z u`. -/
theorem local_read (h : Box p z u) (g : Guard z u) : s.Sign p z u ↔ s.slot p z u :=
  s.sign_iff_slot (i := 0) (j := 0) h g

/-- Under the reflection conditions, the sign of `-z` and `u` is the answer with the alternatives
`p+z+u` and `p+z-u`. -/
theorem local_neg (N : 3 ≤ Fintype.card I)
    (h : Box p z u) (g : Guard z u) :
    s.Sign p (-z) u ↔ s.r p (atShift p (z+u)) (atShift p (z-u)) :=
  (s.local_read h.neg g.neg).trans (s.slot_neg N h g)

theorem sign_cuts (i j : ℕ) :
    s.Sign p (cut j (cut i z)) (cut j u) ↔ s.Sign p z u := by
  rw [s.sign_cut,s.sign_cut,s.sign_cut₂]

/-- At a full subject, `F_P(-z,u) ≥ 0` exactly when `F_P(z,-u) ≥ 0`. -/
theorem sign_reverse (N : 3 ≤ Fintype.card I) (hp : Full p) :
    s.Sign p (-z) u ↔ s.Sign p z (-u) := by
  by_cases a : z = 0
  · simp [a,Sign]
  by_cases b : u = 0
  · simp [b,Sign]
  obtain ⟨i,g⟩ := (Guard.small a b).exists
  obtain ⟨j,h⟩ := (hp.box (cut i z) u).exists
  have d := g.both j
  have r := s.local_neg N h d
  have t := s.local_read h.sym.neg.sym d.sym.neg.sym
  unfold slot at t
  simp only [sub_neg_eq_add,← sub_eq_add_neg] at t
  rw [← s.sign_cuts i j (z := -z), ← s.sign_cuts i j (z := z),
      cut_neg,cut_neg,cut_neg]
  exact r.trans t.symm

/-- At a full subject, `F_P(z,u)` or `F_P(-z,u)` is nonnegative. -/
theorem sign_total (N : 3 ≤ Fintype.card I) (hp : Full p) (z u : G I) :
    s.Sign p z u ∨ s.Sign p (-z) u := by
  by_cases a : z = 0
  · exact .inl (.inl a)
  by_cases b : u = 0
  · exact .inl (.inr (.inl b))
  obtain ⟨i,g⟩ := (Guard.small a b).exists
  obtain ⟨j,h⟩ := (hp.box (cut i z) u).exists
  have d := g.both j
  rw [← s.sign_cuts i j (z := -z), ← s.sign_cuts i j (z := z),cut_neg,cut_neg,
      s.local_read h d,s.local_neg N h d]
  exact s.total (h.ask N d)
end Laws
end ReasonSpace.Paper
