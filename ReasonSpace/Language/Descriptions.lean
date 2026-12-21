module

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

/-- Only distinct participants can actually be grouped. -/
inductive Legal : Term I → Prop where
  /-- A single label is legal. -/
  | single (i) : Legal (point i)
  /-- Two legal descriptions that do not regroup into each other form a legal join. -/
  | group {x y} : Legal x → Legal y → ¬ Regroup x y → Legal (joint x y)

/-- Every description regroups into a legal one. -/
theorem legal_description (t : Term I) : ∃ u, Legal u ∧ Regroup t u := by
  induction t with
  | point i => exact ⟨_, .single i, .refl _⟩
  | joint _ _ l r =>
    obtain ⟨x, hx, ex⟩ := l
    obtain ⟨y, hy, ey⟩ := r
    by_cases same : Regroup x y
    · exact ⟨x, hx, .trans (.inside ex (.trans ey same.symm)) (.keep x)⟩
    exact ⟨_, .group hx hy same, .inside ex ey⟩

end ReasonSpace.Paper
