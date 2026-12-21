module

public import ReasonSpace.Foundations.Grouping

@[expose] public section

/-! §8. The finite rewrites of descriptions identify exactly those descriptions
with the same shares. Every valid list comes from a legal description. -/
namespace ReasonSpace.Paper
open Term
variable {I : Type*}

namespace Regroup

private def descriptions (I : Type*) : Setoid (Term I) where
  r := Regroup
  iseqv := ⟨refl, symm, trans⟩

private def algebra (I : Type*) : Grouping (Quotient (descriptions I)) where
  j := Quotient.lift₂ (fun x y => ⟦joint x y⟧)
    (fun _ _ _ _ h k => Quotient.sound (inside h k))
  idem := by
    rintro ⟨x⟩
    exact Quotient.sound (keep x)
  comm := by
    rintro ⟨x⟩ ⟨y⟩
    exact Quotient.sound (swap x y)
  medial := by
    rintro ⟨x⟩ ⟨y⟩ ⟨u⟩ ⟨v⟩
    exact Quotient.sound (exchange x y u v)

private theorem evaluate (t : Term I) :
    t.eval (algebra I).j (fun i => ⟦point i⟧) = ⟦t⟧ := by
  induction t with
  | point => rfl
  | joint _ _ l r => rw [Term.eval, l, r]; rfl

/-- Finite rewrites give exactly equality of the lists used by Paper.Laws. -/
theorem iff_weights {x y : Term I} : Regroup x y ↔ weights x = weights y := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ a b => exact a.trans b
    | inside _ _ a b => rw [fork, fork, a, b]
    | keep => exact pair_self _
    | swap => exact pair_comm _ _
    | exchange => simp only [fork]; module
  · intro h
    have e := (algebra I).lists (fun i => ⟦point i⟧) x y h
    rw [evaluate, evaluate] at e
    exact Quotient.exact e

end Regroup

/-- Valid lists are exactly the lists of legal descriptions. -/
theorem valid_iff_legal [Fintype I] (w : W I) :
    Valid w ↔ ∃ t : Term I, Legal t ∧ weights t = w := by
  constructor
  · intro h
    obtain ⟨t, rfl⟩ := h.finite
    obtain ⟨u, hu, e⟩ := legal_description t
    exact ⟨u, hu, (Regroup.iff_weights.mp e).symm⟩
  · rintro ⟨t, _, rfl⟩
    exact valid_weights t

end ReasonSpace.Paper
