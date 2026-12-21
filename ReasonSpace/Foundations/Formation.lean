module

public import ReasonSpace.Foundations.Shares

@[expose] public section

/-! §8. Collection formation from distinct participants. -/
namespace ReasonSpace.Paper
variable {I : Type*}

/-- Formation with *distinct* children. Only distinct participants form a Collection.
When two descriptions denote the same participant, either one already gives the
required list. -/
inductive Formed : W I → Prop
  /-- A single label is a formed participant. -/
  | single (i : I) : Formed (atom i)
  /-- Two distinct formed participants form their Collection. -/
  | group {x y : W I} : Formed x → Formed y → x ≠ y → Formed (pair x y)

/-- Formation from distinct participants produces exactly the valid lists. -/
theorem formed_iff [Fintype I] {x : W I} : Formed x ↔ Valid x := by
  constructor
  · intro g
    induction g with
    | single i => exact atom_valid i
    | group _ _ _ a b => exact a.pairing b
  intro h
  obtain ⟨t,rfl⟩ := h.finite
  clear h
  induction t with
  | point i => exact Formed.single i
  | joint a b g k =>
    change Formed (pair (weights a) (weights b))
    by_cases eq : weights a = weights b
    · rwa [eq,pair_self]
    exact .group g k eq

end ReasonSpace.Paper
