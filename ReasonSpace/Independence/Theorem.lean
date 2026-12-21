module

public import ReasonSpace.Independence.Boundary
public import ReasonSpace.Independence.Costs
public import ReasonSpace.Independence.Orders
public import ReasonSpace.Independence.Skew

@[expose] public section

/-! §44. Independence of the comparison rules on the fixed language. -/
namespace ReasonSpace.Paper.Independence

/-- For each omission, one relation satisfies exactly the other seven
clauses on all finite expressions. No injective drawing can realize it. -/
theorem independent (j : Rule) :
    ∃ r : Relation, OmitsOnly r j ∧
      ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (p : Label → V),
        Function.Injective p → r ≠ read p := by
  suffices ∃ r : Relation, OmitsOnly r j by
    obtain ⟨r,h⟩ := this
    exact ⟨r,h,fun p i => h.no_drawing p i⟩
  cases j with
  | domain =>
    let s := ofDrawing (fun i : Label => (i.val : ℝ)) (Nat.cast_injective.comp Fin.val_injective)
    exact ⟨_,domain_independent s⟩
  | total => exact ⟨_,totality_independent⟩
  | trans => exact ⟨_,transitivity_independent⟩
  | agreement => exact ⟨_,agreement_independent⟩
  | separation => exact ⟨_,separation_independent⟩
  | balance => exact ⟨_,balance_independent⟩
  | affinity => exact ⟨_,affinity_independent⟩
  | stable => exact ⟨_,stability_independent⟩

/-- With the domain clause retained, even agreement on permissible
questions alone would imply exact equality. -/
theorem OmitsOnly.no_permitted_drawing {r : Relation} {j : Rule} (h : OmitsOnly r j)
    (keep : j ≠ .domain) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (p : Label → V) (inj : Function.Injective p) :
    ¬ ∀ t x y, Ask t x y → (r t x y ↔ read p t x y) := by
  intro g
  apply h.no_drawing p inj
  funext t x y
  apply propext
  by_cases a : Ask t x y
  · exact g t x y a
  have dom : Holds r .domain := (h .domain).mpr keep.symm
  exact iff_of_false (fun k => a (dom k)) (fun k => a k.1)

/-- The domain convention is the exceptional clause. For every injective drawing
of the three labels, some relation breaks only the domain convention and still
agrees with the drawing on every permissible question. -/
theorem domain_agrees_on_questions {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (p : Label → V) (inj : Function.Injective p) :
    ∃ r : Relation, OmitsOnly r .domain ∧ ∀ t x y, Ask t x y → (r t x y ↔ read p t x y) :=
  ⟨extra (ofDrawing p inj),domain_independent _,fun _ _ _ h => extra_on_questions _ h⟩

end ReasonSpace.Paper.Independence
