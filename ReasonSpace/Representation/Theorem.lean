module

public import ReasonSpace.Foundations.Encoding
public import ReasonSpace.Representation.ByShares

@[expose] public section

/-! §10. The Euclidean Representation Theorem on finite descriptions.
The two directions meet at `euclideanRepresentation`. -/
namespace ReasonSpace.Paper
universe u v
variable {I : Type u} {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Read a drawing directly. A leaf marks its label and a branch marks the
midpoint of its two children. A forbidden question has no answer. -/
def drawingAnswers (p : I → V) : Answers I := fun a x y =>
  Permitted a x y ∧
    dist (a.eval (midpoint ℝ) p) (x.eval (midpoint ℝ) p) ≤
    dist (a.eval (midpoint ℝ) p) (y.eval (midpoint ℝ) p)

/-- Evaluating a description in the drawing agrees with using its shares. -/
theorem mark_weights [Fintype I] (p : I → V) (t : Term I) :
    mark p (weights t) = t.eval (midpoint ℝ) p := by
  induction t with
  | point i => simp [Term.eval]
  | joint a b l g => rw [weights_joint,mark_pair,l,g,Term.eval]

/-- A drawing of the encoded system recovers exactly the answers on descriptions. -/
theorem RepresentsAll.answers [Fintype I] {s : Laws I} {p : I → V} (h : RepresentsAll p s) :
    s.answers = drawingAnswers p := by
  funext a x y
  simp only [Laws.answers,h.2,read,Predict,drawingAnswers,permitted_iff,mark_weights]

variable [Finite I]

/-- T1, forward. The only inputs are a finite type of labels and the rules
for answers about descriptions formed from those labels. -/
theorem Rules.representation {r : Answers I} (h : Rules r) :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E),
      FiniteDimensional ℝ E ∧ Module.finrank ℝ E ≤ Nat.card I - 1 ∧
      ∃ p : I → E, Function.Injective p ∧ r = drawingAnswers p := by
  let := Fintype.ofFinite I
  obtain ⟨E,g,j,fd,dim,p,hp⟩ := h.toLaws.representation
  exact ⟨E,g,j,fd,by rwa [Nat.card_eq_fintype_card],p,hp.1,h.answers_toLaws.symm.trans hp.answers⟩

/-- T1, converse. Any injective drawing gives answers satisfying the rules. -/
theorem rules_of_drawing (p : I → V) (inj : Function.Injective p) :
    Rules (drawingAnswers p) := by
  let := Fintype.ofFinite I
  rw [← (converse p inj).answers]
  exact (ofDrawing p inj).rules

/-- Euclidean Representation Theorem (paper §37.1). The rules hold exactly
when a single Euclidean drawing reproduces every answer, including ties. -/
theorem euclideanRepresentation (r : Answers I) :
    Rules r ↔
      ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E),
        FiniteDimensional ℝ E ∧ Module.finrank ℝ E ≤ Nat.card I - 1 ∧
        ∃ p : I → E, Function.Injective p ∧ r = drawingAnswers p := by
  refine ⟨Rules.representation, ?_⟩
  rintro ⟨E,g,j,_,_,p,inj,rfl⟩
  exact rules_of_drawing p inj

end ReasonSpace.Paper
