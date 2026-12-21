module

public import ReasonSpace.Representation.Drawing

@[expose] public section

/-! Independence on the fixed language of §8. Each countermodel assigns
the two weak bits on all finite expressions over the same three labels. -/
noncomputable section
namespace ReasonSpace.Paper.Independence

/-- The three labels of every countermodel. -/
abbrev Label := Fin 3
/-- A list of shares on the three labels. -/
abbrev Point := W Label
/-- A candidate answer relation on the three labels. -/
abbrev Relation := Weak Label

/-- The eight fields of `Laws` after the relation itself. -/
inductive Rule where
  | domain | total | trans | agreement | separation | balance | affinity | stable
  deriving DecidableEq

open Rule

/-- The fields of Laws, separated so a single one can be negated. -/
def Holds (r : Relation) : Rule → Prop
  | domain => ∀ {p x y}, r p x y → Ask p x y
  | total => ∀ {p x y}, Ask p x y → r p x y ∨ r p y x
  | Rule.trans => ∀ {p x y z}, r p x y → r p y z → Ask p x z → r p x z
  | agreement => ∀ {p q x y}, p ≠ q → r p x y → r q x y → Ask (pair p q) x y →
      r (pair p q) x y ∧ (¬ r p y x → ¬ r (pair p q) y x)
  | separation => 3 ≤ Fintype.card Label → ∀ {i j : Label}, i ≠ j →
      ¬ SameAnswers r (atom i) (atom j)
  | balance => ∀ {x y}, Ask (pair x y) x y → r (pair x y) x y
  | affinity => ∀ {x y}, Ask x (pair x y) y → ¬ SameAnswers r x y → ¬ r x y (pair x y)
  | stable => ∀ {p x y}, Ask p x y → ¬ r p y x →
      ∃ k, 0 < k ∧ Ask p x (mix p y k) ∧ ¬ r p (mix p y k) x

/-- Check both directions of the correspondence with the actual hypotheses. -/
theorem all_iff (r : Relation) : (∀ j, Holds r j) ↔ ∃ s : Laws Label, s.r = r := by
  constructor
  · intro h
    exact ⟨⟨r,h domain,h total,h Rule.trans,h agreement,h separation,h balance,h affinity,
      h stable⟩,rfl⟩
  rintro ⟨s,rfl⟩ j
  cases j
  · exact s.domain
  · exact s.total
  · exact s.trans
  · exact s.agreement
  · exact s.separation
  · exact s.balance
  · exact s.affinity
  · exact s.stable

/-- `r` satisfies every rule except `missing`, which it violates. -/
def OmitsOnly (r : Relation) (missing : Rule) := ∀ j, Holds r j ↔ j ≠ missing

/-- One goal per rule in declaration order, with the omitted rule negated. -/
macro "check_omission" : tactic =>
  `(tactic| (
    intro j
    cases j <;> simp only [ne_eq, reduceCtorEq, not_false_eq_true, iff_true,
      not_true_eq_false, iff_false]))

/-- A relation that omits a rule is not the relation read from any injective drawing. -/
theorem OmitsOnly.no_drawing {r : Relation} {j : Rule} (h : OmitsOnly r j)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (p : Label → V)
    (inj : Function.Injective p) : r ≠ read p := by
  intro e
  exact (h j).mp ((all_iff r).mpr ⟨ofDrawing p inj,e.symm⟩ j) rfl

/-- Keep the answers of `f` on permissible questions and make the rest false. -/
def restrictToQuestions (f : Relation) : Relation := fun p x y => Ask p x y ∧ f p x y

/-- A relation restricted to permissible questions satisfies the domain convention. -/
theorem restricted_domain (f : Relation) : Holds (restrictToQuestions f) domain :=
  fun h => h.1

/-- Rank the alternatives by a cost from the subject, on permissible questions. -/
def prefer (c : Point → Point → ℝ) := restrictToQuestions fun p x y => c p x ≤ c p y

/-- Ranking by a real cost gives totality and Transitivity. -/
theorem prefer_total_trans (c : Point → Point → ℝ) :
    Holds (prefer c) total ∧ Holds (prefer c) Rule.trans := by
  refine ⟨?_,?_⟩
  · intro p x y h
    exact (le_total _ _).imp (fun e => ⟨h,e⟩) (fun e => ⟨h.rev,e⟩)
  intro p x y z a b h
  exact ⟨h,a.2.trans b.2⟩

/-- A closed weak comparison in the moving alternative suffices. -/
theorem closed_stable (f : Relation) (closed : ∀ p x, IsClosed {y | f p y x}) :
    Holds (restrictToQuestions f) stable := by
  intro p x y h k
  obtain ⟨n,pos,a,g⟩ := stable_of_closed f (closed p x) h fun e => k ⟨h.rev,e⟩
  exact ⟨n,pos,a,fun e => g e.2⟩

/-- Ranking by a cost continuous in the alternative satisfies Stability. -/
theorem cost_stable (c : Point → Point → ℝ) (hc : ∀ p, Continuous (c p)) :
    Holds (prefer c) stable :=
  closed_stable _ fun p _ => isClosed_le (hc p) continuous_const

end ReasonSpace.Paper.Independence
