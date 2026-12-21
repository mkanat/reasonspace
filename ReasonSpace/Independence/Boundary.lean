module

public import ReasonSpace.Independence.Three

@[expose] public section

/-! Separation and the convention for bits outside the domain. -/
noncomputable section
namespace ReasonSpace.Paper.Independence
open Rule

/-- Answer every permissible question with a tie. -/
theorem separation_independent : OmitsOnly (Ask (I := Label)) separation := by
  have same (x y : Point) : SameAnswers Ask x y :=
    fun _ _ h k => iff_of_true h k
  check_omission
  · exact fun h => h
  · exact fun g => Or.inl g
  · exact fun _ _ g => g
  · exact fun _ h _ g => ⟨g,fun t => (t h.rev).elim⟩
  · exact fun h => h (by decide) (i := 0) (j := 1) (by decide) (same _ _)
  · exact fun h => h
  · exact fun _ d => (d (same _ _)).elim
  · exact fun h t => (t h.rev).elim

/-- Change only the forbidden triple with three identical participants. -/
def extra (s : Laws Label) : Relation := fun p x y => s.r p x y ∨ (p = x ∧ x = y)

/-- On permissible questions the extra triple changes nothing. -/
theorem extra_on_questions (s : Laws Label) {p x y : Point} (h : Ask p x y) :
    extra s p x y ↔ s.r p x y :=
  ⟨fun k => k.resolve_right (fun e => h.px e.1),Or.inl⟩

/-- Adding answers whose subject equals both alternatives breaks only the domain convention.
Every other clause concludes on permissible questions, where the answers of `s` are unchanged. -/
theorem domain_independent (s : Laws Label) : OmitsOnly (extra s) domain := by
  check_omission
  · intro h
    exact (h (p := O) (x := O) (y := O) (Or.inr ⟨rfl,rfl⟩)).px rfl
  · exact fun h => (s.total h).imp Or.inl Or.inl
  · intro p x y z a b h
    exact Or.inl (s.trans (a.resolve_right (fun e => h.px e.1))
      (b.resolve_right (fun e => h.py (e.1.trans e.2))) h)
  · intro p q x y ne a b h
    have u := a.resolve_right (fun e => h.xy e.2)
    have v := b.resolve_right (fun e => h.xy e.2)
    obtain ⟨k,l⟩ := s.agreement ne u v h
    exact ⟨Or.inl k,fun t g => l (fun e => t (.inl e)) ((extra_on_questions s h.rev).mp g)⟩
  · intro n i k ne h
    apply s.separation n ne
    intro x y a b
    rw [← extra_on_questions s a,← extra_on_questions s b]
    exact h x y a b
  · exact fun h => Or.inl (s.balance h)
  · intro x y h d k
    apply s.affinity h _ ((extra_on_questions s h.rev).mp k)
    intro g
    apply d
    intro u v a b
    rw [extra_on_questions s a,extra_on_questions s b]
    exact g u v a b
  · intro p x y h k
    obtain ⟨n,t,g,e⟩ := s.stable h (fun z => k (.inl z))
    exact ⟨n,t,g,fun z => e ((extra_on_questions s g.rev).mp z)⟩

end ReasonSpace.Paper.Independence
