module

public import ReasonSpace.Representation.Recovery

@[expose] public section

/-! §26. Construct a drawing from the laws encoded on lists of shares. -/
noncomputable section
namespace ReasonSpace.Paper
universe u
variable {I : Type u} [Fintype I] {s : Laws I}

/-- §26. A drawing that encodes the derived order represents every answer, with distinct
labels at distinct marks. -/
theorem Base.Encodes.represents {c : Base s} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {p : I → V} (h : c.Encodes p) : RepresentsAll p s := by
  have eq : s.r = Paper.read p := by
    funext t x y
    exact propext ⟨fun a => ⟨s.domain a,(h.recover (s.domain a)).mp a⟩,
      fun a => (h.recover a.1).mpr a.2⟩
  refine ⟨?_,eq⟩
  intro i j e
  by_contra ne
  apply s.separation c.three ne
  rw [eq]
  apply sameAnswers_of_mark_eq
  simpa using e

/-- Main paper §37. In particular no geometric space, common context law,
metric, or ranking of pair differences occurs among the premises. -/
theorem Laws.representation (s : Laws I) :
    ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V),
      FiniteDimensional ℝ V ∧ Module.finrank ℝ V ≤ Fintype.card I - 1 ∧
      ∃ p : I → V, RepresentsAll p s := by
  classical
  by_cases N : 3 ≤ Fintype.card I
  · let _ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨b,h⟩ := exists_full (I := I)
    let c : Base s := ⟨b,h,N⟩
    obtain ⟨V,g,r,d,k,p,H⟩ := c.coordinates
    exact ⟨V,g,r,d,k,p,H.represents⟩
  have empty (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (p : I → V) :
      s.r = Paper.read p := by
    funext a x y
    exact propext ⟨fun h => (N (s.domain h).three).elim,fun h => (N h.1.three).elim⟩
  by_cases m : Fintype.card I < 2
  · let _ := Fintype.card_le_one_iff_subsingleton.mp (show Fintype.card I ≤ 1 by omega)
    let V := EuclideanSpace ℝ (ULift.{u} (Fin 0))
    exact ⟨V,inferInstance,inferInstance,inferInstance,by simp [V],fun _ => 0,
      fun _ _ _ => Subsingleton.elim ..,empty V _⟩
  let V := EuclideanSpace ℝ (ULift.{u} (Fin 1))
  let p : I → V := fun i => WithLp.toLp 2 fun _ => ((Fintype.equivFin I i).val:ℝ)
  refine ⟨V,inferInstance,inferInstance,inferInstance,by simp [V];omega,p,?_,empty V p⟩
  intro i j e
  have a : ((Fintype.equivFin I i).val:ℝ) = (Fintype.equivFin I j).val :=
    congrArg (fun v : V => v.ofLp (ULift.up 0)) e
  exact (Fintype.equivFin I).injective (Fin.ext (Nat.cast_injective (R := ℝ) a))

end ReasonSpace.Paper
