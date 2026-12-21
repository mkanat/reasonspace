module

public import ReasonSpace.Consequences.Geometry.Illustrations
public import ReasonSpace.Consequences.Decisions.Comparisons

@[expose] public section

/-! §31. Measure both affine spans from A and realize the two answers to
the same legal Collection question in complete systems. -/
noncomputable section
namespace ReasonSpace.Paper.Figures

/-- The four vertices A, B, C and D. -/
def vertices (d : E) : Fin 4 → E := ![a,b,c,d]
/-- The edges from A to the other three vertices. -/
def offsets (d : E) : Fin 3 → E := ![b-a,c-a,d-a]

private theorem independent : LinearIndependent ℝ (offsets fold) := by
  rw [Fintype.linearIndependent_iff]
  intro r h
  rw [Fin.sum_univ_three] at h
  have k (i : Fin 3) := congrArg (fun z : E => z i) h
  have x := k 0
  have y := k 1
  have z := k 2
  norm_num [offsets,fold,a,b,c,vec] at x y z
  intro i
  fin_cases i <;> simp <;> linarith

/-- The flat diamond spans a plane and the folded diamond spans three dimensions. -/
theorem diamond_ranks :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (offsets flat))) = 2 ∧
    Module.finrank ℝ (Submodule.span ℝ (Set.range (offsets fold))) = 3 := by
  let v : Fin 2 → E := offsets fold ∘ Fin.castSucc
  have li := independent.comp Fin.castSucc (Fin.castSucc_injective 2)
  have e : Submodule.span ℝ (Set.range (offsets flat)) = Submodule.span ℝ (Set.range v) := by
    have x : b-a ∈ Submodule.span ℝ (Set.range v) := Submodule.subset_span ⟨0,rfl⟩
    have y : c-a ∈ Submodule.span ℝ (Set.range v) := Submodule.subset_span ⟨1,rfl⟩
    have z : flat-a = (c-a)-(b-a) := by
      ext i
      fin_cases i <;> norm_num [a,b,c,flat,vec]
    apply le_antisymm <;> apply Submodule.span_le.mpr
    · rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact x
      · exact y
      change flat-a ∈ Submodule.span ℝ (Set.range v)
      rw [z]
      exact Submodule.sub_mem _ y x
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact Submodule.subset_span ⟨0,rfl⟩
    exact Submodule.subset_span ⟨1,rfl⟩
  rw [e,finrank_span_eq_card li,finrank_span_eq_card independent]
  simp

private theorem inj {d : E} (h : diamond d) : Function.Injective (vertices d) := by
  obtain ⟨ab,bc,ac,ad,cd,bd⟩ := h
  have ne {x y : E} (k : dist x y ^ 2 = 8) : x ≠ y := by
    rintro rfl
    simp at k
  have l : b ≠ d := by
    rintro rfl
    norm_num at bd
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [vertices,ne ab,ne bc,ne ac,ne ad,ne cd,l, (ne ab).symm,(ne bc).symm,
      (ne ac).symm,(ne ad).symm,(ne cd).symm,l.symm]

/-- Both diamonds draw complete systems. At A, the flat one ties the Collections
(A,C) and (B,D), and the folded one strictly favors (A,C). -/
theorem diamond_answers :
    ∃ s t : Laws (Fin 4), RepresentsAll (vertices flat) s ∧ RepresentsAll (vertices fold) t ∧
      s.tie (atom 0) (two 0 2) (two 1 3) ∧ t.favors (atom 0) (two 0 2) (two 1 3) := by
  obtain ⟨l,r,m,n⟩ := diamonds
  have q : Ask (atom (0 : Fin 4)) (two 0 2) (two 1 3) :=
    { subject := atom_valid _, first := two_valid .., second := two_valid ..,
      px := apart _ (by decide) (two_right_pos ..), py := apart _ (by decide) (two_left_pos ..),
      xy := two_apart (by decide) (by decide) _,
      reps := ⟨0,2,1,pos_atom _,two_right_pos ..,two_left_pos ..,by decide,by decide,by decide⟩ }
  have f := converse _ (inj l)
  have g := converse _ (inj r)
  refine ⟨_,_,f,g,?_⟩
  rw [f.tie q,g.favors q]
  simp only [two,mark_pair,mark_atom]
  exact ⟨m,n⟩

private theorem lengths {d : E} (h : diamond d) (i j : Fin 4) :
    dist (vertices d i) (vertices d j) ^ 2 =
      if i = j then 0 else
      if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then dist b d ^ 2 else 8 := by
  obtain ⟨ab,bc,ac,ad,cd,_⟩ := h
  fin_cases i <;> fin_cases j <;> norm_num [vertices,ab,bc,ac,ad,cd] <;>
    rw [dist_comm] <;> assumption

/-- The two diamonds order every pair of edges in the same way. -/
theorem same_order (i j k l : Fin 4) :
    (dist (vertices flat i) (vertices flat j) ≤ dist (vertices flat k) (vertices flat l)) ↔
    (dist (vertices fold i) (vertices fold j) ≤ dist (vertices fold k) (vertices fold l)) := by
  obtain ⟨f,g,_⟩ := diamonds
  rw [← dist_sq_le,← dist_sq_le (a := vertices fold i),lengths f,lengths f,lengths g,lengths g]
  have x := f.2.2.2.2.2
  have y := g.2.2.2.2.2
  split_ifs <;> constructor <;> intro <;> linarith

end ReasonSpace.Paper.Figures
