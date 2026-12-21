module

public import ReasonSpace.Consequences.Decisions.Comparisons
public import ReasonSpace.Consequences.Geometry.Between

@[expose] public section

/-! §32. The two Collection witnesses can be formed on the given three
labels, and admit three distinct representatives in every required role. -/
noncomputable section
namespace ReasonSpace.Paper
variable {I V : Type*} [Fintype I] {s : Laws I}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p : I → V}
  {a b t : I} {x y : W I}

/-- A valid list whose shares lie only on the labels `a`, `t` and `b`. -/
def Restricted (a t b : I) (x : W I) :=
  Valid x ∧ ∀ j, 0 < x j → j = a ∨ j = t ∨ j = b

/-- `t` is between `a` and `b`: whenever both ends strictly favor one list over
another, among lists on the three labels, so does `t`. All three questions must
be permissible, so the condition holds vacuously when two of the labels coincide. -/
def Laws.between (s : Laws I) (a t b : I) :=
  ∀ x y, Restricted a t b x → Restricted a t b y →
    Ask (atom a) x y → Ask (atom b) x y → Ask (atom t) x y →
    s.favors (atom a) x y → s.favors (atom b) x y → s.favors (atom t) x y

/-- The list of a description on two labels, with `true` naming `a` and `false` naming `b`. -/
def edgeWeights (a b : I) (w : Term Bool) := w.eval pair (fun u => if u then atom a else atom b)
/-- A description on two labels gives a valid list supported on those labels. -/
theorem edge_valid (a b : I) (w : Term Bool) :
    Valid (edgeWeights a b w) ∧ ∀ i, 0 < edgeWeights a b w i → i = a ∨ i = b := by
  classical
  induction w with
  | point i =>
    cases i <;> simp [edgeWeights,Term.eval,atom_valid] <;> grind
  | joint x y h k =>
    refine ⟨h.1.pairing k.1,fun i e => ?_⟩
    change 0 < pair (edgeWeights a b x) (edgeWeights a b y) i at e
    rw [pair_apply] at e
    by_contra ne
    linarith [le_of_not_gt (mt (h.2 i) ne),le_of_not_gt (mt (k.2 i) ne)]

/-- The mark of a description on two labels evaluates the description on their points. -/
theorem mark_edge (p : I → V) (a b : I) (w : Term Bool) :
    mark p (edgeWeights a b w) = w.eval (midpoint ℝ) (ends (p a) (p b)) := by
  induction w with
  | point i => cases i <;> simp [edgeWeights,ends,Term.eval]
  | joint x y h k =>
    change mark p (pair (edgeWeights a b x) (edgeWeights a b y)) = _
    rw [mark_pair,h,k];rfl

theorem edge_pos (u : Valid x) (h : ∀ i, 0 < x i → i = a ∨ i = b)
    (ne : x ≠ atom a) : 0 < x b := by
  by_contra d
  exact ne (u.single _ (fun i g => (h i g).resolve_right (by rintro rfl;contradiction)))

/-- In every representation, betweenness is membership in the segment. -/
theorem RepresentsAll.between (h : RepresentsAll p s) (at' : a ≠ t) (ab : a ≠ b) (tb : t ≠ b) :
    s.between a t b ↔ p t ∈ segment ℝ (p a) (p b) := by
  classical
  constructor
  · intro z
    by_contra out
    obtain ⟨w,hw⟩ := outside (h.1.ne ab) out
    let u := w.eval (midpoint ℝ) (ends (p a) (p b))
    let v := midpoint ℝ u (p t)
    obtain ⟨ua,ub,ut,va,vb,vt,uv,ha,hb,ht⟩ := hw
    let X := edgeWeights a b w
    let Y := pair X (atom t)
    have mx : mark p X = u := mark_edge p a b w
    have my : mark p Y = v := by unfold Y;rw [mark_pair,mx,mark_atom]
    have ne (x : W I) (i : I) (g : mark p x ≠ p i) : atom i ≠ x := by
      intro e;apply g;rw [← e,mark_atom]
    have e : X ≠ Y := fun eq => uv (mx.symm.trans ((congrArg (mark p) eq).trans my))
    have gx : Valid X := (edge_valid ..).1
    have gy : Valid Y := gx.pairing (atom_valid _)
    have l : 0 < X b := edge_pos gx (edge_valid ..).2 (ne X a (mx.trans_ne ua)).symm
    have r : 0 < X a := edge_pos gx (fun i hi => ((edge_valid a b w).2 i hi).symm)
      (ne X b (mx.trans_ne ub)).symm
    have m := gx.onRight (pos_atom t)
    have ia : Ask (atom a) X Y :=
      { subject := atom_valid _, first := gx, second := gy, px := ne _ _ (mx.trans_ne ua),
        py := ne _ _ (my.trans_ne va), xy := e, reps := ⟨a,b,t,pos_atom _,l,m,ab,at',tb.symm⟩ }
    have ib : Ask (atom b) X Y :=
      { subject := atom_valid _, first := gx, second := gy, px := ne _ _ (mx.trans_ne ub),
        py := ne _ _ (my.trans_ne vb), xy := e, reps := ⟨b,a,t,pos_atom _,r,m,ab.symm,tb.symm,at'⟩ }
    have it : Ask (atom t) X Y :=
      { subject := atom_valid _, first := gx, second := gy, px := ne _ _ (mx.trans_ne ut),
        py := ne _ _ (my.trans_ne vt), xy := e,
        reps := ⟨t,a,b,pos_atom _,r,(atom_valid _).onLeft l,at'.symm,tb,ab⟩ }
    have g : Restricted a t b X := ⟨gx, fun i hi => ((edge_valid a b w).2 i hi).imp_right Or.inr⟩
    have k : Restricted a t b Y := by
      refine ⟨gy,fun j hj => ?_⟩
      by_cases jt : j = t
      · exact .inr (.inl jt)
      apply g.2 j
      simpa [Y,Ne.symm jt] using hj
    have w' := z X Y g k ia ib it
    rw [h.favors ia,h.favors ib,h.favors it,mx,my,mark_atom,mark_atom,mark_atom] at w'
    exact ht.not_ge (w' ha hb).le
  intro seg X Y _ _ ia ib it ha hb
  rw [h.favors ia,mark_atom] at ha
  rw [h.favors ib,mark_atom] at hb
  rw [h.favors it,mark_atom]
  exact segment_prefers seg ha hb

/-- The midpoint decisions make the middle label lie between the ends. -/
theorem Laws.line (s : Laws I) (at' : a ≠ t) (ab : a ≠ b) (tb : t ≠ b) :
    s.M (atom a) (atom t) (atom b) → s.between a t b := by
  obtain ⟨V,gr,ip,_,_,p,h⟩ := s.representation
  rw [h.midpoint_test at' ab tb,h.between at' ab tb]
  intro e
  rw [e]
  exact midpoint_mem_segment ..

end ReasonSpace.Paper
