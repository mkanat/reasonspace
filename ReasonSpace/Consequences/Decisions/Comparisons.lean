module

public import ReasonSpace.Consequences.Decisions.Ratios
public import ReasonSpace.Consequences.Geometry.Identities

@[expose] public section

/-! §33 (paper §§12–14). Ties, strict preferences and the midpoint decisions, read in a drawing. -/
noncomputable section
namespace ReasonSpace.Paper
variable {I V : Type*} [Fintype I] {s : Laws I}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p : I → V}
  {a b c d t : I} {x y z : W I}

/-- Both weak bits hold: the subject `t` ties `x` and `y`. -/
def Laws.tie (s : Laws I) (t x y : W I) := s.r t x y ∧ s.r t y x
/-- The subject `t` strictly prefers `x` to `y`. -/
def Laws.favors (s : Laws I) (t x y : W I) := s.r t x y ∧ ¬s.r t y x
/-- The two midpoint decisions of paper §12, written $M(X,T,Y)$ in the paper. In `M x z y`,
the middle argument `z` ties the endpoints and `x` ties `z` with the Collection of
the endpoints. -/
def Laws.M (s : Laws I) (x z y : W I) := s.tie z x y ∧ s.tie x z (pair x y)

/-- On a permissible question, a tie is equality of distances. -/
theorem RepresentsAll.tie (h : RepresentsAll p s) (g : Ask z x y) :
    s.tie z x y ↔ dist (mark p z) (mark p x) = dist (mark p z) (mark p y) := by
  rw [Laws.tie,h.weak g,h.weak g.rev,le_antisymm_iff]

/-- On a permissible question, a strict preference is a strict distance comparison. -/
theorem RepresentsAll.favors (h : RepresentsAll p s) (g : Ask z x y) :
    s.favors z x y ↔ dist (mark p z) (mark p x) < dist (mark p z) (mark p y) := by
  rw [Laws.favors,h.weak g,h.weak g.rev,lt_iff_le_not_ge]

/-- §33. On permissible questions, the two midpoint decisions `M x z y` hold exactly when
the mark of `z` is the midpoint of the marks of `x` and `y`. This includes the case
where a mark coincides with that of a different participant. -/
theorem RepresentsAll.mid (h : RepresentsAll p s) (k : Ask z x y) (j : Ask x z (pair x y)) :
    s.M x z y ↔ mark p z = midpoint ℝ (mark p x) (mark p y) := by
  rw [Laws.M,h.tie k,h.tie j,mark_pair,dist_left_mid,dist_comm (mark p z) (mark p x),
    ← eq_midpoint_iff_dist]
  exact and_congr Iff.rfl eq_comm

/-- The location forced by a midpoint decision. -/
theorem RepresentsAll.mid_of (h : RepresentsAll p s) (m : s.M x z y) :
    mark p z = midpoint ℝ (mark p x) (mark p y) :=
  (h.mid (s.domain m.1.1) (s.domain m.2.1)).mp m

/-- The equal distances forced by a tie. -/
theorem RepresentsAll.tie_of (h : RepresentsAll p s) (t : s.tie z x y) :
    dist (mark p z) (mark p x) = dist (mark p z) (mark p y) :=
  (h.tie (s.domain t.1)).mp t

/-- The two midpoint questions on distinct labels are permissible. -/
theorem midpoint_questions (at' : a ≠ t) (ab : a ≠ b) (tb : t ≠ b) :
    Ask (atom t) (atom a) (atom b) ∧ Ask (atom a) (atom t) (two a b) :=
  ⟨ask_atoms at'.symm tb ab,
    { subject := atom_valid _, first := atom_valid _, second := two_valid .., px := atom_inj.ne at',
      py := apart _ ab (two_right_pos ..), xy := apart _ tb (two_right_pos ..),
      reps := ⟨a,t,b,pos_atom _,pos_atom _,two_right_pos ..,at',ab,tb⟩ }⟩

/-- The midpoint decisions on labels place the middle point at the midpoint. -/
theorem RepresentsAll.midpoint_test (h : RepresentsAll p s) (at' : a ≠ t) (ab : a ≠ b)
    (tb : t ≠ b) : s.M (atom a) (atom t) (atom b) ↔ p t = midpoint ℝ (p a) (p b) := by
  obtain ⟨g,l⟩ := midpoint_questions at' ab tb
  simpa only [mark_atom] using h.mid g l

/-- Participation makes the three labels of a midpoint decision distinct. -/
theorem Laws.M.ne (m : s.M (atom a) (atom t) (atom b)) : a ≠ t ∧ a ≠ b ∧ t ≠ b :=
  have q := s.domain m.1.1
  ⟨mt (congrArg atom) q.px.symm,mt (congrArg atom) q.xy,mt (congrArg atom) q.py⟩

/-- The midpoint decisions do not depend on the order of the endpoints. -/
theorem Laws.M.symm (m : s.M (atom a) (atom t) (atom b)) : s.M (atom b) (atom t) (atom a) := by
  obtain ⟨at',ab,tb⟩ := m.ne
  have ta := at'.symm
  obtain ⟨V,_,_,_,_,p,h⟩ := s.representation
  rw [h.midpoint_test tb.symm ab.symm ta,midpoint_comm]
  exact (h.midpoint_test ta.symm ab tb).mp m

/-- The two questions asking for a third on distinct labels are permissible. -/
theorem third_questions (at' : a ≠ t) (ab : a ≠ b) (tb : t ≠ b) :
    Ask (atom t) (atom a) (two t b) ∧ Ask (atom a) (atom t) (pair (atom a) (two t b)) := by
  have l : Ask (atom t) (atom a) (two t b) :=
    { subject := atom_valid _, first := atom_valid _, second := two_valid ..,
      px := atom_inj.ne at'.symm, py := apart _ tb (two_right_pos ..),
      xy := apart _ ab (two_right_pos ..),
      reps := ⟨t,a,b,pos_atom _,pos_atom _,two_right_pos ..,at'.symm,tb,ab⟩ }
  have pos := (atom_valid a).onRight (two_right_pos t b)
  have r : Ask (atom a) (atom t) (pair (atom a) (two t b)) :=
    { subject := l.first, first := l.subject, second := l.first.pairing l.second, px := l.px.symm,
      py := apart _ ab pos, xy := apart _ tb pos,
      reps := ⟨a,t,b,pos_atom _,pos_atom _,pos,at',ab,tb⟩ }
  exact ⟨l,r⟩

/-- The decisions for a third place `t` one third of the way from `a` to `b`. -/
theorem RepresentsAll.third (h : RepresentsAll p s) (at' : a ≠ t) (ab : a ≠ b)
    (tb : t ≠ b) :
    s.M (atom a) (atom t) (two t b) ↔ p t = (1/3:ℝ) • ((2:ℝ) • p a + p b) := by
  obtain ⟨l,r⟩ := third_questions at' ab tb
  simpa only [two,mark_atom,mark_pair,third_iff] using h.mid l r

/-- Comparing AB with CD uses the Collections (A,C), (B,C) and (A,D). This lemma shows
only that the question is permissible. `RepresentsAll.disjoint` compares the lengths. -/
theorem ask_disjoint (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d) :
    Ask (two a c) (two b c) (two a d) := by
  refine { subject := two_valid .., first := two_valid .., second := two_valid .., px := ?_,
           py := two_apart ac.symm cd _, xy := two_apart ac.symm cd _,
           reps := ⟨a,b,d,two_left_pos ..,two_left_pos ..,two_right_pos ..,ab,ad,bd⟩ }
  unfold two
  rw [pair_comm (atom a)];exact two_apart ab ac _

/-- Comparing Collections compares the lengths AB and CD. -/
theorem RepresentsAll.disjoint (h : RepresentsAll p s) (ab : a ≠ b) (ac : a ≠ c)
    (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d) :
    s.r (two a c) (two b c) (two a d) ↔ dist (p a) (p b) ≤ dist (p c) (p d) := by
  rw [h.weak (ask_disjoint ab ac ad bd cd)]
  simp only [two,mark_pair,mark_atom,mid_dist]
  rw [midpoint_comm (p a) (p c),midpoint_comm (p a) (p d),mid_dist]
  exact div_le_div_iff_of_pos_right (by norm_num)

/-- Adding a common member `o` to the subject and both alternatives leaves the answer
unchanged, even when `o` overlaps their members. -/
theorem Laws.preservation (s : Laws I) {o : W I} (h : Ask z x y)
    (g : Ask (pair z o) (pair x o) (pair y o)) :
    s.r (pair z o) (pair x o) (pair y o) ↔ s.r z x y := by
  obtain ⟨V,gr,ip,_,_,p,r⟩ := s.representation
  rw [r.weak g,r.weak h,mark_pair,mark_pair,mark_pair,mid_dist,mid_dist]
  exact div_le_div_iff_of_pos_right (by norm_num)

end ReasonSpace.Paper
