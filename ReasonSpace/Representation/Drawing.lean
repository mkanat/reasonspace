module

public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import ReasonSpace.Foundations.Questions
public import ReasonSpace.Representation.Euclidean

@[expose] public section

/-! §§7, 27. Drawings and their answers. Every injective drawing obeys the laws. -/
noncomputable section
namespace ReasonSpace.Paper
variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (p : I → V) {a b x y : W I}

/-- The location assigned by a drawing to a participant's list of shares. -/
def mark (a : W I) := ∑ i, a i • p i

/-- A mark is the linear combination of the drawn labels with the shares as coefficients. -/
theorem mark_eq_linearCombination (a : W I) : mark p a = Fintype.linearCombination ℝ p a := rfl

@[simp] theorem mark_atom (i : I) : mark p (atom i) = p i := by
  classical
  simp [mark]

/-- The mark of a Collection is the midpoint of its members' marks. -/
theorem mark_pair (a b : W I) :
    mark p (pair a b) = midpoint ℝ (mark p a) (mark p b) := by
  simp only [mark_eq_linearCombination,pair,map_smul,map_add,midpoint_eq_smul_add,invOf_eq_inv]

/-- The mark of a Collection is equally far from the marks of its two members. -/
theorem tie_mid (x y : W I) :
    dist (mark p (pair x y)) (mark p x) = dist (mark p (pair x y)) (mark p y) := by
  rw [mark_pair, dist_midpoint_left, dist_midpoint_right]

/-- Marks are affine along the segment from one list to another. -/
theorem weight_mark (x y : W I) (r : ℝ) :
    mark p (x + r • (y-x)) = mark p x + r • (mark p y - mark p x) := by
  simp only [mark_eq_linearCombination,map_add,map_smul,map_sub]

/-- Moving a list the fraction `r` of the way to another moves its mark the same fraction. -/
theorem distance_move (x y : W I) {r : ℝ} (hr : 0 ≤ r) :
    dist (mark p x) (mark p (x + r • (y-x))) = r * dist (mark p x) (mark p y) := by
  rw [weight_mark,dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg hr,dist_comm,dist_eq_norm]

/-- Mixing `x` toward `y` `k` times moves its mark the fraction `1 - share k` of the way
to the mark of `y`. -/
theorem distance_mix (x y : W I) (k : ℕ) :
    dist (mark p x) (mark p (mix x y k)) = (1-share k) * dist (mark p x) (mark p y) := by
  have h : share k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [show mix x y k = x + (1-share k) • (y-x) by unfold mix;module,
    distance_move _ _ _ (sub_nonneg.mpr h)]

/-- The drawing's distance comparison, before Participation is checked. -/
def Predict (a x y : W I) := dist (mark p a) (mark p x) ≤ dist (mark p a) (mark p y)

/-- The weak Similarity answers represented by this drawing, restricted by Participation. -/
def read (a x y : W I) := Ask a x y ∧ Predict p a x y

/-- The drawing `p` represents all the answers of `s`: distinct labels get distinct
points, and every answer is the distance comparison on a permissible question. -/
def RepresentsAll (s : Laws I) := Function.Injective p ∧ s.r = read p

variable {p} in
/-- On a permissible question, a represented answer is the distance comparison. -/
theorem RepresentsAll.weak {s : Laws I} {t : W I} (hp : RepresentsAll p s) (h : Ask t x y) :
    s.r t x y ↔ dist (mark p t) (mark p x) ≤ dist (mark p t) (mark p y) := by
  rw [hp.2,read,Predict,and_iff_right h]

/-- Participants with the same mark give the same answers in the drawing. -/
theorem sameAnswers_of_mark_eq (e : mark p a = mark p b) : SameAnswers (read p) a b := by
  intro u v h k; simp [read,Predict,h,k,e]

/-- The mark of each label is approximated by the marks of full lists. -/
theorem approx_label (i : I) {r : ℝ} (h : 0 < r) :
    ∃ x, Full x ∧ dist (p i) (mark p x) < r := by
  have : Nonempty I := ⟨i⟩
  obtain ⟨x,hx⟩ := exists_full (I := I)
  obtain ⟨k,hk⟩ := ((share_tendsto.mul_const (dist (p i) (mark p x))).eventually
    (gt_mem_nhds (by simpa using h))).exists
  refine ⟨_,hx.mixed (atom_valid i) k,?_⟩
  rwa [show mix x (atom i) k = atom i + share k • (x-atom i) by unfold mix;rfl,
    ← mark_atom p i,distance_move p _ _ (share_pos k).le,mark_atom]

/-- With at least three labels, an injective drawing distinguishes distinct labels. -/
theorem separated (inj : Function.Injective p) (N : 3 ≤ Fintype.card I) {i j : I} (ne : i ≠ j) :
    ¬ SameAnswers (read p) (atom i) (atom j) := by
  have h := half_pos (dist_pos.mpr (inj.ne ne))
  obtain ⟨x,hx,a⟩ := approx_label p i h
  obtain ⟨y,hy,b⟩ := approx_label p j h
  have u : dist (p i) (mark p x) < dist (p i) (mark p y) := by
    linarith [dist_triangle_right (p i) (p j) (mark p y)]
  have v : dist (p j) (mark p y) < dist (p j) (mark p x) := by
    linarith [dist_triangle_right (p i) (p j) (mark p x)]
  have xy : x ≠ y := fun e => u.ne (by rw [e])
  have t := (hx.ask N hy.toValid (atom_valid i) xy (apart i ne (hx.pos j)).symm
    (apart i ne (hy.pos j)).symm).turn.turn
  have w := (hx.ask N hy.toValid (atom_valid j) xy (apart j ne.symm (hx.pos i)).symm
    (apart j ne.symm (hy.pos i)).symm).turn.turn
  intro z
  have d := ((z x y t w).mp ⟨t,by simpa [Predict] using u.le⟩).2
  rw [Predict,mark_atom] at d
  exact v.not_ge d

/-- The answers of a drawing obey Stability. -/
theorem stability (h : Ask a x y) (l : ¬read p a y x) :
    ∃ k, 0 < k ∧ Ask a x (mix a y k) ∧ ¬ read p a (mix a y k) x := by
  obtain ⟨n,pos,q,g⟩ := stable_of_closed (Predict p)
    (isClosed_le (by unfold mark; fun_prop) continuous_const) h fun e => l ⟨h.rev,e⟩
  exact ⟨n,pos,q,fun e => g e.2⟩

/-- §27. The converse for the actual participation rule, including
coincident marks of distinct participants and all small universes. -/
def ofDrawing (inj : Function.Injective p) : Laws I where
  r := read p
  domain h := h.1
  total h := (le_total _ _).imp (fun e => ⟨h,e⟩) (fun e => ⟨h.rev,e⟩)
  trans a b h := ⟨h,a.2.trans b.2⟩
  agreement := by
    intro a b x y _ u v h
    have g := mid_agree u.2 v.2
    refine ⟨⟨h,by rw [Predict,mark_pair]; exact g.1⟩,fun z w => ?_⟩
    have k := g.2 (.inl (lt_of_not_ge fun t => z ⟨u.1.rev,t⟩))
    rw [← mark_pair] at k
    exact k.not_ge w.2
  separation := separated p inj
  balance := fun {x y} h => ⟨h, (tie_mid p x y).le⟩
  affinity := by
    intro x y _ u v
    have ne : mark p x ≠ mark p y := fun e => u (sameAnswers_of_mark_eq p e)
    have k := v.2
    rw [Predict, mark_pair, dist_left_mid] at k
    exact (half_lt_self (dist_pos.mpr ne)).not_ge k
  stable := stability p

/-- §27. Every injective drawing represents all the answers of the laws it induces. -/
theorem converse (inj : Function.Injective p) : RepresentsAll p (ofDrawing p inj) := ⟨inj,rfl⟩

end ReasonSpace.Paper
