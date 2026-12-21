module

public import ReasonSpace.Consequences.Decisions.Records

@[expose] public section

/-! §29. Check a supplied rational drawing by exact arithmetic. Inputs are
finite descriptions, so neither legality nor consistency is assumed. -/
namespace ReasonSpace.Paper.RationalWitness
variable {I D : Type*}

/-- A decision in a supplied record: a subject, two alternatives given as terms over the
labels, and the answer. -/
structure Decision (I : Type*) where
  /-- The subject. -/
  subject : Term I
  /-- The first alternative. -/
  first : Term I
  /-- The second alternative. -/
  second : Term I
  /-- Order of the two squared distances. Less means the first is favored. -/
  answer : Ordering

/-- The rational share of label `i` in the term `x`; each join halves both sides. -/
def shares [DecidableEq I] (x : Term I) (i : I) : ℚ :=
  x.eval (fun a b => (a+b)/2) (fun j => if j = i then 1 else 0)

/-- Coordinate `j` of the mark of the term `x` in the rational drawing `p`. -/
def coordinate (p : I → D → ℚ) (x : Term I) (j : D) : ℚ :=
  x.eval (fun a b => (a+b)/2) (fun i => p i j)

/-- The squared distance between the marks of the terms `x` and `y` in the drawing `p`. -/
def squared [Fintype D] (p : I → D → ℚ) (x y : Term I) : ℚ :=
  ∑ j, (coordinate p x j - coordinate p y j)^2

variable [Fintype I] [DecidableEq I]

/-- Participation decided on exact shares: three distinct lists with three distinct labels,
one with a positive share in each list. -/
def permissible (z x y : Term I) : Bool :=
  let a := shares z
  let b := shares x
  let c := shares y
  decide (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ∃ i j k, 0 < a i ∧ 0 < b j ∧ 0 < c k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k)

variable [Fintype D] (p : I → D → ℚ)

/-- The question is permissible and the answer matches the order of the two squared distances. -/
def accepts (e : Decision I) : Bool :=
  let u := squared p e.subject e.first
  let v := squared p e.subject e.second
  permissible e.subject e.first e.second &&
    decide ((e.answer ≠ .gt ↔ u ≤ v) ∧ (e.answer ≠ .lt ↔ v ≤ u))

/-- The drawing gives distinct labels distinct points and accepts every decision in the list. -/
def check (l : List (Decision I)) : Bool :=
  decide (∀ i j, p i = p j → i = j) && l.all (accepts p)

noncomputable section
/-- The rational drawing as real points in Euclidean space. -/
def drawing (i : I) : EuclideanSpace ℝ D := WithLp.toLp 2 (fun j => (p i j : ℝ))

omit [Fintype I] in
private theorem shares_eq (x : Term I) (i : I) : (shares x i : ℝ) = weights x i := by
  induction x with
  | point j => change ((if j = i then 1 else 0 : ℚ) : ℝ) = atom j i; split <;> simp_all
  | joint a b ha hb =>
    change (((shares a i + shares b i)/2 : ℚ) : ℝ) = pair (weights a) (weights b) i
    simp [ha,hb]

omit [Fintype I] in
private theorem shares_inj (x y : Term I) : shares x = shares y ↔ weights x = weights y := by
  simp only [funext_iff,← shares_eq,Rat.cast_inj]

/-- §29.1. The exact test decides Participation for the shares of the terms. -/
theorem permissible_iff (z x y : Term I) :
    permissible z x y = true ↔ Ask (weights z) (weights x) (weights y) := by
  have pos (u : Term I) (i : I) : 0 < shares u i ↔ 0 < weights u i := by
    rw [← shares_eq,Rat.cast_pos]
  simp only [permissible,decide_eq_true_eq,ne_eq,shares_inj,pos]
  exact ⟨fun ⟨a,b,c,r⟩ => ⟨valid_weights _,valid_weights _,valid_weights _,a,b,c,r⟩,
    fun h => ⟨h.px,h.py,h.xy,h.reps⟩⟩

omit [DecidableEq I] in
private theorem coordinate_eq (x : Term I) (j : D) :
    (coordinate p x j : ℝ) = (mark (drawing p) (weights x)) j := by
  induction x with
  | point i => change (p i j : ℝ) = mark (drawing p) (atom i) j; rw [mark_atom]; rfl
  | joint a b ha hb =>
    change (((coordinate p a j + coordinate p b j)/2 : ℚ) : ℝ) =
      mark (drawing p) (pair (weights a) (weights b)) j
    simp [mark_pair,midpoint_eq_smul_add,invOf_eq_inv,ha,hb,div_eq_mul_inv,mul_comm,mul_add]

omit [DecidableEq I] in
/-- §29.1. The rational squared distance equals the squared distance in the real drawing. -/
theorem squared_eq (x y : Term I) :
    (squared p x y : ℝ) = dist (mark (drawing p) (weights x)) (mark (drawing p) (weights y))^2 := by
  simp [squared,EuclideanSpace.dist_sq_eq,Real.dist_eq,coordinate_eq,sq_abs]

/-- The permissible decision as a record entry: `lt` favors the first alternative, `gt`
the second, and `eq` is a tie. -/
def Decision.entry (e : Decision I) (h : Ask (weights e.subject) (weights e.first) (weights
    e.second)) :
    Entry I where
  subject := weights e.subject
  first := weights e.first
  second := weights e.second
  legal := h
  forward := decide (e.answer ≠ .gt)
  backward := decide (e.answer ≠ .lt)
  answer := by cases e.answer <;> decide

/-- The decision is permissible and its entry records the answers of `r`. -/
def Decision.holds (e : Decision I) (r : Weak I) : Prop :=
  ∃ h, (e.entry h).holds r

/-- A decision is accepted exactly when it holds for the answers of the real drawing. -/
theorem accepts_iff (e : Decision I) :
    accepts p e = true ↔ e.holds (read (drawing p)) := by
  have le (x y : Term I) : squared p e.subject x ≤ squared p e.subject y ↔
      dist (mark (drawing p) (weights e.subject)) (mark (drawing p) (weights x)) ≤
      dist (mark (drawing p) (weights e.subject)) (mark (drawing p) (weights y)) := by
    rw [← Rat.cast_le (K := ℝ),squared_eq,squared_eq,dist_sq_le]
  simp only [accepts,Bool.and_eq_true,permissible_iff,decide_eq_true_eq,le,
    Decision.holds,Entry.holds,Decision.entry,read,Predict]
  constructor
  · rintro ⟨h,g⟩
    exact ⟨h,by simpa only [h,h.rev,true_and] using g⟩
  rintro ⟨h,g⟩
  exact ⟨h,by simpa only [h,h.rev,true_and] using g⟩

/-- §29.1. The check passes exactly when the drawing is injective and every decision holds
for its answers. -/
theorem check_iff (l : List (Decision I)) :
    check p l = true ↔ Function.Injective (drawing p) ∧
      ∀ e ∈ l, e.holds (read (drawing p)) := by
  have eq (i j : I) : drawing p i = drawing p j ↔ p i = p j := by
    simp [drawing,funext_iff]
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,accepts_iff,
    Function.Injective,eq]

/-- Convert all the checked descriptions to legal entries of the paper's
record type. One complete system satisfies the whole list. -/
theorem sound (l : List (Decision I)) (ok : check p l = true) :
    ∃ (h : ∀ e ∈ l, Ask (weights e.subject) (weights e.first) (weights e.second))
      (s : Laws I), Fits s.r (l.pmap Decision.entry h) := by
  obtain ⟨inj,fits⟩ := (check_iff p l).mp ok
  refine ⟨fun e he => (fits e he).elim fun legal _ => legal,ofDrawing _ inj,?_⟩
  intro entry mem
  obtain ⟨e,he,rfl⟩ := List.mem_pmap.mp mem
  obtain ⟨_,g⟩ := fits e he
  exact g

end
end ReasonSpace.Paper.RationalWitness
