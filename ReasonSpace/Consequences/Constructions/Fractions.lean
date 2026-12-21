module

public import ReasonSpace.Consequences.Constructions.Creation
public import ReasonSpace.Consequences.Constructions.Candidates

@[expose] public section

/-! §36.1. One tie for any rational multiple of an existing unit.
The description is computed before any drawing is chosen. -/
namespace ReasonSpace.Paper

/-- A proper fraction `m / d` with `0 < m < d`. -/
structure Portion where
  /-- The numerator. -/
  m : ℕ
  /-- The denominator. -/
  d : ℕ
  /-- The fraction is positive. -/
  pos : 0 < m
  /-- The fraction is less than one. -/
  lt : m < d

namespace Portion
variable {I V : Type*} (f : Portion) {a t b : I}

/-- The leaves of the description: `d - m` copies of `a`, `m` copies of `b`, and copies of `t`
up to the next power of two. -/
def leaves (a t b : I) :=
  List.replicate (f.d - f.m) a ++ List.replicate f.m b ++
    List.replicate (2 ^ Nat.clog 2 f.d - f.d) t

/-- The leaf list has length `2 ^ Nat.clog 2 d`. -/
theorem length (a t b : I) : (f.leaves a t b).length = 2 ^ Nat.clog 2 f.d := by
  simp only [leaves,List.length_append,List.length_replicate]
  have := f.lt
  have := Nat.le_pow_clog (by decide : 1 < 2) f.d
  omega

/-- The balanced description with the leaves `leaves a t b`. -/
def description (a t b : I) : Term I :=
  balanced _ _ (f.length a t b)

/-- The subject `t` and the description it is compared with in the fraction question. -/
def question (a t b : I) : Term I × Term I := (.point t, f.description a t b)

noncomputable section
/-- The list of shares of the description. -/
abbrev shares (a t b : I) := weights (f.description a t b)

private theorem counts (a t b : I) :
    (2:ℝ)^Nat.clog 2 f.d • f.shares a t b =
      ((f.d:ℝ)-f.m) • atom a + (f.m:ℝ) • atom b +
      ((2:ℝ)^Nat.clog 2 f.d - f.d) • atom t := by
  classical
  funext i
  rw [Pi.smul_apply,smul_eq_mul,shares,description,← balanced_count]
  simp [leaves,List.count_replicate,Nat.cast_sub f.lt.le,
    Nat.cast_sub (Nat.le_pow_clog (by decide : 1 < 2) f.d),mul_ite,add_assoc]

variable [Fintype I] {s : Laws I}

/-- The question with subject `t` and alternatives the description and its Collection with `t` is
permissible. -/
theorem legal (at' : a ≠ t) (ab : a ≠ b) (tb : t ≠ b) :
    let x := f.shares a t b
    Ask (atom t) x (pair (atom t) x) := by
  classical
  let x := f.shares a t b
  have v : Valid x := valid_weights _
  have l : 0 < x a := by
    have e := congrFun (f.counts a t b) a
    simp [ab.symm,at'.symm] at e
    exact pos_of_mul_pos_right (e.symm ▸ sub_pos.mpr (Nat.cast_lt.mpr f.lt)) (by positivity)
  have r : 0 < x b := by
    have e := congrFun (f.counts a t b) b
    simp [ab,tb] at e
    exact pos_of_mul_pos_right (e.symm ▸ Nat.cast_pos.mpr f.pos) (by positivity)
  have u := (atom_valid t).onRight r
  refine { subject := atom_valid _, first := v, second := (atom_valid _).pairing v,
           px := apart _ at'.symm l, py := apart _ tb u, xy := ?_,
           reps := ⟨t,a,b,pos_atom _,l,u,at'.symm,tb,ab⟩ }
  intro h
  have e := congrFun h b
  simp only [pair_apply,atom_apply,ite_eq_right tb] at e
  change x b = (0 + x b) / 2 at e
  linarith

/-- The one tie at `t` between the description and its Collection with `t`. -/
def test (s : Laws I) (a t b : I) :=
  s.tie (atom t) (f.shares a t b) (pair (atom t) (f.shares a t b))

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p : I → V}

/-- In a represented system, the tie holds exactly when `d • (p t - p a) = m • (p b - p a)`. -/
theorem test_iff (h : RepresentsAll p s) (at' : a ≠ t) (ab : a ≠ b) (tb : t ≠ b) :
    f.test s a t b ↔ (f.d:ℝ) • (p t - p a) = (f.m:ℝ) • (p b - p a) := by
  let x := f.shares a t b
  rw [test,h.tie (f.legal at' ab tb),mark_pair,mark_atom,dist_left_mid]
  have zero (z : ℝ) : z = z / 2 ↔ z = 0 := by constructor <;> intro e <;> linarith
  rw [zero,dist_eq_zero]
  have c := congrArg (mark p) (f.counts a t b)
  simp only [mark,Pi.smul_apply,Pi.add_apply,smul_eq_mul,mul_smul,add_smul,
    Finset.sum_add_distrib,← Finset.smul_sum] at c
  change (2:ℝ)^Nat.clog 2 f.d • mark p x =
    ((f.d:ℝ)-f.m) • mark p (atom a) + (f.m:ℝ) • mark p (atom b) +
    ((2:ℝ)^Nat.clog 2 f.d - f.d) • mark p (atom t) at c
  rw [mark_atom,mark_atom,mark_atom] at c
  rw [← (smul_right_injective V (by positivity : (2:ℝ)^Nat.clog 2 f.d ≠ 0)).eq_iff,c,
    ← sub_eq_zero,← sub_eq_zero (a := (f.d:ℝ) • (p t - p a))]
  apply iff_of_eq
  congr 1
  module


end
end Portion

/-- Non-endpoint position on an oriented ruler. Zero and one already have labels. -/
structure Fraction where
  /-- The signed numerator. -/
  m : ℤ
  /-- The denominator. -/
  d : ℕ
  /-- The denominator is positive. -/
  pos : 0 < d
  /-- The position is not zero, the first endpoint. -/
  nonzero : m ≠ 0
  /-- The position is not one, the second endpoint. -/
  ne : m ≠ d

namespace Fraction
variable {I V : Type*} (f : Fraction) {a t b : I}

/-- For a negative fraction, A divides TB in the ratio `-m : d`. -/
def negPortion (neg : f.m < 0) : Portion :=
  ⟨(-f.m).toNat, f.d + (-f.m).toNat, by omega, Nat.lt_add_of_pos_left f.pos⟩

/-- For a fraction in the unit interval, T divides AB in the ratio `m : d`. -/
def smallPortion (neg : ¬ f.m < 0) (small : f.m < f.d) : Portion :=
  ⟨f.m.toNat, f.d, by have := f.nonzero; omega, by omega⟩

/-- For a fraction beyond the unit, B divides AT in the ratio `d : m`. -/
def bigPortion (neg : ¬ f.m < 0) (small : ¬ f.m < f.d) : Portion :=
  ⟨f.d, f.m.toNat, f.pos, by have := f.ne; omega⟩

/-- Put the middle of the three marks in the subject role. For negative
fractions this is A, and beyond the unit it is B. -/
def question (a t b : I) : Term I × Term I :=
  if neg : f.m < 0 then (f.negPortion neg).question t a b
  else if small : f.m < f.d then (f.smallPortion neg small).question a t b
  else (f.bigPortion neg small).question a b t

noncomputable section
variable [Fintype I] {s : Laws I}

/-- The one tie placing `t` at the fraction `m / d` of the way from `a` to `b`. -/
def test (s : Laws I) (a t b : I) :=
  let q := f.question a t b
  s.tie (weights q.1) (weights q.2) (weights (.joint q.1 q.2))

/-- The fraction question on three distinct labels is permissible. -/
theorem legal (at' : a ≠ t) (ab : a ≠ b) (tb : t ≠ b) :
    let q := f.question a t b
    Ask (weights q.1) (weights q.2) (weights (.joint q.1 q.2)) := by
  unfold question
  split
  · exact Portion.legal _ at'.symm tb ab
  split
  · exact Portion.legal _ at' ab tb
  · exact Portion.legal _ ab at' tb.symm

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p : I → V}

/-- In a represented system, the tie holds exactly when `d • (p t - p a) = m • (p b - p a)`. -/
theorem test_iff (h : RepresentsAll p s) (at' : a ≠ t) (ab : a ≠ b) (tb : t ≠ b) :
    f.test s a t b ↔ (f.d:ℝ) • (p t - p a) = (f.m:ℝ) • (p b - p a) := by
  unfold test question
  split
  · rename_i neg
    change (f.negPortion neg).test s t a b ↔ _
    rw [Portion.test_iff _ h at'.symm tb ab]
    have e : ((-f.m).toNat:ℝ) = -(f.m:ℝ) := by
      exact_mod_cast (show ((-f.m).toNat:ℤ) = -f.m by omega)
    simp only [negPortion,Nat.cast_add,e]
    rw [← sub_eq_zero,← sub_eq_zero (a := (f.d:ℝ) • (p t - p a)),← neg_eq_zero]
    apply iff_of_eq
    congr 1
    module
  split
  · rename_i neg small
    change (f.smallPortion neg small).test s a t b ↔ _
    rw [Portion.test_iff _ h at' ab tb]
    have e : (f.m.toNat:ℝ) = (f.m:ℝ) := by exact_mod_cast Int.toNat_of_nonneg (le_of_not_gt neg)
    simp only [smallPortion,e]
  · rename_i neg small
    change (f.bigPortion neg small).test s a b t ↔ _
    rw [Portion.test_iff _ h ab at' tb.symm,eq_comm]
    have e : (f.m.toNat:ℝ) = (f.m:ℝ) := by exact_mod_cast Int.toNat_of_nonneg (le_of_not_gt neg)
    simp only [bigPortion,e]

/-- The point at the fraction `m / d` of the way from `u` to `v`. -/
def location (u v : V) := u + ((f.m:ℝ)/f.d) • (v-u)

/-- In a represented system, the tie holds exactly when `t` is drawn at the fraction's location. -/
theorem location_iff (h : RepresentsAll p s) (at' : a ≠ t) (ab : a ≠ b) (tb : t ≠ b) :
    f.test s a t b ↔ p t = f.location (p a) (p b) := by
  have d : (f.d:ℝ) ≠ 0 := by exact_mod_cast f.pos.ne'
  rw [f.test_iff h at' ab tb,location,add_comm,← sub_eq_iff_eq_add,
    ← (smul_right_injective V d).eq_iff (a := p t - p a),smul_smul,mul_div_cancel₀ _ d]

/-- The location differs from both of two distinct endpoints. -/
theorem distinct {u v : V} (ne : u ≠ v) :
    u ≠ f.location u v ∧ f.location u v ≠ v := by
  have m : (f.m:ℝ) ≠ 0 := by exact_mod_cast f.nonzero
  have d : (f.d:ℝ) ≠ 0 := by exact_mod_cast f.pos.ne'
  have neq : (f.m:ℝ) ≠ f.d := by exact_mod_cast f.ne
  have inj := smul_left_injective ℝ (sub_ne_zero.mpr ne.symm)
  constructor
  · intro e
    have k := congrArg (fun w => w - u) e
    simp only [location,sub_self,add_sub_cancel_left] at k
    exact (div_ne_zero m d).symm (inj (by simpa only [zero_smul] using k))
  intro e
  have k := congrArg (fun w => w - u) e
  simp only [location,add_sub_cancel_left] at k
  exact (mt (div_eq_one_iff_eq d).mp neq) (inj (by simpa only [one_smul] using k))

/-- The Observer needs only the two endpoints. The predicate identifying the
result uses one tie, whether a label is reused or newly created. -/
theorem possible (s : Laws I) (ab : a ≠ b) :
    (∃! t, a ≠ t ∧ t ≠ b ∧ f.test s a t b) ∨
    ∃ next : Laws (Option I), Extends s next ∧ f.test next (some a) none (some b) := by
  obtain ⟨E,grp,ip,_,_,p,h⟩ := s.representation
  refine h.reuse_or_create (x := f.location (p a) (p b)) (fun i => ⟨fun ⟨ai,ib,k⟩ =>
    (f.location_iff h ai ab ib).mp k,fun e => ?_⟩)
    fun _ r => (f.location_iff r (by simp) (by simp [ab]) (by simp)).mpr rfl
  have d := f.distinct (h.1.ne ab)
  rw [← e] at d
  have ai := mt (congrArg p) d.1
  have ib := mt (congrArg p) d.2
  exact ⟨ai,ib,(f.location_iff h ai ab ib).mpr e⟩

/-- A missed search licenses a single fresh label with the one required tie. -/
theorem create (s : Laws I) (ab : a ≠ b)
    (miss : ∀ t, a ≠ t → t ≠ b → ¬ f.test s a t b) :
    ∃ next : Laws (Option I), Extends s next ∧ f.test next (some a) none (some b) :=
  (f.possible s ab).resolve_left fun ⟨t,⟨ai,ib,k⟩,_⟩ => miss t ai ib k

end

variable [DecidableEq I]

/-- Stop at the first tie. Endpoints are never queried. -/
def search (a b : I) (xs : List I) (tie : Term I → Term I → Term I → Bool) : Option I :=
  (FiniteSearch.candidates a b xs).find? fun t =>
    let q := f.question a t b
    tie q.1 q.2 (.joint q.1 q.2)

/-- The search returns a label with the tie, or certifies that no label has it and that a fresh
label with the tie extends the system. -/
theorem search_correct [Fintype I] (s : Laws I) (ab : a ≠ b) (xs : List I) (full : ∀ i, i ∈ xs)
    (tie : Term I → Term I → Term I → Bool)
    (ok : ∀ z x y, Ask (weights z) (weights x) (weights y) →
      (tie z x y = true ↔ s.tie (weights z) (weights x) (weights y))) :
    match f.search a b xs tie with
    | some t => a ≠ t ∧ t ≠ b ∧ f.test s a t b
    | none => (∀ t, a ≠ t → t ≠ b → ¬ f.test s a t b) ∧
      ∃ next : Laws (Option I), Extends s next ∧ f.test next (some a) none (some b) := by
  have right (t : I) (ai : a ≠ t) (ib : t ≠ b) :
      let q := f.question a t b
      tie q.1 q.2 (.joint q.1 q.2) = true ↔ f.test s a t b := by
    let q := f.question a t b
    exact ok q.1 q.2 (.joint q.1 q.2) (f.legal ai ab ib)
  have mem (t : I) : t ∈ FiniteSearch.candidates a b xs ↔ a ≠ t ∧ t ≠ b := by
    simp [FiniteSearch.candidates,full]
  unfold search
  split
  · rename_i t hit
    obtain ⟨ai,ib⟩ := (mem t).mp (List.mem_of_find?_eq_some hit)
    have answer := List.find?_some hit
    exact ⟨ai,ib,(right t ai ib).mp answer⟩
  rename_i miss
  suffices h : ∀ t, a ≠ t → t ≠ b → ¬ f.test s a t b from ⟨h,f.create s ab h⟩
  intro t ai ib g
  exact List.find?_eq_none.mp miss t ((mem t).mpr ⟨ai,ib⟩) ((right t ai ib).mpr g)

end Fraction
end ReasonSpace.Paper
