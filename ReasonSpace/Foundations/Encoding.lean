module

public import ReasonSpace.Language.Comparisons
public import ReasonSpace.Foundations.Regrouping
public import ReasonSpace.Foundations.Questions

@[expose] public section

/-! §§8–9. Translate between answers on finite descriptions and answers on lists
of shares. Each translation inverts the other on the entire answer relation. -/
namespace ReasonSpace.Paper
open Term
variable {I : Type*} [Fintype I] {r : Answers I}

/-- A label belongs to the support exactly when its share is positive. -/
theorem occurs_iff (i : I) (t : Term I) : occurs i t ↔ 0 < weights t i := by
  classical
  induction t with
  | point j => by_cases eq : j = i <;> simp [occurs, atom_apply, eq]
  | joint x y l g =>
    rw [occurs,l,g,weights_joint]
    have a := (valid_weights x).nn i
    have b := (valid_weights y).nn i
    constructor
    · exact Or.rec (fun p => pair_pos_left p b) (fun p => pair_pos_right a p)
    · intro v
      by_contra! n
      simp [pair,le_antisymm n.1 a,le_antisymm n.2 b] at v

/-- The encoding preserves and reflects Participation. -/
theorem permitted_iff (p x y : Term I) :
    Permitted p x y ↔ Ask (weights p) (weights x) (weights y) := by
  simp only [Permitted,Regroup.iff_weights,occurs_iff]
  exact ⟨fun ⟨a,b,c,w⟩ => ⟨valid_weights p,valid_weights x,valid_weights y,a,b,c,w⟩,
    fun h => ⟨h.px,h.py,h.xy,h.reps⟩⟩

omit [Fintype I] in
/-- Count the pairings in a finite derivation of Stability's witness. -/
theorem RepeatedPair.count {p y z : Term I} (steps : RepeatedPair p y z) :
    ∃ n, 0 < n ∧ weights z = mix (weights p) (weights y) n := by
  induction steps with
  | first => exact ⟨1, Nat.zero_lt_succ _, by rw [mix_succ,mix_zero,weights_joint]⟩
  | next _ ih =>
    obtain ⟨n,_,e⟩ := ih
    exact ⟨n+1, Nat.zero_lt_succ _, by rw [mix_succ,weights_joint,e]⟩

omit [Fintype I] in
/-- Conversely, every positive mixing count describes a finite chain of pairings. -/
theorem repeatedPair_of_count (p y : Term I) {n : Nat} (pos : 0 < n) :
    ∃ z, RepeatedPair p y z ∧ weights z = mix (weights p) (weights y) n := by
  cases n with
  | zero => exact (Nat.lt_irrefl _ pos).elim
  | succ k =>
    clear pos
    induction k with
    | zero => exact ⟨_, .first, by rw [mix_succ,mix_zero,weights_joint]⟩
    | succ k ih =>
      obtain ⟨z,h,e⟩ := ih
      exact ⟨_, .next h, by rw [mix_succ,weights_joint,e]⟩

/-- Transfer answers to lists. A list with no description gets no answers. -/
def encode (r : Answers I) (p x y : W I) : Prop :=
  ∃ a b c, weights a = p ∧ weights b = x ∧ weights c = y ∧ r a b c

omit [Fintype I] in
/-- Regrouping makes the choice of description immaterial. -/
theorem encode_weights (h : Rules r) (a b c : Term I) :
    encode r (weights a) (weights b) (weights c) ↔ r a b c :=
  ⟨fun ⟨_,_,_,i,j,k,w⟩ => h.regroup (Regroup.iff_weights.mpr i) (Regroup.iff_weights.mpr j)
      (Regroup.iff_weights.mpr k) w,fun w => ⟨a,b,c,rfl,rfl,rfl,w⟩⟩

/-- Every valid alternative has a finite description, so both tests of agreement
range over the same questions. -/
theorem sameAnswers_iff_terms {f : Weak I}
    (eq : ∀ a b c, f (weights a) (weights b) (weights c) ↔ r a b c) (p q : Term I) :
    SameAnswers f (weights p) (weights q) ↔ Indistinguishable r p q := by
  constructor
  · intro g x y a b
    rw [← eq,← eq q]
    exact g _ _ ((permitted_iff ..).mp a) ((permitted_iff ..).mp b)
  · intro g x y a b
    obtain ⟨v,rfl⟩ := a.first.finite
    obtain ⟨w,rfl⟩ := a.second.finite
    rw [eq,eq]
    exact g _ _ ((permitted_iff ..).mpr a) ((permitted_iff ..).mpr b)

/-- Encode a system of answers on descriptions for the numerical proof. -/
def Rules.toLaws (h : Rules r) : Laws I where
  r := encode r
  domain := by
    rintro _ _ _ ⟨p,x,y,rfl,rfl,rfl,v⟩
    exact (permitted_iff ..).mp (h.domain v)
  total := by
    intro p x y q
    obtain ⟨a,rfl⟩ := q.subject.finite
    obtain ⟨b,rfl⟩ := q.first.finite
    obtain ⟨c,rfl⟩ := q.second.finite
    rw [encode_weights h,encode_weights h]
    exact h.total ((permitted_iff ..).mpr q)
  trans := by
    rintro _ _ _ _ ⟨p,x,y,rfl,rfl,rfl,v⟩ ⟨p',y',z,e,f,rfl,w⟩ q
    exact (encode_weights h ..).mpr (h.trans v (h.regroup (Regroup.iff_weights.mpr e)
      (Regroup.iff_weights.mpr f) (.refl _) w) ((permitted_iff ..).mpr q))
  agreement := by
    rintro _ _ _ _ ne ⟨p,x,y,rfl,rfl,rfl,v⟩ ⟨q,x',y',rfl,e,f,w⟩ g
    rw [← weights_joint,encode_weights h,encode_weights h,encode_weights h]
    exact h.agreement (mt Regroup.iff_weights.mp ne) v (h.regroup (.refl _)
      (Regroup.iff_weights.mpr e) (Regroup.iff_weights.mpr f) w) ((permitted_iff ..).mpr g)
  separation := by
    intro n i j d g
    let e := (Fintype.equivFin I).symm
    have three : ∃ i j k : I, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
      refine ⟨e ⟨0,by omega⟩,e ⟨1,by omega⟩,e ⟨2,by omega⟩,?_,?_,?_⟩ <;>
        apply e.injective.ne <;> simp
    exact h.separation three d ((sameAnswers_iff_terms (encode_weights h) (point i) (point j)).mp g)
  balance := by
    intro x y g
    obtain ⟨a,rfl⟩ := g.first.finite
    obtain ⟨b,rfl⟩ := g.second.finite
    rw [← weights_joint,encode_weights h]
    exact h.balance ((permitted_iff ..).mpr g)
  affinity := by
    intro x y g u
    obtain ⟨a,rfl⟩ := g.subject.finite
    obtain ⟨b,rfl⟩ := g.second.finite
    rw [← weights_joint,encode_weights h]
    exact h.affinity ((permitted_iff ..).mpr g)
      (mt (sameAnswers_iff_terms (encode_weights h) ..).mpr u)
  stable := by
    intro p x y g u
    obtain ⟨a,rfl⟩ := g.subject.finite
    obtain ⟨b,rfl⟩ := g.first.finite
    obtain ⟨c,rfl⟩ := g.second.finite
    rw [encode_weights h] at u
    obtain ⟨z,steps,j,v⟩ := h.stable ((permitted_iff ..).mpr g) u
    obtain ⟨n,pos,e⟩ := steps.count
    refine ⟨n,pos,?_⟩
    rw [← e,encode_weights h]
    exact ⟨(permitted_iff ..).mp j,v⟩

/-- Read a system on lists back on descriptions. -/
def Laws.answers (s : Laws I) : Answers I := fun p x y => s.r (weights p) (weights x) (weights y)

/-- Reading answers on descriptions preserves distinguishability. -/
theorem indistinguishable_answers (s : Laws I) (p q : Term I) :
    Indistinguishable s.answers p q ↔ SameAnswers s.r (weights p) (weights q) :=
  (sameAnswers_iff_terms (fun _ _ _ => Iff.rfl) p q).symm

/-- Every system on lists gives a system obeying the rules on descriptions. -/
theorem Laws.rules (s : Laws I) : Rules s.answers where
  regroup := by
    intro p x y a b c u v w
    unfold Laws.answers
    rw [Regroup.iff_weights.mp u,Regroup.iff_weights.mp v,Regroup.iff_weights.mp w]
    exact id
  domain h := (permitted_iff ..).mpr (s.domain h)
  total g := s.total ((permitted_iff ..).mp g)
  trans a b g := s.trans a b ((permitted_iff ..).mp g)
  agreement n a b g := s.agreement (mt Regroup.iff_weights.mpr n) a b ((permitted_iff ..).mp g)
  separation := by
    rintro ⟨i,j,k,a,b,c⟩ x y d
    exact mt (indistinguishable_answers s ..).mp (s.separation (ask_atoms a b c).three d)
  balance g := s.balance ((permitted_iff ..).mp g)
  affinity g u := s.affinity ((permitted_iff ..).mp g) (mt (indistinguishable_answers s ..).mpr u)
  stable := by
    intro p x y g u
    obtain ⟨n,pos,a,b⟩ := s.stable ((permitted_iff ..).mp g) u
    obtain ⟨z,steps,e⟩ := repeatedPair_of_count p y pos
    refine ⟨z,steps,?_⟩
    unfold Laws.answers
    rw [permitted_iff,e]
    exact ⟨a,b⟩

/-- The round trip preserves the relation even outside the permissible domain. -/
theorem Laws.toLaws_rules (s : Laws I) : s.rules.toLaws.r = s.r := by
  funext p x y
  apply propext
  constructor
  · rintro ⟨_,_,_,rfl,rfl,rfl,w⟩
    exact w
  · intro a
    have q := s.domain a
    obtain ⟨u,rfl⟩ := q.subject.finite
    obtain ⟨v,rfl⟩ := q.first.finite
    obtain ⟨w,rfl⟩ := q.second.finite
    exact ⟨u,v,w,rfl,rfl,rfl,a⟩

/-- Encoding and reading back preserves every answer on descriptions. -/
theorem Rules.answers_toLaws (h : Rules r) : h.toLaws.answers = r := by
  funext p x y
  exact propext (encode_weights h p x y)

end ReasonSpace.Paper
