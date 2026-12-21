module

public import ReasonSpace.Foundations.Shares

@[expose] public section

/-! §§3–9. A single weak predicate records the three answers on the
permitted domain. Off that domain neither direction holds. -/
noncomputable section
namespace ReasonSpace.Paper
variable {I : Type*} [Fintype I] {p q x y : W I}

/-- Participation. The subject and two alternatives must be distinct valid
participants admitting three distinct representatives, one from each. -/
structure Ask (p x y : W I) : Prop where
  /-- The subject is a valid list. -/
  subject : Valid p
  /-- The first alternative is a valid list. -/
  first : Valid x
  /-- The second alternative is a valid list. -/
  second : Valid y
  /-- The subject differs from the first alternative. -/
  px : p ≠ x
  /-- The subject differs from the second alternative. -/
  py : p ≠ y
  /-- The two alternatives differ. -/
  xy : x ≠ y
  /-- Three distinct representatives, one from each support. -/
  reps : ∃ i j k, 0 < p i ∧ 0 < x j ∧ 0 < y k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k

/-- Reversing the alternatives keeps a question permissible. -/
theorem Ask.rev (h : Ask p x y) : Ask p y x := by
  obtain ⟨i,j,k,a,b,c,d,e,f⟩ := h.reps
  exact { subject := h.subject, first := h.second, second := h.first, px := h.py, py := h.px,
          xy := h.xy.symm, reps := ⟨i,k,j,a,c,b,e,d,f.symm⟩ }

/-- The first alternative can ask about the second alternative and the old subject. -/
theorem Ask.turn (h : Ask p x y) : Ask x y p := by
  obtain ⟨i,j,k,a,b,c,d,e,f⟩ := h.reps
  exact { subject := h.first, first := h.second, second := h.subject, px := h.xy, py := h.px.symm,
          xy := h.py.symm, reps := ⟨j,k,i,b,c,a,f,d.symm,e.symm⟩ }

/-- A permissible question needs at least three labels. -/
theorem Ask.three (h : Ask p x y) : 3 ≤ Fintype.card I := by
  classical
  obtain ⟨i,j,k,_,_,_,d,e,f⟩ := h.reps
  simpa [d,e,f] using Finset.card_le_univ ({i,j,k} : Finset I)

/-- A valid list gives some label a positive share. -/
theorem Valid.some (a : Valid p) : ∃ i, 0 < p i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
    (f := 0) (g := p) (by simp [a.mass])
  exact ⟨i, hi⟩

/-- A valid list whose only positive share is on `i` is the list of `i`. -/
theorem Valid.single (a : Valid p) (i : I) (h : ∀ j, 0 < p j → j = i) : p = atom i := by
  classical
  have g (j : I) (ne : j ≠ i) : p j = 0 := (a.nn j).eq_or_lt.elim Eq.symm
    fun pos => (ne (h j pos)).elim
  funext j
  by_cases e : j = i
  · subst j
    rw [atom_apply,ite_eq_left rfl,← a.mass]
    exact (Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun b _ hb => g b hb).symm
  simp [Ne.symm e,g _ e]

/-- Two distinct valid lists have distinct representatives. -/
theorem Valid.two (a : Valid p) (b : Valid q) (n : p ≠ q) :
    ∃ i j, 0 < p i ∧ 0 < q j ∧ i ≠ j := by
  obtain ⟨i,u⟩ := a.some
  obtain ⟨j,v⟩ := b.some
  by_contra! h
  have ij := h i j u v
  subst j
  exact n ((a.single i (fun l t => h l i t v)).trans
    (b.single i (fun l t => (h i l u t).symm)).symm)

/-- With at least three labels, a full subject can ask about any two distinct valid
alternatives other than itself. -/
theorem Full.ask (a : Full p) (N : 3 ≤ Fintype.card I) (b : Valid x) (c : Valid y)
    (px : p ≠ x) (py : p ≠ y) (xy : x ≠ y) : Ask p x y := by
  classical
  obtain ⟨i,j,u,v,d⟩ := b.two c xy
  have lt : ({i,j} : Finset I).card < (Finset.univ : Finset I).card :=
    lt_of_le_of_lt Finset.card_le_two (by rw [Finset.card_univ]; exact N)
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact { subject := a.toValid, first := b, second := c, px := px, py := py, xy := xy,
          reps := ⟨k,i,j,a.pos _,u,v,hk.1,hk.2,d⟩ }

/-- Lemma 13. With at least three labels, three distinct valid lists form a permissible
question when any one of them is full. Only permission to ask is permuted, not any answer. -/
theorem ask_of_full (N : 3 ≤ Fintype.card I) (hp : Valid p) (hx : Valid x) (hy : Valid y)
    (px : p ≠ x) (py : p ≠ y) (xy : x ≠ y) (f : Full p ∨ Full x ∨ Full y) : Ask p x y := by
  rcases f with f | f | f
  · exact f.ask N hx hy px py xy
  · exact (f.ask N hy hp xy px.symm py.symm).turn.turn
  · exact (f.ask N hp hx py.symm xy.symm px).turn

/-- Three distinct individual labels form a permissible question. -/
theorem ask_atoms {i j a : I} (ij : i ≠ j) (ia : i ≠ a) (ja : j ≠ a) :
    Ask (atom i) (atom j) (atom a) := by
  classical
  exact { subject := atom_valid i, first := atom_valid j, second := atom_valid a,
          px := atom_inj.ne ij, py := atom_inj.ne ia, xy := atom_inj.ne ja,
          reps := ⟨i,j,a,by simp,by simp,by simp,ij,ia,ja⟩ }

/-- When the Collection of two alternatives is full, it can serve as subject of a question
about them. -/
theorem ask_center (a : Ask p x y) (f : Full (pair x y)) : Ask (pair x y) x y :=
  f.ask a.three a.first a.second (left_ne a.xy) (right_ne a.xy) a.xy

/-- Some valid list gives every label a positive share. -/
theorem exists_full [Nonempty I] : ∃ p : W I, Full p := by
  classical
  suffices ∀ s : Finset I, ∃ p : W I, Valid p ∧ ∀ i ∈ s, 0 < p i by
    obtain ⟨p,h,g⟩ := this Finset.univ
    exact ⟨p,h,fun i => g i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨_,atom_valid (Classical.arbitrary I),by simp⟩
  | insert i s _ ih =>
    obtain ⟨p,hp,h⟩ := ih
    refine ⟨_,hp.pairing (atom_valid i),fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|m
    · exact pair_pos_right (hp.nn _) (pos_atom _)
    · exact pair_pos_left (h _ m) ((atom_valid i).nn _)

/-- A weak comparison: `r t x y` says that the subject `t` is at least as
similar to `x` as to `y`. -/
abbrev Weak (I : Type*) := W I → W I → W I → Prop

/-- Paper §32. Ask both subjects about the same alternatives. Reversing
the alternatives tests the second weak bit, so ties are included. -/
def SameAnswers (r : Weak I) (p q : W I) :=
  ∀ x y, Ask p x y → Ask q x y → (r p x y ↔ r q x y)

/-- Giving the same answers is symmetric in the two subjects. -/
theorem SameAnswers.symm {r : Weak I} (h : SameAnswers r p q) : SameAnswers r q p :=
  fun x y u v => (h x y v u).symm

/-- The comparison laws on a finite set of individual Entities and their Collections. -/
structure Laws (I : Type*) [Fintype I] where
  /-- The subject is at least as similar to the first alternative as to the second. -/
  r : Weak I
  /-- Only permissible questions have answers. -/
  domain : ∀ {p x y}, r p x y → Ask p x y
  /-- Universal Similarity. Both directions hold at a tie. -/
  total : ∀ {p x y}, Ask p x y → r p x y ∨ r p y x
  /-- Transitivity, provided the concluding question is permissible. -/
  trans : ∀ {p x y z}, r p x y → r p y z → Ask p x z → r p x z
  /-- Agreement for distinct subjects. The first strict preference is preserved.
  Swapping the subjects covers the other case. `Laws.agree` includes equal lists. -/
  agreement : ∀ {p q x y}, p ≠ q → r p x y → r q x y → Ask (pair p q) x y →
    r (pair p q) x y ∧ (¬ r p y x → ¬ r (pair p q) y x)
  /-- Separation distinguishes individual Entities once there are three of them. -/
  separation : 3 ≤ Fintype.card I → ∀ {i j : I}, i ≠ j → ¬ SameAnswers r (atom i) (atom j)
  /-- Balance. The Collection ties its members by applying this in both orders. -/
  balance : ∀ {x y}, Ask (pair x y) x y → r (pair x y) x y
  /-- Affinity. A distinguishable member favors the Collection over the other member. -/
  affinity : ∀ {x y}, Ask x (pair x y) y → ¬ SameAnswers r x y → ¬ r x y (pair x y)
  /-- Stability requires a finite witness. Participation already excludes zero
  since `mix p y 0 = p`. We keep positivity explicit as in the paper. -/
  stable : ∀ {p x y}, Ask p x y → ¬ r p y x →
    ∃ k, 0 < k ∧ Ask p x (mix p y k) ∧ ¬ r p (mix p y k) x

/-- With fewer than three labels even nested collections supply no questions. -/
def blank (I : Type*) [Fintype I] (n : Fintype.card I < 3) : Laws I where
  r := fun _ _ _ => False
  domain := fun h => h.elim
  total := fun h => (n.not_ge h.three).elim
  trans := fun h => h.elim
  agreement := fun _ h => h.elim
  separation := fun h => (n.not_ge h).elim
  balance := fun h => (n.not_ge h.three).elim
  affinity := fun h => (n.not_ge h.three).elim
  stable := fun h => (n.not_ge h.three).elim

/-- Below three labels no question has three distinct representatives (`Ask.three`).
So the domain clause forces the empty relation, which already satisfies every other
clause. A relation is the answer relation of some system of laws exactly when it
answers only permissible questions. -/
theorem fewer_than_three (n : Fintype.card I < 3) (r : Weak I) :
    (∃ s : Laws I, s.r = r) ↔ ∀ {p x y}, r p x y → Ask p x y := by
  refine ⟨fun ⟨s,e⟩ _ _ _ h => s.domain (e ▸ h), fun d => ⟨blank I n,?_⟩⟩
  funext p x y
  exact propext (iff_of_false (fun h => h) (fun h => n.not_ge (d h).three))

/-- A mixed alternative eventually passes Participation. -/
theorem Ask.eventually_mix (a : Ask p x y) :
    ∀ᶠ k in Filter.atTop, 0 < k ∧ Ask p x (mix p y k) := by
  have l := mix_tendsto p y
  filter_upwards [Filter.eventually_gt_atTop 0,l.eventually_ne a.py.symm,
    l.eventually_ne a.xy.symm] with k hk ne nx
  obtain ⟨i,j,t,u,v,w,o,r,s⟩ := a.reps
  refine ⟨hk,{ subject := a.subject, first := a.first, second := a.subject.mixed a.second k,
               px := a.px, py := ne.symm, xy := nx.symm, reps := ⟨i,j,t,u,v,?_,o,r,s⟩ }⟩
  cases k with
  | zero => omega
  | succ n =>
    rw [mix_succ]
    exact pair_pos_right ((a.subject.mixed a.second n).nn _) w

/-- A sufficient condition on a model for Stability: a weak comparison that is
closed in the moving alternative has a finite witness. This is a property of
the model. The Observer gains no continuity assumption or limit operation. -/
theorem stable_of_closed (f : Weak I) (closed : IsClosed {z | f p z x})
    (h : Ask p x y) (k : ¬ f p y x) :
    ∃ n, 0 < n ∧ Ask p x (mix p y n) ∧ ¬ f p (mix p y n) x := by
  obtain ⟨n,⟨pos,a⟩,g⟩ := (h.eventually_mix.and
    ((mix_tendsto p y).eventually (closed.isOpen_compl.eventually_mem k))).exists
  exact ⟨n,pos,a,g⟩

namespace Laws
variable (s : Laws I)

/-- Agreement, including the case of equal subjects. -/
theorem agree (a : s.r p x y) (b : s.r q x y) (h : Ask (pair p q) x y) :
    s.r (pair p q) x y ∧ (¬s.r p y x → ¬s.r (pair p q) y x) := by
  by_cases e : p = q
  · subst q; rw [pair_self];exact ⟨a,id⟩
  exact s.agreement e a b h

/-- Two subjects whose Collection is the Collection of the two alternatives
give opposite answers about those alternatives. -/
theorem opposite (a : Ask p x y) (b : Ask q x y) (e : pair p q = pair x y) :
    s.r p x y ↔ s.r q y x := by
  have t : Ask (pair x y) x y := by
    obtain ⟨i,j,k,g,r,l,m,n,o⟩ := a.reps
    have d : 0 < pair x y i := by
      rw [← e];exact pair_pos_left g (b.subject.nn _)
    exact { subject := a.first.pairing a.second, first := a.first, second := a.second,
            px := left_ne a.xy, py := right_ne a.xy, xy := a.xy, reps := ⟨i,j,k,d,r,l,m,n,o⟩ }
  have f : s.r (pair x y) y x := by rw [pair_comm];exact s.balance (by rw [pair_comm];exact t.rev)
  constructor
  · intro r
    by_contra h
    have k := (s.agree ((s.total b).resolve_right h) r
      (by rw [pair_comm q,e];exact t)).2 h
    rw [pair_comm q,e] at k
    exact k f
  · intro r
    by_contra h
    have k := (s.agree ((s.total a).resolve_left h) r (by rw [e];exact t.rev)).2 h
    rw [e] at k
    exact k (s.balance t)

end Laws
end ReasonSpace.Paper
