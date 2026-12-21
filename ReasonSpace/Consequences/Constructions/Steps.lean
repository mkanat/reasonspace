module

public import ReasonSpace.Consequences.Constructions.Collections
public import ReasonSpace.Consequences.Constructions.FiniteSearch
public import ReasonSpace.Consequences.Constructions.Dimensions
public import ReasonSpace.Consequences.Constructions.Fractions

@[expose] public section

/-! §§34–36. Start with any completion of the current record.
A requested position can already be occupied. -/
noncomputable section
namespace ReasonSpace.Paper
open FiniteSearch
universe u

section Thirds
variable {I : Type u} [Fintype I] {s : Laws I}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : I → V} {a t b m : I}

/-- At subject `a`, `t` ties the Collection of `a` and `b`: the second midpoint
question of paper §12. -/
def Laws.halfTie (s : Laws I) (a t b : I) :=
  s.tie (atom a) (atom t) (two a b)

/-- Neither endpoint passes the first third tie. -/
theorem Laws.halfTie_ne (k : s.halfTie t a b) : a ≠ t ∧ t ≠ b :=
  have q := s.domain k.1
  ⟨mt (congrArg atom) q.px.symm, fun e => q.py (by rw [two,e,pair_self])⟩

/-- In a represented system, `halfTie a t b` says `t` lies at half the distance of `b` from `a`. -/
theorem half_dist (r : RepresentsAll p s) (at' : a ≠ t) (ab : a ≠ b) (tb : t ≠ b) :
    s.halfTie a t b ↔ dist (p a) (p t) = dist (p a) (p b) / 2 := by
  rw [Laws.halfTie,r.tie (midpoint_questions at' ab tb).2,two,mark_pair,mark_atom,mark_atom,
      mark_atom]
  rw [dist_left_mid]

/-- U = (T,A), L = (A,B). The two direct comparisons say UT = TL and
UL = TA = 2 UT. Thus T is the midpoint of U and L. -/
theorem third_geometry (A T B : V) :
    (dist T A = dist T B / 2 ∧ dist T (midpoint ℝ T A) = dist T (midpoint ℝ A B)) ↔
    T = (1/3:ℝ) • ((2:ℝ) • A + B) := by
  have u : dist (midpoint ℝ T A) T = dist T A / 2 := dist_mid_left T A
  have v : dist (midpoint ℝ T A) (midpoint ℝ A B) = dist T B / 2 := by
    rw [midpoint_comm A B,mid_dist]
  have affine : T = midpoint ℝ (midpoint ℝ T A) (midpoint ℝ A B) ↔
      T = (1/3:ℝ) • ((2:ℝ) • A + B) := by
    simp only [midpoint_eq_smul_add,invOf_eq_inv]
    constructor
    · intro h
      calc
        T = (4/3:ℝ) • T - (1/3:ℝ) • T := by module
        _ = _ := by nth_rw 1 [h]; module
    · rintro rfl; module
  rw [← affine,← eq_midpoint_iff_dist,u,v,dist_comm T (midpoint ℝ T A),u]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

/-- Exact thirds with T as the subject of both questions. No helper, no
nested participant. The representatives for the second question are T,A,B. -/
theorem shallow_third (r : RepresentsAll p s) (at' : a ≠ t) (ab : a ≠ b) (tb : t ≠ b) :
    (s.halfTie t a b ∧ s.tie (atom t) (two t a) (two a b)) ↔
    p t = (1/3:ℝ) • ((2:ℝ) • p a + p b) := by
  have legal : Ask (atom t) (two t a) (two a b) := by
    refine { subject := atom_valid _, first := two_valid .., second := two_valid ..,
             px := apart _ at'.symm (two_right_pos ..), py := apart _ tb (two_right_pos ..),
             xy := ?_, reps := ⟨t,a,b,pos_atom _,two_right_pos ..,two_right_pos ..,at'.symm,tb,ab⟩ }
    unfold two
    rw [pair_comm (atom t)]
    exact two_apart at'.symm tb _
  rw [half_dist r at'.symm tb ab,r.tie legal,← third_geometry]
  simp only [two,mark_pair,mark_atom]

/-- With an individual at the midpoint of A and B, both tests are of the single
paper §12 form. A direct third can be tested or requested. -/
theorem narrow_third (r : RepresentsAll p s) (at' : a ≠ t) (tb : t ≠ b) (tm : t ≠ m)
    (mid : s.M (atom a) (atom m) (atom b)) :
    (s.halfTie t a b ∧ s.halfTie t m a) ↔ p t = (1/3:ℝ) • ((2:ℝ) • p a + p b) := by
  obtain ⟨am,ab,mb⟩ := mid.ne
  rw [r.midpoint_test am ab mb] at mid
  rw [half_dist r at'.symm tb ab,half_dist r tm at'.symm am.symm,mid,← third_geometry]
  rw [dist_left_mid]
  exact and_congr Iff.rfl eq_comm

end Thirds
variable {I : Type u} [Fintype I] (s : Laws I) {a b t m : I}

/-- §34. A finite history supplies an individual at each of the three marks.
Comparing those labels recovers both bits of the original answer. -/
theorem Laws.recover {z x y : W I} (j : Ask z x y) :
    ∃ (e : Display.{u} s.model.space) (_ : s.display.History e) (i k l : e.labels),
      e.drawing i = mark s.point z ∧
      e.drawing k = mark s.point x ∧
      e.drawing l = mark s.point y ∧
      (s.r z x y ↔ Display.comparePoints e.decisions i k l) ∧
      (s.r z y x ↔ Display.comparePoints e.decisions i l k) :=
  s.display.recover_question j

/-- The target of bisection or extension of two distinct labels is a unique existing label with
both decisions, or a fresh label with the requested decisions. -/
theorem Laws.place {a b : I} (ab : a ≠ b) (o : Op) :
    (∃! t, match o with
      | .bisect => s.M (atom a) (atom t) (atom b)
      | .extend => s.M (atom a) (atom b) (atom t)) ∨
    ∃ next : Laws (Option I), Extends s next ∧ Request o a b next := by
  have h := s.model.represents
  have e := endpoints h o a b ab
  refine h.reuse_or_create (x := target o (s.point a) (s.point b)) (fun i => ?_)
    fun _ v => request_of o ab v
  by_cases ai : a = i
  · subst i
    refine iff_of_false ?_ e.1
    cases o
    · exact fun m => m.ne.1 rfl
    · exact fun m => m.ne.2.1 rfl
  by_cases bi : b = i
  · subst i
    refine iff_of_false ?_ e.2
    cases o <;> exact fun m => m.ne.2.2 rfl
  cases o
  · exact h.midpoint_test ai ab (Ne.symm bi)
  · exact (h.midpoint_test ab ai bi).trans (extend_iff ..)

variable {s} in
/-- §35. Independence of the scan order: any two enumerations of the current labels give the
same result. A successful scan returns the unique label at the target, and a failed scan
proves that no label is there. The drawing occurs only in the proof. -/
theorem FiniteSearch.choose_independent [DecidableEq I] {answers : Test I → Bool × Bool}
    (ok : Agrees s answers) (o : Op) (a b : I)
    (xs ys : List I) (hx : ∀ i, i ∈ xs) (hy : ∀ i, i ∈ ys) :
    (choose o a b xs).run answers = (choose o a b ys).run answers := by
  have h := s.model.represents
  have x := choose_correct h ok o a b xs hx
  have y := choose_correct h ok o a b ys hy
  cases ex : (choose o a b xs).run answers <;> rw [ex] at x <;>
    cases ey : (choose o a b ys).run answers <;> rw [ey] at y
  · exact (x.1 ⟨_,y⟩).elim
  · exact (y.1 ⟨_,x⟩).elim
  · exact congrArg some (h.1 (x.trans y.symm))

/-- The two ties hold exactly when the label lies one third of the way from
A to B in the model. Participation rules out either endpoint as a witness.
Uniqueness and creation are `Laws.third_possible`. -/
theorem Laws.third_position (ab : a ≠ b) :
    s.M (atom a) (atom t) (two t b) ↔
      s.point t = (1/3:ℝ) • ((2:ℝ) • s.point a + s.point b) := by
  constructor
  · intro m
    obtain ⟨at',tb⟩ := Laws.halfTie_ne m.1
    exact (s.model.represents.third at' ab tb).mp m
  intro eq
  let f : Fraction := ⟨1,3,by decide,by decide,by decide⟩
  have pos : s.point t = f.location (s.point a) (s.point b) := by
    rw [eq]
    norm_num [Fraction.location,f]
    module
  have ne := f.distinct (s.model.represents.1.ne ab)
  rw [← pos] at ne
  exact (s.model.represents.third (mt (congrArg s.point) ne.1) ab
    (mt (congrArg s.point) ne.2)).mpr eq

/-- The decision that `t` is the midpoint of `a` and the Collection of `t` and `b` places `t` one
third of the way from `a` to `b`. It is equivalent to `halfTie t a b` with one tie at `t`, and,
given a label `m` passing the midpoint test for `a` and `b`, to two half-distance ties.
All three tests begin with the tie `halfTie t a b`. When it fails, all three fail. When
the tie holds, Participation excludes both endpoints. The half-distance equality then
excludes the midpoint `m` of the endpoints. -/
theorem Laws.third (ab : a ≠ b) :
    (s.M (atom a) (atom t) (two t b) ↔
      s.point t = (1/3:ℝ) • ((2:ℝ) • s.point a + s.point b)) ∧
    (s.M (atom a) (atom t) (two t b) ↔
      s.halfTie t a b ∧ s.tie (atom t) (two t a) (two a b)) ∧
    (∀ m, s.M (atom a) (atom m) (atom b) →
      (s.M (atom a) (atom t) (two t b) ↔ s.halfTie t a b ∧ s.halfTie t m a)) := by
  have h := s.model.represents
  have g := s.third_position (t := t) ab
  by_cases k : s.halfTie t a b
  swap
  · exact ⟨g,iff_of_false (fun m => k m.1) (fun l => k l.1),
      fun _ _ => iff_of_false (fun m => k m.1) (fun l => k l.1)⟩
  obtain ⟨at',tb⟩ := Laws.halfTie_ne k
  refine ⟨g,g.trans (shallow_third h at' ab tb).symm,fun m mid => ?_⟩
  obtain ⟨am,-,mb⟩ := mid.ne
  have tm : t ≠ m := by
    rintro rfl
    have e := (half_dist h at'.symm tb ab).mp k
    rw [(h.midpoint_test am ab mb).mp mid,dist_mid_left,dist_mid_right] at e
    exact ab (h.1 (dist_eq_zero.mp (by linarith [dist_nonneg (x := s.point a) (y := s.point b)])))
  exact g.trans (narrow_third h at' tb tm mid).symm

/-- Reuse the unique existing third, or add one fresh label preserving all old answers. -/
theorem Laws.third_possible (ab : a ≠ b) :
    (∃! t, s.M (atom a) (atom t) (two t b)) ∨
    ∃ next : Laws (Option I), Extends s next ∧
      next.M (atom (some a)) (atom none) (two none (some b)) :=
  s.model.represents.reuse_or_create (fun _ => s.third_position ab)
    fun _ r => (r.third (by simp) (by simp [ab]) (by simp)).mpr rfl

/-- The plan for each recipe reaches its value on every consistent branch in `size r` steps. -/
theorem Laws.recipe {J : Type*} [Fintype J] [DecidableEq J] (w : Laws J) (r : Recipe J) :
    Certified w.point r (value w.point r) := certify w.point r

/-- When `b` is the midpoint of `a` and `c`, an extension adds a fresh label completing a cross. -/
theorem Laws.make_cross {c : I} (mid : s.M (atom a) (atom b) (atom c)) :
    ∃ next : Laws (Option I), Extends s next ∧ Cross next (some a) (some b) (some c) none := by
  have q := s.domain mid.1.1
  obtain ⟨next,h,t,k,-⟩ := s.adjoin_pair b a (mt (congrArg atom) q.px)
  exact ⟨next,h,h.mid mid,t,k a c (mt (congrArg atom) q.xy) mid⟩

/-- The fourth corner of the square on `b`, `c` and `d` is a unique existing label, or an extension
adds it as a fresh label. -/
theorem Cross.complete {s : Laws I} {c d : I} (f : Cross s a b c d) :
    (∃! r, s.M (atom c) (two b r) (atom d)) ∨
    ∃ next : Laws (Option I), Extends s next ∧
      next.M (atom (some c)) (two (some b) none) (atom (some d)) := by
  obtain ⟨bc,bd,cd⟩ := f.arms
  obtain ⟨h,o,_,u,v,k⟩ := f.coordinates
  let p := s.atUnit b c
  refine h.reuse_or_create (x := p c + p d) (fun r => ⟨f.corner,fun g => ?_⟩) fun next l => ?_
  · rw [h.square o u v k,o,square_iff u v k]
    exact g
  have z : System.insert p (p c + p d) (some b) = 0 := o
  apply (l.square (b := some b) (c := some c) (d := some d) z u v k).mpr
  change dist (p c + p d) (p c) = 1 ∧ dist (p c + p d) (p d) = 1 ∧
    dist (p b) (p c + p d) = dist (p c) (p d)
  change p b = 0 at o
  rw [o]
  exact (square_iff u v k).mpr rfl

end ReasonSpace.Paper
