module

public import ReasonSpace.Consequences.Constructions.Grid
public import ReasonSpace.Consequences.Constructions.FiniteSearch

@[expose] public section

/-! A recipe is realized by a finite history. Each step has a new label,
a completion extending every old answer, and the two legal decisions.
The sets and drawings in this file are certificates for that assertion. -/
noncomputable section
namespace ReasonSpace.Paper
universe u
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
/-- A stage of construction: finitely many labels, their decisions, and a drawing representing
them. -/
structure Display (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  /-- The labels at this stage. -/
  labels : Type u
  /-- There are finitely many labels. -/
  finite : Fintype labels
  /-- The answers on these labels. -/
  decisions : @Laws labels finite
  /-- The point of each label. -/
  drawing : labels → V
  /-- The drawing represents every answer. -/
  verifies : @RepresentsAll labels V finite _ _ drawing decisions

attribute [instance] Display.finite
namespace Display
variable {d f g : Display.{u} V}

/-- Some label of the display is drawn at `x`. -/
def Has (d : Display.{u} V) (x : V) := x ∈ Set.range d.drawing

/-- At each addition choose which role the new label fills. -/
inductive History (d : Display.{u} V) : Display.{u} V → Prop
  /-- No additions. -/
  | start : History d d
  /-- Add one fresh label drawn at `x`, preserving every old answer, with the decision that it is
  the midpoint of `i` and `j` or that `j` is the midpoint of `i` and the new label. -/
  | step {f : Display.{u} V} (h : History d f)
      {next : Laws (Option f.labels)} {x : V}
      (ok : Extends f.decisions next)
      (h' : RepresentsAll (System.insert f.drawing x) next)
      (i j : f.labels) (test :
        next.M (atom (some i)) (atom none) (atom (some j)) ∨
        next.M (atom (some i)) (atom (some j)) (atom none)) :
      History d ⟨_,inferInstance,next,_,h'⟩

/-- A history followed by another is a history. -/
theorem History.thenDo (h : History d f) (k : History f g) : History d g := by
  induction k with
  | start => exact h
  | step _ ok u i j test ih => exact ih.step ok u i j test

/-- A point drawn at one stage remains drawn at every later stage. -/
theorem History.retain (h : History d f) {x : V} (a : d.Has x) : f.Has x := by
  induction h with
  | start => exact a
  | step _ _ _ _ _ _ ih =>
    obtain ⟨i,e⟩ := ih
    exact ⟨some i,e⟩

end Display

namespace FiniteSearch
open Display
variable {I : Type u}

/-- Bound the number of questions on every branch. Charge each scan its
worst case and each creation the two decisions in its request. -/
def Within : {J : Type u} → Plan J → [DecidableEq J] → ℕ → Prop
  | _,.done _,_,_ => True
  | J,.step o a b reuse fresh,_,limit =>
    ∀ xs : List J, xs.Nodup → (∀ i, i ∈ xs) →
      let cost := (choose o a b xs).bound
      cost + 2 ≤ limit ∧
      (∀ j, Within (reuse j) (limit - cost)) ∧ Within fresh (limit - cost - 2)

/-- After j operations there are at most k+j labels. Charge two questions
per non-endpoint and two for creation. Sum over j from 0 to n-1. Subtraction
truncates at zero, so `k - 2` is `max (k - 2) 0` and the bound holds for every
initial label count. -/
def budget (k n : ℕ) := 2 * n * (k - 2) + n * (n + 1)

/-- Question bound. A plan of `n` steps starting from `k` labels asks at most `budget k n`
questions on every branch. Each candidate costs at most two Similarity questions. The scan
uses only whether each answer is a tie, and it stops at the first match. Creating a label
costs two further decisions. The bound charges every scan its worst case. Each step adds at most one
label, which is why the count grows with the step. -/
theorem Steps.within [Fintype I] [DecidableEq I] {plan : Plan I} {n limit : ℕ}
    (steps : Steps plan n) (enough : budget (Fintype.card I) n ≤ limit) :
    Within plan limit := by
  induction n generalizing I limit with
  | zero =>
    cases plan with
    | done => trivial
    | step => obtain ⟨m,e,_⟩ := steps; omega
  | succ n ih =>
    cases plan with
    | done => cases (show n+1 = 0 from steps)
    | step o a b reuse fresh =>
      obtain ⟨m,e,r,f⟩ := steps
      cases Nat.succ.inj e
      intro xs nodup full
      have h := bound o a b xs nodup full
      have k : (choose o a b xs).bound + 2 + budget (Fintype.card I + 1) n ≤ limit := by
        apply le_trans _ enough
        unfold budget
        have inc : Fintype.card I + 1 - 2 ≤ Fintype.card I - 2 + 1 := by omega
        nlinarith [Nat.mul_le_mul_left (2*n) inc]
      have mono : budget (Fintype.card I) n ≤ budget (Fintype.card I + 1) n :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
      refine ⟨by omega,fun j => ih (r j) ?_,ih f ?_⟩
      · omega
      · rw [Fintype.card_option]
        omega

/-- Run a certified plan from the current stage, scanning each label once.
The history records every fresh label and the legal decisions that placed it. -/
theorem Good.history [Fintype I] [DecidableEq I] {s : Laws I} {p : I → V} {x : V}
    {plan : Plan I} {n : ℕ} (good : Good x plan p) (steps : Steps plan n)
    (h : RepresentsAll p s) :
    let start : Display.{u} V := ⟨I,inferInstance,s,p,h⟩
    ∃ e, start.History e ∧ e.Has x := by
  classical
  induction n generalizing I with
  | zero =>
    cases plan with
    | done i => exact ⟨_,.start,i,good⟩
    | step => obtain ⟨_,e,_⟩ := steps; omega
  | succ n ih =>
    cases plan with
    | done => cases (show n+1 = 0 from steps)
    | step op a b reuse fresh =>
      obtain ⟨m,e,old,new⟩ := steps
      cases Nat.succ.inj e
      let bits (q : Test I) :=
        (decide (s.tie (atom q.t) (atom q.a) (atom q.b)),
         decide (s.tie (atom q.a) (atom q.t) (two q.a q.b)))
      have ok : Agrees s bits := by intro q; simp [bits]
      let xs := (Finset.univ : Finset I).toList
      have k := good s h bits ok xs (by simp [xs])
      cases result : (choose op a b xs).run bits <;> rw [result] at k
      · obtain ⟨⟨next,ext,rep,test⟩,rest⟩ := k
        obtain ⟨e,hist,hit⟩ := ih rest new rep
        refine ⟨e,Display.History.thenDo (.step .start ext rep a b ?_) hist,hit⟩
        cases op
        · exact Or.inl test
        exact Or.inr test
      exact ih k (old _) h

/-- The plan for `r` reaches `x` on every consistent branch and takes exactly
`size r` steps on every branch. `Certified.within` bounds the number of
questions, and `Certified.history` gives every completion a history that
realizes `x`. -/
def Certified [Fintype I] [DecidableEq I] (p : I → V) (r : Recipe I) (x : V) :=
  Good x (program r) p ∧ Steps (program r) (size r)

namespace Certified
variable [Fintype I] [DecidableEq I] {p : I → V} {r : Recipe I} {x : V}

/-- Every branch asks at most `budget (Fintype.card I) (size r)` questions. -/
theorem within (c : Certified p r x) :
    Within (program r) (budget (Fintype.card I) (size r)) :=
  c.2.within le_rfl

/-- Every system of laws drawn by `p` has a history that realizes `x`. -/
theorem history (c : Certified p r x) (s : Laws I) (h : RepresentsAll p s) :
    let start : Display.{u} V := ⟨I,inferInstance,s,p,h⟩
    ∃ e, start.History e ∧ e.Has x :=
  c.1.history c.2 h

end Certified

/-- Every recipe is certified to reach its value. -/
theorem certify [Fintype I] [DecidableEq I] (p : I → V) (r : Recipe I) :
    Certified p r (value p r) :=
  ⟨recipe_correct r p,recipe_steps r⟩

end FiniteSearch

open Display FiniteSearch
variable {D : Type*} {v : D → V}

/-- A reachable point has a recipe from any labels for the origin and the unit points. -/
theorem Reach.recipe {I : Type u} {p : I → V} {x : V} (g : Reach v x) {o : I} (zero : p o = 0)
    (ends : ∀ i, ∃ j, p j = v i) : ∃ r : Recipe I, value p r = x := by
  induction g with
  | origin => exact ⟨.leaf o,zero⟩
  | unit i =>
    obtain ⟨j,e⟩ := ends i
    exact ⟨.leaf j,e⟩
  | mean _ _ l r =>
    obtain ⟨a,rfl⟩ := l
    obtain ⟨b,rfl⟩ := r
    exact ⟨.pair .bisect a b,rfl⟩
  | extend _ _ l r =>
    obtain ⟨a,rfl⟩ := l
    obtain ⟨b,rfl⟩ := r
    exact ⟨.pair .extend a b,rfl⟩

/-- Run the recipe's compiled plan in the given display. -/
theorem Display.realize (d : Display.{u} V) (r : Recipe d.labels) :
    ∃ f : Display.{u} V, History d f ∧ f.Has (value d.drawing r) := by
  classical
  exact (certify d.drawing r).history d.decisions d.verifies
end ReasonSpace.Paper
