module

public import ReasonSpace.Consequences.Constructions.Frames

@[expose] public section

/-! T7–T8. Retain old decisions while adding both ends of each new ruler. -/
namespace ReasonSpace.Paper
universe u v
variable {I : Type u} [Fintype I] {s : Laws I} {next : Laws (Option I)} {a b c : I}

/-- If `b` is the midpoint of `a` and `c`, no extension decides that the new label is also their
midpoint. -/
theorem Laws.incompatible (m : s.M (atom a) (atom b) (atom c)) (h : Extends s next) :
    ¬next.M (atom (some a)) (atom none) (atom (some c)) :=
  fun t => Option.some_ne_none _ (next.unique (h.mid m) t)

namespace Frame
variable {D : Type v} {lo hi : D → I} {u : I}

/-- Ruler ends carried to the twice-enlarged labels, with `x` as the end of the new ruler `none`. -/
def liftEnd (x : Option (Option I)) (e : D → I) : Option D → Option (Option I)
  | none => x
  | some i => some (some (e i))

/-- §42. Two fresh labels add a new ruler through the center, perpendicular to every old ruler. -/
theorem extend (f : Frame s b u lo hi) :
    ∃ (t : Laws (Option I)) (w : Laws (Option (Option I))), Extends s t ∧ Extends t w ∧
      Frame w (some (some b)) (some (some u)) (liftEnd none lo) (liftEnd (some none) hi) := by
  obtain ⟨t,h,r,k,w,g,m⟩ := s.adjoin_pair b u f.unit
  have z (i : D) := g.tie (k _ _ (f.ends i).ne.2.1 (f.ends i))
  refine ⟨t,w,h,g,by simp [f.unit],?_,?_,?_⟩
  · rintro (_|i)
    · exact m
    exact g.mid (h.mid (f.ends i))
  · rintro (_|i)
    · exact Or.inr (g.tie r)
    rcases f.radius i with e|y
    · exact Or.inl (congrArg (fun j => some (some j)) e)
    exact Or.inr (g.tie (h.tie y))
  rintro (_|i) (_|j) ne
  · exact (ne rfl).elim
  · exact Or.inl (z j)
  · exact Or.inr (z i)
  exact (f.cross i j (mt (congrArg some) ne)).imp
    (fun e => g.tie (h.tie e)) (fun e => g.tie (h.tie e))

/-- Each step of the ladder adds two labels in successive extensions.
The frame at the last step has exactly the requested rank. -/
def Ladder : ℕ → ℕ → {J : Type u} → [Fintype J] → Laws J → J → J →
    {K : Type v} → (K → J) → (K → J) → Prop
  | 0,n,_,_,t,b,u,_,l,r => Frame t b u l r ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range (t.atUnit b u ∘ r))) = n
  | k+1,n,J,_,t,b,u,_,l,r => ∃ (w : Laws (Option J)) (z : Laws (Option (Option J))),
      Extends t w ∧ Extends w z ∧ Ladder k n z (some (some b)) (some (some u))
        (liftEnd none l) (liftEnd (some none) r)

/-- A frame with `D` rulers extends through `n` ladder steps to rank `card D + n`. -/
theorem ladder [Fintype D] (f : Frame s b u lo hi) (n : ℕ) :
    Ladder n (Fintype.card D + n) s b u lo hi := by
  induction n generalizing I D with
  | zero => exact ⟨f,f.rank⟩
  | succ n ih =>
    obtain ⟨t,w,h,g,k⟩ := f.extend
    refine ⟨t,w,h,g,?_⟩
    simpa only [Fintype.card_option,Nat.add_assoc,Nat.add_comm 1 n] using ih k

end Frame

/-- Starting from two labels that fix the unit and no axes, `n` ladder steps reach a
frame of rank exactly `n`. -/
theorem Laws.dimensions (s : Laws I) (ab : a ≠ b) (n : ℕ) :
    Frame.Ladder n n s a b (Empty.elim : Empty → I) Empty.elim := by
  have f : Frame s a b (Empty.elim : Empty → I) Empty.elim :=
    ⟨ab,fun i => i.elim,fun i => i.elim,fun i => i.elim⟩
  simpa using f.ladder n

end ReasonSpace.Paper
