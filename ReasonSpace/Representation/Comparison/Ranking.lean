module

public import ReasonSpace.Representation.Comparison.Addition

@[expose] public section

/-! §§16 and 19. The ranking of changes at a full base and its null subgroup. -/
noncomputable section
namespace ReasonSpace.Paper
open Filter
variable {I : Type*} [Fintype I] {p : W I} {x y z : G I}

theorem half_add_sub (x y : G I) : half (x+y) - half (y-x) = x := by
  ext1;simp only [half_val,AddSubgroup.coe_add,AddSubgroup.coe_sub];module
theorem half_add_add (x y : G I) : half (x+y) + half (y-x) = y := by
  ext1;simp only [half_val,AddSubgroup.coe_add,AddSubgroup.coe_sub];module

/-- Shifting `p` by `x` in either direction keeps every share positive. -/
structure Room (p : W I) (x : G I) : Prop where
  /-- The shift by `x` is full. -/
  pos : Full (atShift p x)
  /-- The shift by `-x` is full. -/
  neg : Full (atShift p (-x))

/-- `Box` is room for both alternatives. -/
theorem box_iff_room {z u : G I} : Box p z u ↔ Room p (z-u) ∧ Room p (z+u) :=
  ⟨fun h => ⟨⟨h.lo,h.nlo⟩,⟨h.hi,h.nhi⟩⟩,fun ⟨a,b⟩ => ⟨a.pos,b.pos,a.neg,b.neg⟩⟩

/-- At a full list, every sufficiently halved change has room in both directions. -/
theorem Full.room (a : Full p) (x : G I) : ∀ᶠ n in atTop, Room p (cut n x) := by
  filter_upwards [a.shift x,a.shift (-x)] with n l r
  rw [cut_neg] at r
  exact ⟨l,r⟩

/-- A full list used as the reference subject for comparing changes, given at
least three labels. -/
structure Base {I : Type*} [Fintype I] (s : Laws I) where
  /-- The reference subject. -/
  p : W I
  /-- Every label has a positive share in the reference subject. -/
  hp : Full p
  /-- There are at least three labels. -/
  three : 3 ≤ Fintype.card I

namespace Base
variable {s : Laws I} (c : Base s)

/-- The sign of two changes, read at the reference subject. -/
abbrev Sign (x y : G I) := s.Sign c.p x y
/-- The change `x` is no larger than `y`, read from the sign at the base. -/
def le (x y : G I) := c.Sign (x+y) (y-x)
/-- `x ≤ y` is the sign of `(x+y)/2` and `(y-x)/2`. -/
theorem compare (x y : G I) : c.le x y ↔ c.Sign (half (x+y)) (half (y-x)) := by
  unfold le Sign
  change _ ↔ s.Sign c.p (cut 1 _) (cut 1 _)
  rw [s.sign_cut,s.sign_cut₂]

/-- `y ≤ x` is the sign of `-(x+y)` and `y-x`. -/
theorem reverse (x y : G I) : c.le y x ↔ c.Sign (-(x+y)) (y-x) := by
  unfold le Sign
  rw [s.sign_reverse c.three c.hp,neg_sub,add_comm]

/-- Any two changes are comparable at the base. -/
theorem total (x y : G I) : c.le x y ∨ c.le y x := by
  rw [c.reverse x y];exact s.sign_total c.three c.hp ..

/-- Every change is no larger than itself. -/
theorem refl (x : G I) : c.le x x := (c.total x x).elim id id

/-- `F_P(x,y)` or `F_P(-x,y)` is nonnegative at the base. -/
theorem sign_total (x y : G I) : c.Sign x y ∨ c.Sign (-x) y := s.sign_total c.three c.hp ..
/-- The sign at the base is symmetric. -/
theorem sym (x y : G I) : c.Sign x y ↔ c.Sign y x := s.sign_sym
/-- `F_P(-x,y) ≥ 0` exactly when `F_P(x,-y) ≥ 0`. -/
theorem flip (x y : G I) : c.Sign (-x) y ↔ c.Sign x (-y) := s.sign_reverse c.three c.hp
/-- Addition of nonnegative signs at the base (Lemma 18). -/
theorem add (a : c.Sign x z) (b : c.Sign y z) : c.Sign (x+y) z := s.sign_add c.three c.hp a b
/-- Doubling the first argument preserves the sign. -/
theorem double (x y : G I) : c.Sign (x+x) y ↔ c.Sign x y := by
  have h := s.sign_cut (p := c.p) (z := x+x) (u := y) 1
  change c.Sign (half (x+x)) y ↔ _ at h
  rw [half_double] at h;exact h.symm

/-- Halving both changes `n` times preserves their comparison. -/
theorem scale (x y : G I) (n : ℕ) : c.le (cut n x) (cut n y) ↔ c.le x y := by
  unfold le Sign
  rw [← cut_add,← cut_sub,s.sign_cut,s.sign_cut₂]

/-- Reversing a change preserves its comparison with another. -/
theorem even (x y : G I) : c.le (-x) y ↔ c.le x y := by
  unfold le
  rw [neg_add_eq_sub,sub_neg_eq_add,add_comm y,c.sym]

/-- The diagonal sign `F_P(x,x)` is nonnegative. -/
theorem diag (x : G I) : c.Sign x x := by
  rcases c.sign_total x x with h|h
  · exact h
  exact s.sign_null c.three c.hp x h x

/-- The zero change is no larger than any change. -/
theorem least (x : G I) : c.le 0 x := by unfold le;rw [zero_add,sub_zero];exact c.diag _

/-- §19. The null changes at the base: `F_P(x,z) ≥ 0`, hence `F_P(x,z) = 0`, for every
change `z`. -/
def kernel : AddSubgroup (G I) where
  carrier := {x | ∀ z, c.Sign x z}
  zero_mem' := fun _ => .inl rfl
  add_mem' := fun a b z => c.add (a z) (b z)
  neg_mem' := fun {_x} h z => (c.flip ..).mpr (h (-z))

/-- A change is no larger than zero exactly when it is null. -/
theorem null (x : G I) : c.le x 0 ↔ x ∈ c.kernel := by
  unfold le
  rw [add_zero,zero_sub,← c.flip]
  exact ⟨fun h => s.sign_null c.three c.hp x h,fun h => c.kernel.neg_mem h x⟩

/-- Adding a null change to the first argument preserves every sign. -/
theorem change (h : x-y ∈ c.kernel) (z : G I) : c.Sign x z ↔ c.Sign y z := by
  constructor
  · intro a
    have k := c.add (c.kernel.neg_mem h z) a
    rwa [neg_sub,sub_add_cancel] at k
  · intro a
    have k := c.add (h z) a
    rwa [sub_add_cancel] at k

/-- Changes that differ by a null change compare alike with every change. -/
theorem congr (h : x-y ∈ c.kernel) (z : G I) : (c.le x z ↔ c.le y z) ∧ (c.le z x ↔ c.le z y) := by
  unfold le
  constructor
  · rw [c.change (x := x+z) (y := y+z) (by simpa using h),c.sym,
      c.change (x := z-x) (y := z-y) (by
        rw [show z-x-(z-y) = -(x-y) by abel];exact c.kernel.neg_mem h),c.sym]
  · rw [c.change (x := z+x) (y := z+y) (by simpa using h),c.sym,
      c.change (x := x-z) (y := y-z) (by simpa using h),c.sym]

/-- Two distinct nonzero changes with room give a permissible question at the base. -/
theorem question (a : Room c.p x) (b : Room c.p y) (hx : x ≠ 0) (hy : y ≠ 0) (ne : x ≠ y) :
    Ask c.p (atShift c.p x) (atShift c.p y) :=
  c.hp.ask c.three a.pos.toValid b.pos.toValid (atShift_ne _ hx).symm (atShift_ne _ hy).symm
    ((atShift_inj _).ne ne)

/-- For distinct nonzero changes with room, `x ≤ y` is the answer at the base comparing `p+x` with
`p+y`. -/
theorem le_iff (a : Room c.p x) (b : Room c.p y) (hx : x ≠ 0) (hy : y ≠ 0) (ne : x ≠ y) :
    c.le x y ↔ s.r c.p (atShift c.p x) (atShift c.p y) := by
  by_cases e : x+y = 0
  · have eq : pair (atShift c.p x) (atShift c.p y) = c.p := by
      rw [eq_neg_of_add_eq_zero_right e,pair_atShift_neg]
    refine iff_of_true (.inl e) ?_
    have r := s.balance (x := atShift c.p x) (y := atShift c.p y)
      (by rw [eq]; exact c.question a b hx hy ne)
    rwa [eq] at r
  have f : Box c.p (half (x+y)) (half (y-x)) :=
    box_iff_room.mpr ⟨by rwa [half_add_sub],by rwa [half_add_add]⟩
  have g : Guard (half (x+y)) (half (y-x)) :=
    ⟨half_ne_zero e,half_ne_zero (sub_ne_zero.mpr ne.symm),by rwa [half_add_sub],
        by rwa [half_add_add]⟩
  rw [c.compare,Sign,s.local_read f g,Laws.slot,half_add_sub,half_add_add]

/-- The comparison of changes at the base is transitive. -/
theorem trans (a : c.le x y) (b : c.le y z) : c.le x z := by
  by_cases hx : x = 0
  · rw [hx];exact c.least _
  by_cases hy : y = 0
  · subst y;exact (c.congr (y := 0) (by rw [sub_zero];exact (c.null _).mp a) z).1.mpr (c.least _)
  by_cases hz : z = 0
  · subst z;exact (c.congr (y := 0) (by rw [sub_zero];exact (c.null _).mp b) x).2.mp a
  by_cases xy : x = y
  · rwa [xy]
  by_cases yz : y = z
  · rwa [← yz]
  by_cases xz : x = z
  · rw [xz];exact c.refl _
  obtain ⟨k,l,m,r⟩ := ((c.hp.room x).and ((c.hp.room y).and (c.hp.room z))).exists
  have f := cut_ne k hx
  have g := cut_ne k hy
  have h := cut_ne k hz
  rw [← c.scale x y k,c.le_iff l m f g ((cut_inj k).ne xy)] at a
  rw [← c.scale y z k,c.le_iff m r g h ((cut_inj k).ne yz)] at b
  rw [← c.scale x z k,c.le_iff l r f h ((cut_inj k).ne xz)]
  exact s.trans a b (c.question l r f h ((cut_inj k).ne xz))

/-- Special case of Lemma 17: shifting the base by `y` preserves the comparison of `x` with `y`.
Any two full bases are handled later by `Base.common_sign` (§21). -/
theorem shift_eq (d : Base s) (h : atShift c.p y = d.p) (x : G I) :
    c.le x y ↔ d.le x y := by
  rw [c.compare,d.compare]
  exact s.detour c.three c.hp d.hp (by rw [half_add_add];exact h)
end Base
end ReasonSpace.Paper
