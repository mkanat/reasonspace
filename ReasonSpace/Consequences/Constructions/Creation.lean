module

public import ReasonSpace.Consequences.Decisions.Comparisons
public import ReasonSpace.Consequences.Geometry.Axes
public import ReasonSpace.Consequences.Constructions.Continuation

@[expose] public section

/-! §34. An extension preserves the domain and both answer bits on the
entire old language. The new label occurs only at the enlarged stage. -/
noncomputable section
namespace ReasonSpace.Paper
universe u
variable {I : Type u} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The list `x` on the enlarged labels, with no share on the new label `none`. -/
def keep (x : W I) : W (Option I)
  | none => 0
  | some i => x i

theorem keep_inj : Function.Injective (keep (I := I)) :=
  fun _ _ h => funext fun i => congrFun h (some i)

variable [Fintype I] {s : Laws I} {p : I → V} {t x y : W I}

/-- A list stays valid on the enlarged labels exactly when it was valid. -/
theorem keep_valid : Valid (keep x) ↔ Valid x := by
  constructor
  · intro h
    refine ⟨?_,by simpa [Fintype.sum_option,keep] using h.mass,fun i => h.nn (some i)⟩
    exact Filter.Eventually.mono h.count (fun _ g i => g (some i))
  intro h
  refine ⟨?_,by simpa [Fintype.sum_option,keep] using h.mass,?_⟩
  · apply Filter.Eventually.mono h.count
    rintro n g (_|i)
    · exact ⟨0,by simp [keep]⟩
    exact g i
  rintro (_|i)
  · exact le_rfl
  exact h.nn i

/-- A question is permissible on the enlarged labels exactly when it was permissible before. -/
theorem keep_ask : Ask (keep t) (keep x) (keep y) ↔ Ask t x y := by
  constructor
  · intro a
    refine ⟨keep_valid.mp a.subject,keep_valid.mp a.first,keep_valid.mp a.second,
      mt (congrArg keep) a.px,mt (congrArg keep) a.py,mt (congrArg keep) a.xy,?_⟩
    obtain ⟨(_|i),(_|j),(_|k),g,h,l,r,u,v⟩ := a.reps <;>
      simp only [keep, lt_self_iff_false, ne_eq, Option.some.injEq] at g h l r u v
    exact ⟨i,j,k,g,h,l,r,u,v⟩
  intro a
  obtain ⟨i,j,k,g,h,l,r,u,v⟩ := a.reps
  exact { subject := keep_valid.mpr a.subject, first := keep_valid.mpr a.first,
          second := keep_valid.mpr a.second, px := keep_inj.ne a.px, py := keep_inj.ne a.py,
          xy := keep_inj.ne a.xy,
          reps := ⟨some i,some j,some k,g,h,l,
            mt Option.some.inj r,mt Option.some.inj u,mt Option.some.inj v⟩ }

/-- `next` gives the same answer as `s` to every question in the old language. -/
def Extends (s : Laws I) (next : Laws (Option I)) :=
  ∀ t x y, next.r (keep t) (keep x) (keep y) ↔ s.r t x y

omit [Fintype I] in
theorem keep_atom (a : I) : keep (atom a) = atom (some a) := by
  classical
  funext i
  cases i <;> simp [keep]

omit [Fintype I] in
theorem keep_pair (x y : W I) : keep (pair x y) = pair (keep x) (keep y) := by
  funext i
  cases i <;> simp [keep,pair]

/-- An extension keeps every tie among individual labels. -/
theorem Extends.tie {next : Laws (Option I)} {a b c : I} (h : Extends s next) (t : s.tie (atom a)
    (atom b) (atom c)) :
    next.tie (atom (some a)) (atom (some b)) (atom (some c)) := by
  simpa only [keep_atom] using
    (show next.tie (keep (atom a)) (keep (atom b)) (keep (atom c)) from
      ⟨(h _ _ _).mpr t.1,(h _ _ _).mpr t.2⟩)

/-- An extension keeps every midpoint decision among individual labels. -/
theorem Extends.mid {next : Laws (Option I)} {a b c : I} (h : Extends s next) (m : s.M (atom a)
    (atom b) (atom c)) :
    next.M (atom (some a)) (atom (some b)) (atom (some c)) := by
  refine ⟨h.tie m.1,?_⟩
  simpa only [Laws.tie,keep_pair,keep_atom] using
    And.intro ((h _ _ _).mpr m.2.1) ((h _ _ _).mpr m.2.2)

/-- Drawing a new label leaves the mark of every old list unchanged. -/
theorem keep_mark (p : I → V) (v : V) (x : W I) :
    mark (System.insert p v) (keep x) = mark p x := by
  simp [mark,Fintype.sum_option,keep,System.insert]

/-- A fresh label drawn at an unoccupied point gives an extension represented by the enlarged
drawing. -/
theorem RepresentsAll.create (h : RepresentsAll p s) {v : V} (g : v ∉ Set.range p) :
    ∃ next : Laws (Option I), Extends s next ∧ RepresentsAll (System.insert p v) next := by
  refine ⟨ofDrawing _ (System.insert_inj h.1 g),?_,converse ..⟩
  intro a b c
  change read (System.insert p v) (keep a) (keep b) (keep c) ↔ _
  rw [h.2,read,read,Predict,Predict,keep_ask,keep_mark,keep_mark,keep_mark]

/-- Reuse the unique label drawn at `x`, or add one fresh label drawn there. The predicate `P`
holds exactly for the labels drawn at `x`, and every extension representing the fresh label
satisfies `Q`. -/
theorem RepresentsAll.reuse_or_create (h : RepresentsAll p s) {x : V} {P : I → Prop}
    {Q : Laws (Option I) → Prop} (char : ∀ i, P i ↔ p i = x)
    (new : ∀ next, RepresentsAll (System.insert p x) next → Q next) :
    (∃! i, P i) ∨ ∃ next : Laws (Option I), Extends s next ∧ Q next := by
  by_cases used : x ∈ Set.range p
  · obtain ⟨i,g⟩ := used
    exact Or.inl ⟨i,(char i).mpr g,fun j k => h.1 (((char j).mp k).trans g.symm)⟩
  obtain ⟨next,e,r⟩ := h.create used
  exact Or.inr ⟨next,e,new next r⟩

/-- The drawing still represents the answers after placing it at height zero in one more
dimension. -/
theorem RepresentsAll.enlarge (h : RepresentsAll p s) : RepresentsAll (old ∘ p) s := by
  have e (x : W I) : mark (old ∘ p) x = old (mark p x) := by
    simp only [mark,Function.comp_apply,old,axis,← WithLp.toLp_smul,Prod.smul_mk,smul_eq_mul,mul_zero,
      ← WithLp.toLp_sum,WithLp.toLp.injEq]
    ext <;> simp [Prod.fst_sum,Prod.snd_sum]
  refine ⟨fun i j g => h.1 (congrArg (fun v : Plus V => v.ofLp.1) g),?_⟩
  rw [h.2]
  funext a b c
  simp only [read,Predict,e,old_dist]

/-- Some pair of distinct labels has an unoccupied midpoint, so an extension adds a fresh label
with both midpoint decisions there. -/
theorem Laws.fresh [Nontrivial I] (s : Laws I) :
    ∃ next : Laws (Option I), Extends s next ∧
      ∃ a b : I, a ≠ b ∧ next.M (atom (some a)) (atom none) (atom (some b)) := by
  obtain ⟨V,gr,ip,_,_,p,h⟩ := s.representation
  obtain ⟨a,b,ab,g⟩ := fresh_midpoint p h.1
  obtain ⟨next,k,l⟩ := h.create g
  refine ⟨next,k,a,b,ab,?_⟩
  rw [l.midpoint_test (by simp) (by simp [ab]) (by simp)]
  rfl

/-- The laws can be extended by one fresh label `n` times in succession. -/
def Continues : ℕ → {I : Type u} → [Fintype I] → Laws I → Prop
  | 0, _, _, _ => True
  | n+1, I, _, s => ∃ next : Laws (Option I), Extends s next ∧ Continues n next

/-- T8. Every system extends by `n` fresh labels in succession, preserving every old answer. -/
theorem Laws.continues (s : Laws I) (n : ℕ) : Continues n s := by
  induction n generalizing I with
  | zero => trivial
  | succ n ih =>
    obtain ⟨V,gr,ip,_,_,p,h⟩ := s.representation
    obtain ⟨next,e,_⟩ := h.enlarge.create (v := axis 0 1) (by
      rintro ⟨i,g⟩;exact (adjoin (0:V) 1 one_pos).2.1 (p i) g.symm)
    exact ⟨next,e,ih next⟩

/-- Starting with no labels, the system continues through any finite number of creations. -/
theorem from_empty (n : ℕ) : Continues n (blank Empty (by simp)) :=
  Laws.continues _ _

end ReasonSpace.Paper
