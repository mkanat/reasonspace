module

public import ReasonSpace.Consequences.Constructions.Creation
public import ReasonSpace.Consequences.Constructions.Candidates

@[expose] public section

/-! A check of the adaptive search in §35. The program has access to
label identity, an enumeration and the two legal tie answers only.
The drawing certifies the choices made by the program. -/
namespace ReasonSpace.Paper.FiniteSearch
universe u
variable {I : Type u}

/-- The two operations of a recipe. -/
inductive Op where
  /-- The midpoint of the two inputs. -/
  | bisect
  /-- The reflection of the first input through the second. -/
  | extend

/-- The two legal questions in M(a,t,b). -/
structure Test (I : Type u) where
  /-- The first endpoint. -/
  a : I
  /-- The middle label. -/
  t : I
  /-- The second endpoint. -/
  b : I
  /-- The first endpoint and the middle label differ. -/
  at' : a ≠ t
  /-- The endpoints differ. -/
  ab : a ≠ b
  /-- The middle label and the second endpoint differ. -/
  tb : t ≠ b

/-- Leaves either reuse a label or request a new one. -/
inductive Tree (I : Type u) where
  /-- Return a reused label, or `none` to request a fresh one. -/
  | stop : Option I → Tree I
  /-- Ask both questions of a test; reuse the candidate if both ties hold, else continue. -/
  | ask : Test I → I → Tree I → Tree I

/-- The label a tree returns for the given answer bits, or `none` when creation is required. -/
def Tree.run (answers : Test I → Bool × Bool) : Tree I → Option I
  | .stop i => i
  | .ask q i more =>
    let bits := answers q
    if bits.1 && bits.2 then some i else more.run answers

/-- The number of questions on the longest branch: two for each test. -/
def Tree.bound : Tree I → ℕ
  | .stop _ => 0
  | .ask _ _ more => 2 + more.bound

/-- The test whether candidate `i` is the target of `o` from `a` and `b`: `i` as their midpoint for
bisection, or `b` as the midpoint of `a` and `i` for extension. -/
def test (o : Op) (a b i : I) (ab : a ≠ b) (ai : a ≠ i) (bi : b ≠ i) : Test I :=
  match o with
  | .bisect => ⟨a,i,b,ai,ab,bi.symm⟩
  | .extend => ⟨a,b,i,ab,ai,bi⟩

/-- Test the listed candidates in order, skipping both endpoints, and stop at the first whose two
ties hold. -/
def scan [DecidableEq I] (o : Op) (a b : I) (ab : a ≠ b) : List I → Tree I
  | [] => .stop none
  | i :: rest =>
    let more := scan o a b ab rest
    if ai : a = i then more else
    if bi : b = i then more else .ask (test o a b i ab ai bi) i more

/-- The search for the target of `o` from `a` and `b`. Equal endpoints return `a` with no
questions. -/
def choose [DecidableEq I] (o : Op) (a b : I) (xs : List I) : Tree I :=
  if ab : a = b then .stop (some a) else scan o a b ab xs

/-- Exactly two questions for each candidate other than the endpoints
when the scan exhausts a duplicate-free enumeration. -/
theorem scan_bound [DecidableEq I] [Fintype I] (o : Op) {a b : I} (ab : a ≠ b)
    (xs : List I) (nodup : xs.Nodup) (full : ∀ i, i ∈ xs) :
    (scan o a b ab xs).bound = 2 * (Fintype.card I - 2) := by
  rw [← candidate_count ab xs nodup full]
  clear nodup full
  induction xs with
  | nil => simp [scan,Tree.bound,candidates]
  | cons i xs ih =>
    unfold candidates at *
    by_cases ai : a = i
    · subst i; simp [scan,ih]
    by_cases bi : b = i
    · subst i; simp [scan,ab,ih]
    simp [scan,ai,bi,Ne.symm bi,Tree.bound,ih,Nat.mul_add,Nat.add_comm]

/-- The search asks at most two questions for each label other than the endpoints. -/
theorem bound [DecidableEq I] [Fintype I] (o : Op) (a b : I) (xs : List I)
    (nodup : xs.Nodup) (full : ∀ i, i ∈ xs) :
    (choose o a b xs).bound ≤ 2 * (Fintype.card I - 2) := by
  unfold choose
  split
  · exact Nat.zero_le _
  next ab => exact (scan_bound o ab xs nodup full).le

variable [Fintype I] {s : Laws I} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : I → V} {answers : Test I → Bool × Bool}

/-- Both questions of a test are permissible. -/
theorem legal (q : Test I) :
    Ask (atom q.t) (atom q.a) (atom q.b) ∧ Ask (atom q.a) (atom q.t) (two q.a q.b) :=
  midpoint_questions q.at' q.ab q.tb

/-- The answer bits agree with `s` on both ties of every test. -/
def Agrees (s : Laws I) (answers : Test I → Bool × Bool) :=
  ∀ q, ((answers q).1 = true ↔ s.tie (atom q.t) (atom q.a) (atom q.b)) ∧
       ((answers q).2 = true ↔ s.tie (atom q.a) (atom q.t) (two q.a q.b))

/-- The point an operation places: the midpoint of `x` and `y`, or the reflection of `x`
through `y`. -/
noncomputable def target (o : Op) (x y : V) :=
  match o with
  | .bisect => midpoint ℝ x y
  | .extend => (2:ℝ) • y - x

/-- In a represented system, a candidate passes both tests exactly when it is drawn at the
target. -/
theorem hit (r : RepresentsAll p s) (ok : Agrees s answers)
    (o : Op) (a b i : I) (ab : a ≠ b) (ai : a ≠ i) (bi : b ≠ i) :
    let q := test o a b i ab ai bi
    ((answers q).1 && (answers q).2) = true ↔ p i = target o (p a) (p b) := by
  intro q
  rw [Bool.and_eq_true,(ok q).1,(ok q).2]
  change s.M (atom q.a) (atom q.t) (atom q.b) ↔ _
  rw [r.midpoint_test q.at' q.ab q.tb]
  cases o
  · rfl
  · exact extend_iff ..

/-- The target of two distinct labels is drawn at neither endpoint. -/
theorem endpoints (r : RepresentsAll p s) (o : Op) (a b : I) (ab : a ≠ b) :
    p a ≠ target o (p a) (p b) ∧ p b ≠ target o (p a) (p b) := by
  have h := r.1.ne ab
  cases o
  · simp [target,h]
  · unfold target
    change p a ≠ (2:ℝ) • p b - p a ∧ p b ≠ (2:ℝ) • p b - p a
    constructor <;> intro e <;> apply (extend_iff ..).mpr at e <;> simp [h,h.symm] at e

omit [Fintype I] in
/-- A scan returns a witness or rules out every listed label. The two tests
can encode different predicates for bisection, extension and thirds. -/
theorem scan_spec [DecidableEq I] (o : Op) {a b : I} (ab : a ≠ b) (xs : List I)
    (P : I → Prop) (left : ¬P a) (right : ¬P b)
    (accept : ∀ i ai bi, let q := test o a b i ab ai bi
      ((answers q).1 && (answers q).2) = true ↔ P i) :
    match (scan o a b ab xs).run answers with
    | some j => P j
    | none => ∀ j ∈ xs, ¬P j := by
  induction xs with
  | nil => simp [scan,Tree.run]
  | cons i xs ih =>
    have skip (miss : ¬P i) :
        match (scan o a b ab xs).run answers with
        | some j => P j
        | none => ∀ j ∈ i :: xs, ¬P j := by
      cases e : (scan o a b ab xs).run answers <;> rw [e] at ih
      · exact List.forall_mem_cons.mpr ⟨miss,ih⟩
      exact ih
    rw [scan]
    by_cases ai : a = i
    · rw [dite_eq_left ai]; exact skip (ai ▸ left)
    rw [dite_eq_right ai]
    by_cases bi : b = i
    · rw [dite_eq_left bi]; exact skip (bi ▸ right)
    rw [dite_eq_right bi,Tree.run]
    by_cases yes : P i
    · rw [ite_eq_left ((accept i ai bi).mpr yes)]; exact yes
    rw [ite_eq_right (mt (accept i ai bi).mp yes)]
    exact skip yes

/-- A scan returns a label drawn at the target or rules out every listed label. -/
theorem scan_correct [DecidableEq I] (r : RepresentsAll p s) (ok : Agrees s answers)
    (o : Op) (a b : I) (ab : a ≠ b) (xs : List I) :
    let t := target o (p a) (p b)
    match (scan o a b ab xs).run answers with
    | some j => p j = t
    | none => ∀ j ∈ xs, p j ≠ t := by
  exact scan_spec (answers := answers) o ab xs (fun i => p i = target o (p a) (p b))
    (endpoints r o a b ab).1 (endpoints r o a b ab).2 (fun i => hit r ok o a b i ab)

/-- The decisions requested for the fresh label `none`: the midpoint of `a` and `b` for
bisection, or `b` as the midpoint of `a` and the new label for extension. -/
def Request (o : Op) (a b : I) (next : Laws (Option I)) :=
  match o with
  | .bisect => next.M (atom (some a)) (atom none) (atom (some b))
  | .extend => next.M (atom (some a)) (atom (some b)) (atom none)

/-- Any extension drawn with the fresh label at the target has the requested decisions. -/
theorem request_of (o : Op) {a b : I} (ab : a ≠ b) {next : Laws (Option I)}
    (v : RepresentsAll (System.insert p (target o (p a) (p b))) next) : Request o a b next := by
  cases o
  · rw [Request,v.midpoint_test (by simp) (by simp [ab]) (by simp)]
    rfl
  · rw [Request,v.midpoint_test (by simp [ab]) (by simp) (by simp),extend_iff]
    rfl

/-- Create the missing target and request its two decisions on the enlarged labels. -/
theorem _root_.ReasonSpace.Paper.RepresentsAll.request (h : RepresentsAll p s) (o : Op)
    {a b : I} (ab : a ≠ b) (free : target o (p a) (p b) ∉ Set.range p) :
    ∃ next : Laws (Option I), Extends s next ∧
      RepresentsAll (System.insert p (target o (p a) (p b))) next ∧ Request o a b next :=
  let ⟨next,ext,v⟩ := h.create free
  ⟨next,ext,v,request_of o ab v⟩

/-- The search returns a label drawn at the target, or certifies that the target is unoccupied and
that a fresh label there extends the system with the requested decisions. -/
theorem choose_correct [DecidableEq I] (r : RepresentsAll p s) (ok : Agrees s answers)
    (o : Op) (a b : I) (xs : List I) (full : ∀ i, i ∈ xs) :
    let t := target o (p a) (p b)
    match (choose o a b xs).run answers with
    | some j => p j = t
    | none => t ∉ Set.range p ∧ ∃ next : Laws (Option I),
        Extends s next ∧ RepresentsAll (System.insert p t) next ∧ Request o a b next := by
  intro t
  unfold choose
  by_cases ab : a = b
  · rw [dite_eq_left ab,Tree.run]
    subst b
    cases o
    · exact (midpoint_self ..).symm
    · change p a = (2:ℝ) • p a - p a
      module
  rw [dite_eq_right ab]
  have h := scan_correct r ok o a b ab xs
  cases e : (scan o a b ab xs).run answers <;> rw [e] at h
  · have free : t ∉ Set.range p := by
      rintro ⟨i,eq⟩
      exact h i (full i) eq
    exact ⟨free,r.request o ab free⟩
  · exact h

/-- Programs have one branch per possible label reused, and a branch on
the enlarged type if creation is required. Every branch is a subprogram. -/
inductive Plan : Type u → Type (u+1) where
  /-- Finish with the label `a`. -/
  | done {I : Type u} (a : I) : Plan I
  /-- Search for the target of `o` from `a` and `b`, then continue with `reuse` at the label
  found or with `fresh` after creating one. -/
  | step {I : Type u} (o : Op) (a b : I) (reuse : I → Plan I)
      (fresh : Plan (Option I)) : Plan I

/-- A finite construction: existing labels at the leaves, combined by bisection or extension. -/
inductive Recipe (L : Type u) where
  /-- An existing label. -/
  | leaf (i : L)
  /-- Apply `o` to the points of the two subrecipes. -/
  | pair (o : Op) (left right : Recipe L)

variable {L : Type u}

/-- The plan for `r`, with leaves renamed by `f`. The continuation `k` receives the label type at
the end of the branch, the map from `J` into it, and the label that realizes `r`. -/
def compile (r : Recipe L) {J : Type u} (f : L → J)
    (k : ∀ K : Type u, (J → K) → K → Plan K) : Plan J :=
  match r with
  | .leaf i => k J id (f i)
  | .pair o l r =>
    compile l f fun _K g a =>
    compile r (g ∘ f) fun M h b =>
    .step o (h a) b (k M (h ∘ g)) (k (Option M) (some ∘ h ∘ g) none)

/-- The point a recipe reaches in the drawing `p`. -/
noncomputable def value (p : L → V) : Recipe L → V
  | .leaf i => p i
  | .pair o l r => target o (value p l) (value p r)

/-- Validate the branch taken for every consistent set of tie answers.
On creation the old labels are preserved via some and none is new. -/
def Good (goal : V) : {J : Type u} → Plan J → [Fintype J] → [DecidableEq J] →
    (J → V) → Prop
  | _,.done i,_,_,p => p i = goal
  | J,.step o a b reuse fresh,_,_,p =>
    ∀ (s : Laws J), RepresentsAll p s → ∀ bits, Agrees s bits →
    ∀ xs : List J, (∀ i, i ∈ xs) →
    match (choose o a b xs).run bits with
    | some j => Good goal (reuse j) p
    | none =>
      let t := target o (p a) (p b)
      (∃ next : Laws (Option J), Extends s next ∧
        RepresentsAll (System.insert p t) next ∧ Request o a b next) ∧
      Good goal fresh (System.insert p t)

/-- A compiled plan reaches `goal` on every consistent branch when its continuation does so from
the label realizing the recipe. -/
theorem compile_correct (r : Recipe L) (goal : V)
    {J : Type u} [Fintype J] [DecidableEq J] (p : J → V) (f : L → J)
    (k : ∀ K : Type u, (J → K) → K → Plan K)
    (post : ∀ {K : Type u} [Fintype K] [DecidableEq K] (q : K → V) (g : J → K) (a : K),
      (∀ i, q (g i) = p i) → q a = value (p ∘ f) r → Good goal (k K g a) q) :
    Good goal (compile r f k) p := by
  induction r generalizing J with
  | leaf i => exact post p id (f i) (fun _ => rfl) rfl
  | pair o l r left right =>
    rw [compile]
    apply left
    intro K _ _ q g a old eq
    apply right
    intro M _ _ v h b old' eq'
    have keep : ∀ i, v ((h ∘ g) i) = p i := fun i => (old' _).trans (old i)
    have e : target o (v (h a)) (v b) = value (p ∘ f) (.pair o l r) := by
      rw [old',eq,eq',value]
      have e : q ∘ (g ∘ f) = p ∘ f := funext fun i => old (f i)
      rw [e]
    rw [Good]
    intro s rep bits ok xs full
    have choice := choose_correct rep ok o (h a) b xs full
    cases c : (choose o (h a) b xs).run bits <;> rw [c] at choice
    · exact ⟨choice.2,post _ _ _ keep e⟩
    · exact post v _ _ keep (Eq.trans choice e)

/-- The plan for a recipe, ending with its final label. -/
def program (r : Recipe I) : Plan I := compile r id (fun _ _ i => .done i)

/-- The plan for a recipe reaches the recipe's value on every consistent branch. -/
theorem recipe_correct [DecidableEq I] (r : Recipe I) (p : I → V) :
    Good (value p r) (program r) p := by
  apply compile_correct
  intro K _ _ q g a _ eq
  exact eq

/-- The number of operations in a recipe. -/
def size : Recipe L → ℕ
  | .leaf _ => 0
  | .pair _ l r => size l + size r + 1

/-- The plan takes exactly `n` steps on every branch, however the answers are
chosen. Reusing a label and creating one each count as one step. -/
def Steps : {J : Type u} → Plan J → ℕ → Prop
  | _,.done _,n => n = 0
  | _,.step _ _ _ reuse fresh,n => ∃ m, n = m+1 ∧
      (∀ j, Steps (reuse j) m) ∧ Steps fresh m

/-- A compiled plan takes `size r` more steps than its continuation on every branch. -/
theorem compile_steps (r : Recipe L) {J : Type u} (f : L → J)
    (k : ∀ K : Type u, (J → K) → K → Plan K) {n : ℕ}
    (post : ∀ K g a, Steps (k K g a) n) : Steps (compile r f k) (size r + n) := by
  induction r generalizing J n with
  | leaf i => simpa [size,compile] using post J id (f i)
  | pair o l r left right =>
    rw [compile,size,show size l + size r + 1 + n = size l + (size r + (n+1)) by omega]
    apply left
    intro K g a
    apply right
    intro M h b
    rw [Steps]
    exact ⟨n,rfl,fun i => post _ _ i,post _ _ none⟩

omit [Fintype I] in
/-- The plan for a recipe takes exactly `size r` steps on every branch. -/
theorem recipe_steps (r : Recipe I) : Steps (program r) (size r) :=
  compile_steps r id (fun _ _ a => .done a) (n := 0) (fun _ _ _ => rfl)

end ReasonSpace.Paper.FiniteSearch
