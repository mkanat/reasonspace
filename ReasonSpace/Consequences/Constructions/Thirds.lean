module

public import ReasonSpace.Consequences.Constructions.Steps

@[expose] public section

/-! §36. Use the same candidate enumeration as bisection, with a different
pair of tie tests. The Observer only needs identities and the two answers. -/
namespace ReasonSpace.Paper.FiniteSearch
variable {I : Type*} [Fintype I] {s : Laws I} {a b : I}

/-- Both decisions placing `q.t` one third of the way from `q.a` to `q.b` are permissible. -/
theorem third_legal (q : Test I) :
    Ask (atom q.t) (atom q.a) (two q.t q.b) ∧
    Ask (atom q.a) (atom q.t) (pair (atom q.a) (two q.t q.b)) :=
  third_questions q.at' q.ab q.tb

/-- The answer bits agree with `s` on the two ties placing `q.t` one third of the way from `q.a`
to `q.b`. -/
def ThirdAnswers (s : Laws I) (bits : Test I → Bool × Bool) :=
  ∀ q, ((bits q).1 = true ↔ s.tie (atom q.t) (atom q.a) (two q.t q.b)) ∧
       ((bits q).2 = true ↔ s.tie (atom q.a) (atom q.t) (pair (atom q.a) (two q.t q.b)))

variable [DecidableEq I] {bits : Test I → Bool × Bool}

private theorem scan_thirds (ok : ThirdAnswers s bits) (ab : a ≠ b) (xs : List I) :
    match (scan .bisect a b ab xs).run bits with
    | some t => s.M (atom a) (atom t) (two t b)
    | none => ∀ i ∈ xs, ¬ s.M (atom a) (atom i) (two i b) := by
  refine scan_spec (answers := bits) .bisect ab xs
    (fun t => s.M (atom a) (atom t) (two t b))
    (fun m => (Laws.halfTie_ne m.1).1 rfl) (fun m => (Laws.halfTie_ne m.1).2 rfl) ?_
  intro i ai bi q
  rw [Bool.and_eq_true,(ok q).1,(ok q).2]
  rfl

/-- Every consistent branch either identifies a third or certifies that
no existing label qualifies and the two ties can be requested on creation.
The scan skips both endpoints. Creation costs two further decisions. -/
theorem third_search (ok : ThirdAnswers s bits) (ab : a ≠ b) (xs : List I)
    (nodup : xs.Nodup) (full : ∀ i, i ∈ xs) :
    let tree := scan .bisect a b ab xs
    tree.bound = 2 * (Fintype.card I - 2) ∧
    match tree.run bits with
    | some t => s.M (atom a) (atom t) (two t b)
    | none => (∀ i, ¬ s.M (atom a) (atom i) (two i b)) ∧
      ∃ next : Laws (Option I), Extends s next ∧
        next.M (atom (some a)) (atom none) (two none (some b)) := by
  dsimp only
  constructor
  · exact scan_bound .bisect ab xs nodup full
  have g := scan_thirds ok ab xs
  cases e : (scan .bisect a b ab xs).run bits <;> rw [e] at g
  · have miss := fun i => g i (full i)
    exact ⟨miss,(s.third_possible ab).resolve_left (fun ⟨i,m,_⟩ => miss i m)⟩
  exact g

end ReasonSpace.Paper.FiniteSearch
