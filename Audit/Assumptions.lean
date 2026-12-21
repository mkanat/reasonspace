module

import ReasonSpace.Language.Comparisons
import ReasonSpace.Foundations.Formation
import ReasonSpace.Foundations.Regrouping
import ReasonSpace.Foundations.Questions
import Lean.Elab.Command
import Lean.Util.FoldConsts

/-! Independent statement checks for §§3, 8 and 9. Check constructor types
directly so that adding, removing or changing a premise breaks the audit. -/
open ReasonSpace ReasonSpace.Paper
open Term
universe u

-- Pin the constructors as well as their signatures. A new formation rule
-- would otherwise leave the types of all the old constructors unchanged.
run_cmd do
  let env ← Lean.getEnv
  for (name, expected) in [
    (``RepeatedPair, [``RepeatedPair.first, ``RepeatedPair.next]),
    (``Term, [``Term.point, ``Term.joint]),
    (``Formed, [``Formed.single, ``Formed.group]),
    (``Legal, [``Legal.single, ``Legal.group]),
    (``Regroup, [``Regroup.refl, ``Regroup.symm, ``Regroup.trans, ``Regroup.inside,
      ``Regroup.keep, ``Regroup.swap, ``Regroup.exchange])] do
    let some (.inductInfo info) := env.find? name | throwError "Missing inductive {name}"
    unless info.ctors == expected do throwError "Unexpected constructors for {name}"

-- Inspect the rules themselves, including every inductive constructor.
-- Only the language, elementary logic and the unit and product types used
-- by structural recursion on descriptions may occur. Finiteness of the
-- label type is a separate premise of T1, checked in Audit.lean.
run_cmd do
  let env ← Lean.getEnv
  let mut todo := #[``Rules]
  let mut seen : Lean.NameSet := {}
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.find? n | throwError "Missing declaration {n}"
    let some idx := env.getModuleIdxFor? n | throwError "Missing module for {n}"
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`ReasonSpace.Language).isPrefixOf mod ||
        [``Not, ``False, ``Or, ``Or.inr, ``Or.inl, ``Iff, ``Iff.intro, ``And, ``And.intro,
         ``Ne, ``Eq, ``Eq.refl, ``Exists, ``Exists.intro, ``PUnit, ``PUnit.unit, ``PProd, ``PProd.mk].contains n do
      throwError "Unexpected dependency of the comparison rules: {n} from {mod}"
    if let .inductInfo ind := info then todo := todo ++ ind.ctors.toArray
    for dep in info.getUsedConstantsAsSet do todo := todo.push dep
  Lean.logInfo m!"Checked {seen.size} dependencies of Rules, including its constructors."

section
variable {I : Type u}

example : I → Term I := point
example : Term I → Term I → Term I := joint
example (a i : I) [DecidableEq I] : atom a i = if a = i then 1 else 0 := atom_apply a i
example (x y : W I) : pair x y = (2:ℝ)⁻¹ • (x+y) := rfl
example (i j : I) : two i j = pair (atom i) (atom j) := rfl
example (i : I) : weights (point i) = atom i := rfl
example (x y : Term I) : weights (joint x y) = pair (weights x) (weights y) := rfl
-- The formation and regrouping rules matter through these equivalences with valid lists.
example {x y : Term I} : Regroup x y ↔ weights x = weights y := Regroup.iff_weights
example (p y : W I) (k : ℕ) : mix p y k = y + ((2:ℝ)⁻¹)^k • (p-y) := rfl

example : ∀ i : I, Formed (atom i) := Formed.single
example : ∀ {x y : W I}, Formed x → Formed y → x ≠ y → Formed (pair x y) := @Formed.group I
example : ∀ i : I, Legal (point i) := Legal.single
example : ∀ {x y : Term I}, Legal x → Legal y → ¬Regroup x y → Legal (joint x y) :=
  @Legal.group I
example : ∀ x : Term I, Regroup x x := Regroup.refl
example : ∀ {x y : Term I}, Regroup x y → Regroup y x := @Regroup.symm I
example : ∀ {x y z : Term I}, Regroup x y → Regroup y z → Regroup x z := @Regroup.trans I
example : ∀ {x y a b : Term I}, Regroup x a → Regroup y b →
    Regroup (joint x y) (joint a b) := @Regroup.inside I
example : ∀ x : Term I, Regroup (joint x x) x := Regroup.keep
example : ∀ x y : Term I, Regroup (joint x y) (joint y x) := Regroup.swap
example : ∀ x y a b : Term I,
    Regroup (joint (joint x y) (joint a b)) (joint (joint x a) (joint y b)) := Regroup.exchange

variable [Fintype I]

open Filter in
example : ∀ {p : W I}, (∀ᶠ n : ℕ in atTop, ∀ i, ∃ m : ℤ, (m:ℝ) = 2^n * p i) →
    (∑ i, p i) = 1 → (∀ i, 0 ≤ p i) → Valid p := @Valid.mk I _

example : ∀ {p x y : W I}, Valid p → Valid x → Valid y → p ≠ x → p ≠ y → x ≠ y →
    (∃ i j k, 0 < p i ∧ 0 < x j ∧ 0 < y k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k) → Ask p x y :=
  @Ask.mk I _

example : ∀ {p : W I}, Valid p → (∀ i, 0 < p i) → Full p := @Full.mk I _

-- Formation, legal descriptions and valid lists describe the same participants (§§3, 8, 13).
example {x : W I} : Formed x ↔ Valid x := formed_iff
example (w : W I) : Valid w ↔ ∃ t : Term I, Legal t ∧ weights t = w := valid_iff_legal w
example {p : W I} : Valid p → ∃ t : Term I, weights t = p := Valid.finite
example (t : Term I) : Valid (weights t) := valid_weights t

-- Lemma 13 and T9.
example {p x y : W I} (N : 3 ≤ Fintype.card I) (hp : Valid p) (hx : Valid x) (hy : Valid y)
    (px : p ≠ x) (py : p ≠ y) (xy : x ≠ y) (f : Full p ∨ Full x ∨ Full y) : Ask p x y :=
  ask_of_full N hp hx hy px py xy f
example (n : Fintype.card I < 3) (r : Weak I) :
    (∃ s : Laws I, s.r = r) ↔ ∀ {p x y}, r p x y → Ask p x y := fewer_than_three n r

example (r : Weak I) (p q : W I) : SameAnswers r p q ↔
    (∀ x y, Ask p x y → Ask q x y → (r p x y ↔ r q x y)) := Iff.rfl

example : (r : W I → W I → W I → Prop) →
    (∀ {p x y}, r p x y → Ask p x y) →
    (∀ {p x y}, Ask p x y → r p x y ∨ r p y x) →
    (∀ {p x y z}, r p x y → r p y z → Ask p x z → r p x z) →
    (∀ {p q x y}, p ≠ q → r p x y → r q x y → Ask (pair p q) x y →
      r (pair p q) x y ∧ (¬ r p y x → ¬ r (pair p q) y x)) →
    (3 ≤ Fintype.card I → ∀ {i j : I}, i ≠ j → ¬ SameAnswers r (atom i) (atom j)) →
    (∀ {x y}, Ask (pair x y) x y → r (pair x y) x y) →
    (∀ {x y}, Ask x (pair x y) y → ¬ SameAnswers r x y → ¬ r x y (pair x y)) →
    (∀ {p x y}, Ask p x y → ¬ r p y x →
      ∃ k, 0 < k ∧ Ask p x (mix p y k) ∧ ¬ r p (mix p y k) x) →
    Laws I := @Laws.mk I _

end
