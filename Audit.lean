module

-- The audit needs private declarations and theorem bodies from every proof module.
import all ReasonSpace
import all ReasonSpace.Consequences.Constructions.Adjoin
import all ReasonSpace.Consequences.Constructions.Candidates
import all ReasonSpace.Consequences.Constructions.Collections
import all ReasonSpace.Consequences.Constructions.Continuation
import all ReasonSpace.Consequences.Constructions.Creation
import all ReasonSpace.Consequences.Constructions.Dimensions
import all ReasonSpace.Consequences.Constructions.Dyadic
import all ReasonSpace.Consequences.Constructions.FiniteSearch
import all ReasonSpace.Consequences.Constructions.Fractions
import all ReasonSpace.Consequences.Constructions.Frames
import all ReasonSpace.Consequences.Constructions.Grid
import all ReasonSpace.Consequences.Constructions.Programs
import all ReasonSpace.Consequences.Constructions.Recipes
import all ReasonSpace.Consequences.Constructions.Steps
import all ReasonSpace.Consequences.Constructions.Thirds
import all ReasonSpace.Consequences.Decisions.Certificates
import all ReasonSpace.Consequences.Decisions.Comparisons
import all ReasonSpace.Consequences.Decisions.Distinguishability
import all ReasonSpace.Consequences.Decisions.Model
import all ReasonSpace.Consequences.Decisions.Orders
import all ReasonSpace.Consequences.Decisions.Ranks
import all ReasonSpace.Consequences.Decisions.RationalWitness
import all ReasonSpace.Consequences.Decisions.Ratios
import all ReasonSpace.Consequences.Decisions.Records
import all ReasonSpace.Consequences.Decisions.Rigidity
import all ReasonSpace.Consequences.Decisions.SimpleQuestions
import all ReasonSpace.Consequences.Geometry.Axes
import all ReasonSpace.Consequences.Geometry.Between
import all ReasonSpace.Consequences.Geometry.CommonNotions
import all ReasonSpace.Consequences.Geometry.Cross
import all ReasonSpace.Consequences.Geometry.Diamond
import all ReasonSpace.Consequences.Geometry.Identities
import all ReasonSpace.Consequences.Geometry.Illustrations
import all ReasonSpace.Consequences.Geometry.Lines
import all ReasonSpace.Consequences.Geometry.Magnitudes
import all ReasonSpace.Consequences.Geometry.Square
import all ReasonSpace.Consequences.Geometry.Straight
import all ReasonSpace.Consequences.Geometry.Triangle
import all ReasonSpace.Foundations.Core
import all ReasonSpace.Foundations.Encoding
import all ReasonSpace.Foundations.Entries
import all ReasonSpace.Foundations.Formation
import all ReasonSpace.Foundations.Grouping
import all ReasonSpace.Foundations.Questions
import all ReasonSpace.Foundations.Regrouping
import all ReasonSpace.Foundations.Shares
import all ReasonSpace.Independence.Boundary
import all ReasonSpace.Independence.Costs
import all ReasonSpace.Independence.Criteria
import all ReasonSpace.Independence.Orders
import all ReasonSpace.Independence.Skew
import all ReasonSpace.Independence.Theorem
import all ReasonSpace.Independence.Three
import all ReasonSpace.Language.Comparisons
import all ReasonSpace.Language.Descriptions
import all ReasonSpace.Representation.Boundary
import all ReasonSpace.Representation.ByShares
import all ReasonSpace.Representation.Comparison.Addition
import all ReasonSpace.Representation.Comparison.Direction
import all ReasonSpace.Representation.Comparison.LocalSign
import all ReasonSpace.Representation.Comparison.Move
import all ReasonSpace.Representation.Comparison.Ranking
import all ReasonSpace.Representation.Comparison.Ray
import all ReasonSpace.Representation.Comparison.Reduction
import all ReasonSpace.Representation.Comparison.Shifts
import all ReasonSpace.Representation.Comparison.Slots
import all ReasonSpace.Representation.Coordinates
import all ReasonSpace.Representation.Drawing
import all ReasonSpace.Representation.Euclidean
import all ReasonSpace.Representation.InnerProduct.Coefficients
import all ReasonSpace.Representation.InnerProduct.Extension
import all ReasonSpace.Representation.InnerProduct.Inner
import all ReasonSpace.Representation.InnerProduct.Plane
import all ReasonSpace.Representation.InnerProduct.Reflection
import all ReasonSpace.Representation.Measurement.CommonOrder
import all ReasonSpace.Representation.Measurement.LocalMeasure
import all ReasonSpace.Representation.Measurement.LocalOrder
import all ReasonSpace.Representation.Measurement.Measure
import all ReasonSpace.Representation.Measurement.OrderModel
import all ReasonSpace.Representation.Measurement.SignLaw
import all ReasonSpace.Representation.Measurement.Signs
import all ReasonSpace.Representation.Measurement.Stability
import all ReasonSpace.Representation.Recovery
import all ReasonSpace.Representation.Theorem
import Audit.Language
import Audit.Assumptions
import Audit.Conclusions
import Audit.Examples
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
import Lean.Util.Path
import Lean.Elab.Command

open Lean ReasonSpace
universe u

-- The public theorem speaks about descriptions over a finite type. Even the
-- enumeration used by the numerical proof is absent from the premises.
section
open Paper
variable {I : Type u} (r : Term I → Term I → Term I → Prop)

example [Finite I] : Rules r ↔
    ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V),
      FiniteDimensional ℝ V ∧ Module.finrank ℝ V ≤ Nat.card I - 1 ∧
      ∃ p : I → V, Function.Injective p ∧ r = drawingAnswers p :=
  euclideanRepresentation r

example [Finite I] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (p : I → V) (inj : Function.Injective p) : Rules (drawingAnswers p) :=
  rules_of_drawing p inj

example {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (p : I → V) (a x y : Term I) : drawingAnswers p a x y ↔
    Permitted a x y ∧ dist (a.eval (midpoint ℝ) p) (x.eval (midpoint ℝ) p) ≤
      dist (a.eval (midpoint ℝ) p) (y.eval (midpoint ℝ) p) := Iff.rfl

example [Fintype I] (h : Rules r) : h.toLaws.answers = r := h.answers_toLaws
example [Fintype I] (s : Laws I) : s.rules.toLaws.r = s.r := s.toLaws_rules
end

-- Check the intermediate theorem on lists of shares as well.
example {I : Type} [Fintype I] (s : Paper.Laws I) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V),
      FiniteDimensional ℝ V ∧ Module.finrank ℝ V ≤ Fintype.card I - 1 ∧
      ∃ p : I → V, Function.Injective p ∧ s.r = Paper.read p :=
  s.representation

example {I V : Type} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (p : I → V) (inj : Function.Injective p) :
    ∃ s : Paper.Laws I, s.r = Paper.read p := ⟨Paper.ofDrawing p inj,rfl⟩

-- The omitted clause is arbitrary, and the other seven must hold together.
open Paper.Independence in
example (j : Rule) :
    ∃ r : Paper.Weak (Fin 3), (∀ k, Holds r k ↔ k ≠ j) ∧
      ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (p : Fin 3 → V),
        Function.Injective p → r ≠ Paper.read p :=
  independent j

-- Only the domain omission can keep every permissible answer of a drawing (T9).
open Paper.Independence in
example {r : Paper.Weak (Fin 3)} {j : Rule} (h : ∀ k, Holds r k ↔ k ≠ j) (keep : j ≠ .domain)
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (p : Fin 3 → V)
    (inj : Function.Injective p) :
    ¬ ∀ t x y, Paper.Ask t x y → (r t x y ↔ Paper.read p t x y) :=
  OmitsOnly.no_permitted_drawing h keep p inj

open Paper.Independence in
example {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (p : Fin 3 → V)
    (inj : Function.Injective p) :
    ∃ r : Paper.Weak (Fin 3), (∀ k, Holds r k ↔ k ≠ .domain) ∧
      ∀ t x y, Paper.Ask t x y → (r t x y ↔ Paper.read p t x y) :=
  domain_agrees_on_questions p inj

-- The finite test and continuation also start in the paper's language.
example {I : Type} [Fintype I] (l : List (Paper.Entry I)) :
    (∃ s : Paper.Laws I, Paper.Fits s.r l) ↔
    ∃ G : Matrix I I ℝ, Paper.Certifies G l := Paper.certificate l

example {I : Type} [Fintype I] (s : Paper.Laws I) (n : ℕ) :
    Paper.Continues n s := s.continues n

-- The Observer supplies only midpoint and tie decisions for the cross.
-- In particular the statement below cannot take a drawing or an angle.
section
open Paper
variable {I : Type} [Fintype I] (s : Laws I) {a b c d r : I}

example (line : s.M (atom a) (atom b) (atom c))
    (radius : s.tie (atom b) (atom d) (atom a))
    (bisector : s.tie (atom d) (atom a) (atom c))
    (br : b ≠ r) (cr : c ≠ r) (dr : d ≠ r) :
    s.M (atom c) (two b r) (atom d) ↔
      s.tie (atom c) (atom r) (atom b) ∧ s.tie (atom d) (atom r) (atom b) ∧
      s.tie (two b c) (two r c) (two b d) :=
  Cross.square ⟨line,radius,bisector⟩ br cr dr

example (ab : a ≠ b) :
    (∃! t, s.M (atom a) (atom t) (two t b)) ∨
    ∃ next : Laws (Option I), Extends s next ∧
      next.M (atom (some a)) (atom none) (two none (some b)) :=
  s.third_possible ab

-- T6a uses only the midpoint decisions and one tie, with no decision about BD.
example {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p : I → V}
    (h : RepresentsAll p s) (line : s.M (atom a) (atom b) (atom c))
    (tie : s.tie (atom d) (atom a) (atom c)) :
    inner ℝ (p c - p b) (p d - p b) = 0 :=
  h.perpendicular line tie

example {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p : I → V}
    (h : RepresentsAll p s) (line : s.M (atom a) (atom b) (atom c))
    (tie : s.tie (atom d) (atom a) (atom c)) (bd : b ≠ d) :
    Module.finrank ℝ (vectorSpan ℝ ({p b,p a,p c,p d} : Set V)) = 2 :=
  h.plane_of_tie line tie bd

-- Equidistance fixes the dimension of every drawing (T4).
example {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p : I → V}
    (h : RepresentsAll p s)
    (ties : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k → s.tie (atom i) (atom j) (atom k)) :
    Module.finrank ℝ (vectorSpan ℝ (Set.range p)) = Fintype.card I - 1 :=
  h.equidistant ties

-- A forced answer of a consistent record (T3d).
example (l : List (Entry I)) (e : Entry I) :
    ((∃ s : Laws I, Fits s.r l) ∧ (∀ s : Laws I, Fits s.r l → e.holds s.r)) ↔
    (∃ G, Certifies G (e :: l)) ∧
    ∀ f : Entry I, f.subject = e.subject → f.first = e.first → f.second = e.second →
      (f.forward ≠ e.forward ∨ f.backward ≠ e.backward) → ¬ ∃ G, Certifies G (f :: l) :=
  forced_iff l e

-- Unpack the frame as well, so that an extra geometric assumption in
-- the structure would fail the audit even if the theorem type stayed fixed.
example {D : Type} [Fintype D] (lo hi : D → I) (ab : a ≠ b)
    (ends : ∀ i, s.M (atom (lo i)) (atom a) (atom (hi i)))
    (radius : ∀ i, hi i = b ∨ s.tie (atom a) (atom (hi i)) (atom b))
    (cross : ∀ i j, i ≠ j →
      s.tie (atom (hi i)) (atom (lo j)) (atom (hi j)) ∨
      s.tie (atom (hi j)) (atom (lo i)) (atom (hi i))) (n : ℕ) :
    Frame.Ladder n (Fintype.card D + n) s a b lo hi :=
  Frame.ladder ⟨ab,ends,radius,cross⟩ n

end

-- Check transitive dependencies of every declaration defined in a proof
-- module, including private helpers and auxiliary declarations.
run_cmd do
  let env ← getEnv
  let mut checked : NameSet := {}
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    unless (`ReasonSpace).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    -- Execution overrides would let `#eval` and `#guard` run code other than the logic.
    -- The compiler implements each generated `ctorIdx` by its own `ctorIdx._impl`.
    if let some impl := Lean.Compiler.implementedByAttr.getParam? env name then
      unless name matches .str _ "ctorIdx" do throwError "Unexpected implemented_by on {name}"
      unless impl == name.str "_impl" do throwError "Unexpected implementation of {name}"
    if Lean.isExtern env name then throwError "Unexpected extern on {name}"
    -- Only compiler-generated unsafe implementations, with no logical content, are skipped.
    if info.isUnsafe then
      unless name matches .str (.str _ "ctorIdx") "_impl" do
        throwError "Unexpected unsafe declaration {name}"
      continue
    match info with
    | .axiomInfo _ => throwError "Unexpected axiom {name}"
    | .thmInfo _ | .defnInfo _ | .opaqueInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ =>
      for dep in ← Lean.collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains dep do
          throwError "{name} depends on unexpected axiom {dep}"
      checked := checked.insert name
    | _ => pure ()
  -- A broken filter would make the scan vacuous, so require the headline results.
  for name in [``Paper.euclideanRepresentation, ``Paper.Rules.representation,
      ``Paper.rules_of_drawing, ``Paper.Rules.answers_toLaws, ``Paper.Laws.toLaws_rules,
      ``Paper.Laws.representation, ``Paper.ofDrawing, ``Paper.converse,
      ``Paper.certificate, ``Paper.Laws.continues, ``Paper.Cross.square,
      ``Paper.Display.recover_question, ``Paper.Laws.recover, ``Paper.FiniteSearch.mark_plan,
      ``Paper.SimpleQuestions.three_answers, ``Paper.Laws.third_possible,
      ``Paper.Frame.ladder, ``Paper.Independence.independent] do
    unless checked.contains name do throwError "Axiom scan missed {name}"
  logInfo m!"Checked {checked.size} declarations in ReasonSpace modules against the standard Lean foundations."

-- Check imports even when no declaration from the imported file is used.
private meta def proofLayer (m : Name) : Lean.Elab.Command.CommandElabM Nat := do
  if (`ReasonSpace.Language).isPrefixOf m then return 0
  if (`ReasonSpace.Foundations).isPrefixOf m then return 1
  if (`ReasonSpace.Representation).isPrefixOf m then return 2
  if (`ReasonSpace.Consequences).isPrefixOf m then return 3
  if (`ReasonSpace.Independence).isPrefixOf m then return 4
  throwError "Unknown ReasonSpace directory for {m}"

run_cmd do
  let env ← getEnv
  for mod in env.header.moduleNames do
    unless (`ReasonSpace).isPrefixOf mod && mod != `ReasonSpace do continue
    let layer ← proofLayer mod
    let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
    for dep in env.header.moduleData[idx.toNat]!.imports do
      if dep.module.getRoot == `Init then continue
      -- Keep the statements of the rules independent of mathlib.
      if layer > 0 && dep.module.getRoot == `Mathlib then continue
      unless dep.module.getRoot == `ReasonSpace do
        throwError "Unexpected external import {dep.module} in {mod}"
      if (← proofLayer dep.module) > layer then
        throwError "{mod} cannot import {dep.module}"

-- Resolve indexed declarations in the elaborated environment. Follow constants
-- in both statements and proof terms, including private helper declarations.
run_cmd do
  let env ← getEnv
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let mut todo := #[]
  let index ← IO.FS.readFile (dir / "proof-index.tsv")
  let mut labels : Std.HashSet String := {}
  let rows := (index.replace "\r\n" "\n").trimAscii.toString.splitOn "\n"
  for (row, line) in rows.zip (List.range' 1 rows.length) do
    let [label, decl] := row.splitOn "\t" |
      throwError "Invalid proof index row {line}: {row}"
    if labels.contains label then throwError "Duplicate proof label {label}"
    labels := labels.insert label
    let name := decl.toName
    let some idx := env.getModuleIdxFor? name | throwError "Unknown declaration {name}"
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`ReasonSpace).isPrefixOf mod do throwError "Unexpected proof module {mod}"
    todo := todo.push name
  logInfo m!"Verified {labels.size} proof index entries against Lean declarations."

  let mut seen : NameSet := {}
  let mut used : NameSet := {}
  while let some name := todo.back? do
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`ReasonSpace).isPrefixOf mod do continue
    used := used.insert mod
    let some info := env.find? name | throwError "Missing declaration {name}"
    for dep in info.getUsedConstantsAsSet do
      todo := todo.push dep

  for file in ← (dir / "ReasonSpace").walkDir do
    unless file.extension == some "lean" do continue
    let mod ← moduleNameOfFileName file (some dir)
    unless used.contains mod do throwError "No indexed declaration uses {mod}"
  logInfo m!"Verified use of {used.size} proof modules by indexed declarations."
