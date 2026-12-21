# ReasonSpace

Lean 4.36 and mathlib proofs for
[Space From Reason Alone](https://github.com/mkanat/axioms/blob/3403c487575b4b7f32f680ae05c3d38b8cada3ae/space/space_from_reason_alone.md). The
[mathematical formalization](https://github.com/mkanat/axioms/blob/3403c487575b4b7f32f680ae05c3d38b8cada3ae/space/formalized.md) contains the definitions,
axioms, proofs and an index of the Lean results.

The Lean code and tools are available under the [Apache License 2.0](LICENSE).
The linked papers are published separately under CC BY 4.0.

## Where to start

Start with the
[Euclidean Representation Theorem][ReasonSpace.Paper.euclideanRepresentation]
and its [premises][ReasonSpace.Paper.Rules]. Import
`ReasonSpace.Representation.Theorem` for the theorem or `ReasonSpace` for the
whole paper.

The folders follow the dependencies of the proof. The audit checks that imports
within ReasonSpace stay in the same folder or go to an earlier one.

1. **Language** defines finite descriptions, regrouping, permissible questions
   and the rules for answering them. These files use only Lean's prelude.
2. **Foundations** proves that lists of shares encode the same participants and
   answers. It also defines entries in a finite record.
3. **Representation** proves the theorem. `Comparison` derives the local
   ranking, `Measurement` gives it numerical values and `InnerProduct`
   constructs the space. `ByShares` proves representation for the encoding.
   `Theorem` gives both directions on the original descriptions.
4. **Consequences** contains `Decisions` for comparisons, uniqueness and finite
   records, `Geometry` for lines, axes and figures, and `Constructions` for
   creation, grids and finite searches.
5. **Independence** gives a three-label counterexample for each field of `Laws`.
   The [independence theorem][ReasonSpace.Paper.Independence.independent] keeps
   formation, identity and permissible questions fixed. Only the counterexample
   to the domain convention
   [still agrees][ReasonSpace.Paper.Independence.domain_agrees_on_questions]
   with a drawing on all permissible questions.

The paper's declarations are in `ReasonSpace.Paper`, with supporting results in
`ReasonSpace`. To inspect the theorem and its axioms, run

```sh
lake env lean --stdin <<'LEAN'
import ReasonSpace.Representation.Theorem
open ReasonSpace.Paper
#print Rules
#check @euclideanRepresentation
#print axioms euclideanRepresentation
LEAN
```

## Check the proofs

Run from this directory. On a new checkout, `lake exe cache get` fetches the
precompiled mathlib dependencies.

```sh
lake build
lake test
```

[Language.lean](Audit/Language.lean) checks the rules on finite descriptions
without importing mathlib. [Audit.lean](Audit.lean) checks the exact statement
of the public theorem, the reading of a drawing and both round trips between
descriptions and lists of shares.

[Assumptions.lean](Audit/Assumptions.lean) checks the constructors and types for
finite descriptions, formation, regrouping, valid lists, Participation and the
comparison laws against §§3, 8 and 9. It checks every dependency of `Rules`
against the language, elementary logic and the unit and product types used for
recursion. It also checks the equivalences between descriptions and lists, the
definitions of equal contribution and distinguishability, the finite mixtures in
Stability, Lemma 13 and T9.

[Conclusions.lean](Audit/Conclusions.lean) checks how a drawing represents
answers, how a record is satisfied, what a matrix certifies, and how creation
preserves previous answers. It checks each of the eight independence clauses
separately, so moving a premise from one clause to another fails the audit.

[Audit.lean](Audit.lean) checks the statements of representation, the converse,
the finite record criterion, continuation, thirds, the square and the
dimensional ladder, as well as independence. It inspects the transitive axiom
dependencies of every declaration defined in the proof modules, including
private helpers. Only `propext`, `Classical.choice` and `Quot.sound` are
allowed. Compiler-generated `ctorIdx._impl` implementations are `unsafe`, have
no logical content and are skipped. Any other `unsafe` declaration, and any
`implemented_by` or `extern` override, fails the audit.

The audit resolves each declaration in [proof-index.tsv](proof-index.tsv) in
Lean's elaborated environment and follows dependencies in statements and proofs.
Every Lean file in `ReasonSpace/` must contribute to at least one indexed
declaration. The audit runs without the paper. Lake reruns it when the index
changes. Run `lake env lean Audit.lean` after adding a file outside the import
graph, since Lake can reuse a cached test.

To replay the proof and all its imports in a fresh Lean kernel, run

```sh
lake env leanchecker --fresh -v ReasonSpace
```

To replay just the project modules, check them sequentially. The aggregate
parallel invocation has crashed on this machine.

```sh
find ReasonSpace -name '*.lean' | sort | while read -r file; do
  lake env leanchecker -v "$(printf '%s' "${file%.lean}" | tr / .)" || exit 1
done
```

## Updating the proof index

Run `python3 tools/proof_index.py` to refresh declaration links in this README.
Use `--check` for a read-only check, or `--json` to print a mapping from
paper captions to relative source paths and lines. Install the optional
hooks with `prek install` to check the index on commit.

For a new paper entry, add a unique caption and fully qualified declaration
name separated by a tab to `proof-index.tsv`. Add `[caption](lean)` in the
formalization when updating the submodule in the axioms repository.
In this README, use a reference link such as `[Laws][ReasonSpace.Paper.Laws]`
with a definition at the end of the file.

## What the theorem assumes

The [forward theorem][ReasonSpace.Paper.Rules.representation] starts with
finitely many labels and an answer relation on finite descriptions. A leaf names
an individual Entity. A branch groups its two children.
[Regrouping][ReasonSpace.Paper.Regroup] identifies descriptions by swaps,
exchanges and elimination of repeated references.

[Participation][ReasonSpace.Paper.Permitted] requires three different
participants and three different labels, one from each description. `r t x y`
means that `t` is at least as similar to `x` as to `y`. Reversing the
alternatives gives the other half of the answer. Both are false for a forbidden
question. [The rules][ReasonSpace.Paper.Rules] require the same answers under
regrouping. Stability uses
[a first pairing and a rule for pairing again][ReasonSpace.Paper.RepeatedPair].
Only the proof counts the steps.

For `n` labels the theorem gives a single injective drawing in at most
`max(0, n - 1)` dimensions.
[Reading the drawing][ReasonSpace.Paper.drawingAnswers] uses the midpoint at
each branch. [The converse][ReasonSpace.Paper.rules_of_drawing] shows that every
injective drawing gives answers satisfying the rules.

## How the proof uses shares

[Encoding][ReasonSpace.Paper.Rules.toLaws] assigns a list of shares to each
description. Two descriptions
[have the same list][ReasonSpace.Paper.Regroup.iff_weights] exactly when they
regroup into each other. A [valid list][ReasonSpace.Paper.Valid] has nonnegative
entries with a common power-of-two denominator and total mass one. Every valid
list [comes from a legal description][ReasonSpace.Paper.valid_iff_legal] with
distinct children at each branch.

On lists, [Ask][ReasonSpace.Paper.Ask] checks Participation and
[SameAnswers][ReasonSpace.Paper.SameAnswers] compares two subjects on questions
they can both answer. [Laws][ReasonSpace.Paper.Laws] packages the resulting
rules. Translating to lists and back
[preserves every answer][ReasonSpace.Paper.Rules.answers_toLaws].
[The reverse round trip][ReasonSpace.Paper.Laws.toLaws_rules] also recovers the
entire relation. The
[representation proof on lists][ReasonSpace.Paper.Laws.representation] and
[construction from a drawing][ReasonSpace.Paper.ofDrawing] therefore establish
the result on descriptions.

## How the forward proof works

1. [Small changes][ReasonSpace.Paper.Full.shift] in full lists remain available.
   The [ray argument][ReasonSpace.Paper.Laws.ray] handles missing questions.
   [Separate scaling][ReasonSpace.Paper.Laws.sign_iff_slot],
   [changes of subject][ReasonSpace.Paper.Laws.move] and
   [addition of signs][ReasonSpace.Paper.Laws.sign_add] give a local comparison
   of changes.
2. [Null changes][ReasonSpace.Paper.Base.null] are removed in the
   [derived order][ReasonSpace.Paper.Base.model].
   [Stability][ReasonSpace.Paper.Base.stable] yields the bounds for
   [numerical measurement][ReasonSpace.OrderModel.compares].
   [CommonOrder][ReasonSpace.Paper.Base.common] proves that the choice of full
   list does not affect the result. Lean takes cuts at ratios of natural
   numbers. The dyadic cuts in the text give the same supremum by density.
3. [Extension][ReasonSpace.OrderModel.extension] and
   [reflection][ReasonSpace.OrderModel.Ext.reflects] imply the
   [parallelogram identity][ReasonSpace.OrderModel.Ext.parallelogram].
   [The quotient][ReasonSpace.inner_quotient] uses mathlib's
   `InnerProductSpace.ofNorm` after proving its hypothesis.
4. [Coordinates][ReasonSpace.Paper.Base.coordinates] realize the derived order.
   [Boundary][ReasonSpace.Paper.Base.Encodes.right] and
   [Recovery][ReasonSpace.Paper.Base.Encodes.recover] show that this recovers
   the original answer even when some lists omit labels. The text proves this
   step with the measure before passing to the quotient. Lean uses its value on
   the quotient.

## From answers to geometry

The [proof index](https://github.com/mkanat/axioms/blob/3403c487575b4b7f32f680ae05c3d38b8cada3ae/space/formalized.md#lean-proof-index) covers T1–T9 in this library. Start
with the entries there for the statements of the results. A lemma named
`RepresentsAll.*` works inside a particular drawing. When a result needs lengths
or dimensions, [`Laws.model`][ReasonSpace.Paper.Laws.model] chooses a drawing
supplied by T1. The [shape theorem][ReasonSpace.Paper.Laws.shape] compares it
with every other drawing of the same answers.

For example, [`Cross`][ReasonSpace.Paper.Cross] records the midpoint decisions
for B and two ties for D.
[`Cross.coordinates`][ReasonSpace.Paper.Cross.coordinates] derives perpendicular
unit arms after choosing BC as the unit.
[`Cross.square`][ReasonSpace.Paper.Cross.square] compares the two prescriptions
for R entirely in the language of decisions. The
[frame][ReasonSpace.Paper.Frame] generalizes these decisions to an arbitrary
finite family of rulers.

## Checking a rational drawing

[Certificate][ReasonSpace.Paper.certificate] reduces the existence of a
completion to feasibility of one positive semidefinite matrix indexed by the
given labels. Both weak bits of every entry must match. This is a mathematical
equivalence.

[RationalWitness.check](ReasonSpace/Consequences/Decisions/RationalWitness.lean)
checks a supplied rational drawing with exact arithmetic. Give it a coordinate
table and a list of decisions on finite descriptions. Use `.lt` when the first
alternative is closer, `.gt` when the second is closer and `.eq` for a tie.
Acceptance proves consistency. Rejection applies only to the supplied drawing.

Run this example in the project to check a two-fifths construction. The first
drawing passes and the second fails.

```sh
lake env lean --stdin <<'LEAN'
import ReasonSpace
open ReasonSpace.Paper ReasonSpace.Paper.RationalWitness

def twoFifths : Fraction := ⟨2, 5, by decide, by decide, by decide⟩
def line (t : ℚ) : Fin 3 → Fin 1 → ℚ := ![![0], ![t], ![1]]
def request : Decision (Fin 3) :=
  let q := twoFifths.question 0 1 2
  ⟨q.1, q.2, .joint q.1 q.2, .eq⟩

#eval check (line (2/5)) [request]
#eval check (line (1/3)) [request]
LEAN
```

[Audit examples](Audit/Examples.lean) also exercise signed fractions, a square,
strict preferences, coincident labels, forbidden questions and both outcomes of
the fraction search.

## Constructions

[Creation][ReasonSpace.Paper.RepresentsAll.create] extends the entire old
language. [History][ReasonSpace.Paper.Display.History] checks each use of a
midpoint or an extension on the labels available at that step.
[Grid history][ReasonSpace.Paper.Frame.approximate] realizes any requested
positive tolerance by finitely many such steps.
[Thirds][ReasonSpace.Paper.Laws.third_possible] use the new label inside a
Collection. The
[search for a third](ReasonSpace/Consequences/Constructions/Thirds.lean) reuses
the unique matching label or proves that a fresh one can be added. With `k`
labels the scan skips both endpoints, leaving `k - 2` candidates. Each needs at
most two questions. Creation takes two further decisions.

[Ordinary ruler operations](ReasonSpace/Consequences/Constructions/Dyadic.lean)
reach exactly the signed dyadic positions starting from zero and one.
[Fraction.search](ReasonSpace/Consequences/Constructions/Fractions.lean) uses
nested Collections to test any other rational position, including positions
outside the unit interval. It asks one question per candidate and skips both
endpoints. If the search fails on a full list, one fresh label with the tie
suffices.

[Programs](ReasonSpace/Consequences/Constructions/Programs.lean) compiles finite
descriptions, signed dyadic ruler positions, the square corner and grids into
bisection and extension steps. The square takes two steps. The binary ruler
recipe for `m / 2^n` takes at most `2 * Nat.log 2 m.natAbs + 1 + n` steps. Each
step scans a duplicate-free enumeration of the current labels, reusing a label
or requesting the two decisions for a fresh one. For a recipe of `n` operations
starting with `k` labels, `Certified` gives the result on every consistent
branch and exactly `n` steps on every branch. From these, `Certified.within`
bounds the number of questions by `2 * n * (k - 2) + n * (n + 1)`, with natural
number subtraction, and `Certified.history` gives a history preserving the old
answers. The choice of a finite approximation to arbitrary real input is an
existence proof. The recipe builder takes integer instructions and a list of
axes.

The theorem about a complete system quantifies over arbitrary finite
expressions. The proofs use classical mathematics, including limits. The
Observer has no operation for taking a limit or listing all possible questions.
The historical survey, interpretations and individual figure captions are
outside the Lean theorem statements.

[ReasonSpace.OrderModel.Ext.parallelogram]: ReasonSpace/Representation/InnerProduct/Plane.lean#L95
[ReasonSpace.OrderModel.Ext.reflects]: ReasonSpace/Representation/InnerProduct/Reflection.lean#L78
[ReasonSpace.OrderModel.compares]: ReasonSpace/Representation/Measurement/Measure.lean#L111
[ReasonSpace.OrderModel.extension]: ReasonSpace/Representation/InnerProduct/Extension.lean#L37
[ReasonSpace.Paper.Ask]: ReasonSpace/Foundations/Questions.lean#L11
[ReasonSpace.Paper.Base.Encodes.recover]: ReasonSpace/Representation/Recovery.lean#L63
[ReasonSpace.Paper.Base.Encodes.right]: ReasonSpace/Representation/Boundary.lean#L140
[ReasonSpace.Paper.Base.common]: ReasonSpace/Representation/Measurement/CommonOrder.lean#L94
[ReasonSpace.Paper.Base.coordinates]: ReasonSpace/Representation/Coordinates.lean#L72
[ReasonSpace.Paper.Base.model]: ReasonSpace/Representation/Measurement/LocalOrder.lean#L71
[ReasonSpace.Paper.Base.null]: ReasonSpace/Representation/Comparison/Ranking.lean#L108
[ReasonSpace.Paper.Base.stable]: ReasonSpace/Representation/Measurement/LocalMeasure.lean#L49
[ReasonSpace.Paper.Cross.coordinates]: ReasonSpace/Consequences/Geometry/Cross.lean#L86
[ReasonSpace.Paper.Cross.square]: ReasonSpace/Consequences/Geometry/Cross.lean#L102
[ReasonSpace.Paper.Cross]: ReasonSpace/Consequences/Geometry/Cross.lean#L69
[ReasonSpace.Paper.Display.History]: ReasonSpace/Consequences/Constructions/Recipes.lean#L33
[ReasonSpace.Paper.Frame.approximate]: ReasonSpace/Consequences/Constructions/Programs.lean#L194
[ReasonSpace.Paper.Frame]: ReasonSpace/Consequences/Constructions/Frames.lean#L26
[ReasonSpace.Paper.Full.shift]: ReasonSpace/Representation/Comparison/Shifts.lean#L111
[ReasonSpace.Paper.Independence.domain_agrees_on_questions]: ReasonSpace/Independence/Theorem.lean#L48
[ReasonSpace.Paper.Independence.independent]: ReasonSpace/Independence/Theorem.lean#L11
[ReasonSpace.Paper.Laws.model]: ReasonSpace/Consequences/Decisions/Model.lean#L33
[ReasonSpace.Paper.Laws.move]: ReasonSpace/Representation/Comparison/Move.lean#L51
[ReasonSpace.Paper.Laws.ray]: ReasonSpace/Representation/Comparison/Direction.lean#L131
[ReasonSpace.Paper.Laws.representation]: ReasonSpace/Representation/ByShares.lean#L27
[ReasonSpace.Paper.Laws.shape]: ReasonSpace/Consequences/Decisions/Model.lean#L81
[ReasonSpace.Paper.Laws.sign_add]: ReasonSpace/Representation/Comparison/Addition.lean#L57
[ReasonSpace.Paper.Laws.sign_iff_slot]: ReasonSpace/Representation/Comparison/LocalSign.lean#L33
[ReasonSpace.Paper.Laws.third_possible]: ReasonSpace/Consequences/Constructions/Steps.lean#L185
[ReasonSpace.Paper.Laws.toLaws_rules]: ReasonSpace/Foundations/Encoding.lean#L171
[ReasonSpace.Paper.Laws]: ReasonSpace/Foundations/Questions.lean#L139
[ReasonSpace.Paper.Permitted]: ReasonSpace/Language/Comparisons.lean#L17
[ReasonSpace.Paper.Regroup.iff_weights]: ReasonSpace/Foundations/Regrouping.lean#L35
[ReasonSpace.Paper.Regroup]: ReasonSpace/Language/Descriptions.lean#L29
[ReasonSpace.Paper.RepeatedPair]: ReasonSpace/Language/Comparisons.lean#L23
[ReasonSpace.Paper.RepresentsAll.create]: ReasonSpace/Consequences/Constructions/Creation.lean#L93
[ReasonSpace.Paper.Rules.answers_toLaws]: ReasonSpace/Foundations/Encoding.lean#L185
[ReasonSpace.Paper.Rules.representation]: ReasonSpace/Representation/Theorem.lean#L34
[ReasonSpace.Paper.Rules.toLaws]: ReasonSpace/Foundations/Encoding.lean#L84
[ReasonSpace.Paper.Rules]: ReasonSpace/Language/Comparisons.lean#L38
[ReasonSpace.Paper.SameAnswers]: ReasonSpace/Foundations/Questions.lean#L131
[ReasonSpace.Paper.Valid]: ReasonSpace/Foundations/Shares.lean#L95
[ReasonSpace.Paper.certificate]: ReasonSpace/Consequences/Decisions/Certificates.lean#L88
[ReasonSpace.Paper.drawingAnswers]: ReasonSpace/Representation/Theorem.lean#L12
[ReasonSpace.Paper.euclideanRepresentation]: ReasonSpace/Representation/Theorem.lean#L51
[ReasonSpace.Paper.ofDrawing]: ReasonSpace/Representation/Drawing.lean#L110
[ReasonSpace.Paper.rules_of_drawing]: ReasonSpace/Representation/Theorem.lean#L43
[ReasonSpace.Paper.valid_iff_legal]: ReasonSpace/Foundations/Regrouping.lean#L54
[ReasonSpace.inner_quotient]: ReasonSpace/Representation/InnerProduct/Inner.lean#L12
