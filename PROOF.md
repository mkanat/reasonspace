# Guide to the ReasonSpace proof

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

The [proof index](https://github.com/mkanat/axioms/blob/main/space/formalized.md#lean-proof-index) covers T1–T9 in this library. Start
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

[ReasonSpace.OrderModel.Ext.parallelogram]: ReasonSpace/Representation/InnerProduct/Plane.lean#L99
[ReasonSpace.OrderModel.Ext.reflects]: ReasonSpace/Representation/InnerProduct/Reflection.lean#L82
[ReasonSpace.OrderModel.compares]: ReasonSpace/Representation/Measurement/Measure.lean#L115
[ReasonSpace.OrderModel.extension]: ReasonSpace/Representation/InnerProduct/Extension.lean#L41
[ReasonSpace.Paper.Ask]: ReasonSpace/Foundations/Questions.lean#L15
[ReasonSpace.Paper.Base.Encodes.recover]: ReasonSpace/Representation/Recovery.lean#L67
[ReasonSpace.Paper.Base.Encodes.right]: ReasonSpace/Representation/Boundary.lean#L144
[ReasonSpace.Paper.Base.common]: ReasonSpace/Representation/Measurement/CommonOrder.lean#L98
[ReasonSpace.Paper.Base.coordinates]: ReasonSpace/Representation/Coordinates.lean#L76
[ReasonSpace.Paper.Base.model]: ReasonSpace/Representation/Measurement/LocalOrder.lean#L75
[ReasonSpace.Paper.Base.null]: ReasonSpace/Representation/Comparison/Ranking.lean#L112
[ReasonSpace.Paper.Base.stable]: ReasonSpace/Representation/Measurement/LocalMeasure.lean#L53
[ReasonSpace.Paper.Cross.coordinates]: ReasonSpace/Consequences/Geometry/Cross.lean#L90
[ReasonSpace.Paper.Cross.square]: ReasonSpace/Consequences/Geometry/Cross.lean#L106
[ReasonSpace.Paper.Cross]: ReasonSpace/Consequences/Geometry/Cross.lean#L73
[ReasonSpace.Paper.Display.History]: ReasonSpace/Consequences/Constructions/Recipes.lean#L37
[ReasonSpace.Paper.Frame.approximate]: ReasonSpace/Consequences/Constructions/Programs.lean#L198
[ReasonSpace.Paper.Frame]: ReasonSpace/Consequences/Constructions/Frames.lean#L30
[ReasonSpace.Paper.Full.shift]: ReasonSpace/Representation/Comparison/Shifts.lean#L115
[ReasonSpace.Paper.Laws.model]: ReasonSpace/Consequences/Decisions/Model.lean#L37
[ReasonSpace.Paper.Laws.move]: ReasonSpace/Representation/Comparison/Move.lean#L55
[ReasonSpace.Paper.Laws.ray]: ReasonSpace/Representation/Comparison/Direction.lean#L135
[ReasonSpace.Paper.Laws.representation]: ReasonSpace/Representation/ByShares.lean#L31
[ReasonSpace.Paper.Laws.shape]: ReasonSpace/Consequences/Decisions/Model.lean#L85
[ReasonSpace.Paper.Laws.sign_add]: ReasonSpace/Representation/Comparison/Addition.lean#L61
[ReasonSpace.Paper.Laws.sign_iff_slot]: ReasonSpace/Representation/Comparison/LocalSign.lean#L37
[ReasonSpace.Paper.Laws.third_possible]: ReasonSpace/Consequences/Constructions/Steps.lean#L189
[ReasonSpace.Paper.Laws.toLaws_rules]: ReasonSpace/Foundations/Encoding.lean#L175
[ReasonSpace.Paper.Laws]: ReasonSpace/Foundations/Questions.lean#L143
[ReasonSpace.Paper.Permitted]: ReasonSpace/Language/Comparisons.lean#L21
[ReasonSpace.Paper.Regroup.iff_weights]: ReasonSpace/Foundations/Regrouping.lean#L39
[ReasonSpace.Paper.Regroup]: ReasonSpace/Language/Descriptions.lean#L33
[ReasonSpace.Paper.RepeatedPair]: ReasonSpace/Language/Comparisons.lean#L27
[ReasonSpace.Paper.RepresentsAll.create]: ReasonSpace/Consequences/Constructions/Creation.lean#L97
[ReasonSpace.Paper.Rules.answers_toLaws]: ReasonSpace/Foundations/Encoding.lean#L189
[ReasonSpace.Paper.Rules.representation]: ReasonSpace/Representation/Theorem.lean#L38
[ReasonSpace.Paper.Rules.toLaws]: ReasonSpace/Foundations/Encoding.lean#L88
[ReasonSpace.Paper.Rules]: ReasonSpace/Language/Comparisons.lean#L42
[ReasonSpace.Paper.SameAnswers]: ReasonSpace/Foundations/Questions.lean#L135
[ReasonSpace.Paper.Valid]: ReasonSpace/Foundations/Shares.lean#L99
[ReasonSpace.Paper.certificate]: ReasonSpace/Consequences/Decisions/Certificates.lean#L92
[ReasonSpace.Paper.drawingAnswers]: ReasonSpace/Representation/Theorem.lean#L16
[ReasonSpace.Paper.ofDrawing]: ReasonSpace/Representation/Drawing.lean#L114
[ReasonSpace.Paper.rules_of_drawing]: ReasonSpace/Representation/Theorem.lean#L47
[ReasonSpace.Paper.valid_iff_legal]: ReasonSpace/Foundations/Regrouping.lean#L58
[ReasonSpace.inner_quotient]: ReasonSpace/Representation/InnerProduct/Inner.lean#L16
