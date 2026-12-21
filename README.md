# ReasonSpace

Lean 4.36 and mathlib proofs for
[Space From Reason Alone](https://github.com/mkanat/axioms/blob/main/space/space_from_reason_alone.md). The
[mathematical formalization](https://github.com/mkanat/axioms/blob/main/space/formalized.md) contains the definitions,
axioms, proofs and an index of the Lean results.

The Lean code and tools are available under the [Apache License 2.0](LICENSE).
The linked papers are published separately under CC BY 4.0.

## Where to start

Start with the
[Euclidean Representation Theorem][ReasonSpace.Paper.euclideanRepresentation]
and its [premises][ReasonSpace.Paper.Rules]. Import
`ReasonSpace.Representation.Theorem` for the theorem or `ReasonSpace` for the
whole paper.

See the [proof guide](PROOF.md) for the assumptions, the steps of the proof,
and examples of checking and constructing drawings.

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

## Palomar

[Challenge.lean](Challenge.lean) states the two results using only Mathlib.
[Solution.lean](Solution.lean) proves them using the library. The two
`sorry` placeholders belong only to the Challenge. Run
`lake build Challenge Solution` to compile the modules separately.

- `representationIff` characterizes the comparison systems that admit an
  injective Euclidean drawing of the stated dimension.
- `globalOrder` shows how to compare any two label pairs from those answers.
  For disjoint pairs AB and CD, ask at the join AC about the joins BC and AD.
  In every drawing the distances in this question are half of AB and CD.

[comparator.json](comparator.json) selects both theorems for comparison.
[formalization.yaml](formalization.yaml) describes the scope and sources.

## Updating the proof index

Run `python3 tools/proof_index.py` to refresh declaration links in the README
and proof guide.
Use `--check` for a read-only check, or `--json` to print a mapping from
paper captions to relative source paths and lines. Install the optional
hooks with `prek install` to check the index on commit.

For a new paper entry, add a unique caption and fully qualified declaration
name separated by a tab to `proof-index.tsv`. Add `[caption](lean)` in the
formalization when updating the submodule in the axioms repository.
In either document, use a reference link such as `[Laws][ReasonSpace.Paper.Laws]`
with a definition at the end of the file.

[ReasonSpace.Paper.Independence.domain_agrees_on_questions]: ReasonSpace/Independence/Theorem.lean#L52
[ReasonSpace.Paper.Independence.independent]: ReasonSpace/Independence/Theorem.lean#L15
[ReasonSpace.Paper.Laws]: ReasonSpace/Foundations/Questions.lean#L143
[ReasonSpace.Paper.Rules]: ReasonSpace/Language/Comparisons.lean#L42
[ReasonSpace.Paper.euclideanRepresentation]: ReasonSpace/Representation/Theorem.lean#L55
