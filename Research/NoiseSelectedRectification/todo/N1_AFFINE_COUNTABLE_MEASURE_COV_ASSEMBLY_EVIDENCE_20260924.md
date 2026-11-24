# N1 affine countable measure-COV assembly evidence (2026-09-24)

## Artifacts

```text
Research/NoiseSelectedRectification/N1AffineCountableMeasureCOVAssembly20260924.lean
Research/NoiseSelectedRectification/todo/N1_AFFINE_COUNTABLE_MEASURE_COV_ASSEMBLY_BLUEPRINT_20260924.md
Research/NoiseSelectedRectification/todo/N1_AFFINE_COUNTABLE_MEASURE_COV_ASSEMBLY_SEMANTIC_AUDIT_20260924.md
```

## Kernel-checked declarations

1. `map_sum_eq_sum_of_termwise_COV`: a common measurable map and termwise
   exact COV identities assemble into exact COV of `Measure.sum`.
2. `pairwise_mutuallySingular_of_disjoint_supports`: literal pairwise-disjoint
   support certificates imply pairwise mutual singularity of the summands.
3. `countable_normalized_probability_COV_package`: returns source and target
   mutual singularity, probability witnesses for both normalized sums, and
   their exact normalized pushforward identity.

Supporting checked lemmas identify the summed total mass with the component
mass `tsum`, derive positivity from one positive component, and derive
finiteness from `tsum ≠ ∞`.

## Focused verification

The root agent serially ran

```text
lake env lean \
  Research/NoiseSelectedRectification/N1AffineCountableMeasureCOVAssembly20260924.lean
```

and it completed with exit code `0`. All three exported `#print axioms`
checks reported exactly

```text
[propext, Classical.choice, Quot.sound]
```

with no `sorryAx`.

The proof in fact works for an arbitrary index type; the intended live caller
specializes it to a countable all-pair index. The unused global `Countable`
assumption was therefore removed after focused replay.

## Caller boundary

The module is an assembly consumer. A live all-pair caller must still provide
the actual common map, component measures, literal support sets, termwise COV,
one positive component, and finite total mass `tsum`. No such producer is
silently inferred here.

## Registered aggregate replay

Status: `passed_scoped; registered`.

The post-registration `lake build FlowAArchitectureProofs` completed with
10,016 jobs.  The trusted source check and transitive trusted-boundary replay
passed and checked 16,521 VPSP declarations, using only `propext`,
`Classical.choice`, and `Quot.sound`.
