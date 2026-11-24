# N1/G2 fixed-union actual-posterior restriction evidence (2026-09-24)

## Scope

`N1AffineUniformActualPosteriorRestriction20260924.lean` uses only the fixed,
prior- and epsilon-independent candidates and least-index owned cells from
`N1AffineUniformGlobalOwnedCOV20260924`.  The prior and noise parameter enter
only in the literal component measures.

## Exact identities

For every owned index, the module proves that

```text
affineUniformOwnedSourceMeasure i
  = affineCompletePhysicalNumeratorMeasure.restrict (ownedCell i).
```

The proof unfolds the corrected physical measure, uses its exact
`correctedExplicitCellMeasure_eq_physical` identity, and uses the literal
containment of the same owned cell in the same total COV cell.

Pairwise disjointness, measurability, `Measure.restrict_iUnion`, and the exact
owned-union equality then give

```text
Measure.sum affineUniformOwnedSourceMeasure
  = affineCompletePhysicalNumeratorMeasure.restrict affineUniformCandidateUnion
  = affineActualPhysicalNumeratorMeasure.restrict affineUniformCandidateUnion.
```

The second equality is the registered Gaussian-prior compatibility identity;
it is the genuine prior-times-residual-likelihood numerator.

Finally, the module proves that normalizing the source sum equals conditioning
the genuine `residualPosteriorMeasure` on the same fixed union:

```text
affineNormalizeMeasure (Measure.sum affineUniformOwnedSourceMeasure)
  = affineNormalizeMeasure
      (residualPosteriorMeasure.restrict affineUniformCandidateUnion).
```

The scalar cancellation is proved for `ENNReal` measures under the exact
positive/finite mass hypotheses.  Positivity comes from the already proved
first nonempty owned component; full-evidence positivity and finiteness come
from the actual posterior numerator.  No translated-raw law is used.

## Verification

From the repository root:

```text
lake env lean Research/NoiseSelectedRectification/N1AffineUniformActualPosteriorRestriction20260924.lean
```

The exported axiom checks report only `propext`, `Classical.choice`, and
`Quot.sound`; no `sorryAx` appears.  Neither `lakefile.lean` nor the trusted
boundary is changed by this atom.
