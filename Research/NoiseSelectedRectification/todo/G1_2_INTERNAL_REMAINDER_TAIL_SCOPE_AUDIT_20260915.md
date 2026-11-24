# G1-2 internal-remainder tail scope audit

Date: 2026-09-15

Status: **the promoted-complement tail is proved at its stated scope, but it
does not control the internal off-fibre remainder required by G1-2.** This
narrows the next admissible G1-2 atom; it does not promote G1-2 or G2-2.

## Existing proved tail

`P2NSRSPromotedComplementTail.lean` proves a literal Gaussian estimate on
the complement of the promoted near-level allocation.  In its notation,
for a positive residual-gap threshold `r`,

```text
integral_{(nearLevelCanonicalAllocatedRegion)^c}
  residualGaussianLikelihood(data, epsilon)
  <= exp(-r^2/(2 epsilon^2)).
```

The same module derives normalized complement suppression when a genuine
selected-cell evidence floor is supplied.  Its evidence reassembly uses the
same allocated cells and complement, so this is not a numerator/denominator
mismatch.  The declarations are conventional Lean theorems, not an assumed
posterior-tail field.

## Why it is insufficient for G1-2

G1-2 needs a bound for portions *inside*
`nearLevelCanonicalAllocatedRegion` which cannot be reassembled into
source-valid normal-times-base pieces with one-time literal slice charge.
Those portions lie below the promoted residual-gap threshold by construction.
The complement theorem is therefore inapplicable: its only exponential
factor is obtained from the strict residual lower bound outside the allocated
region.

The finite models in
`P2FiniteLeastIndexAllocationObstruction.lean` and
`G1_2_COMMON_PHYSICAL_TUBE_REFINEMENT_COUNTERMODEL_20260915.lean` exhibit
the precise failure mode.  A positive-volume allocated/source-head portion
can have empty own zero slice or require incompatible source-valid normal
windows while remaining inside a bounded near-level band.  Neither the
outside-region residual gap nor the associated complement integral says
anything about its mass.

Thus the implication

```text
promoted complement has Gaussian tail
  -> internal allocated off-fibre remainder has Gaussian tail
```

is not present in the current Lean interfaces and must not be used in a G1-2
composition.

## Next admissible successor

An admissible successor must prove one of the following for the internal
remainder `R_epsilon` itself, from NSR-S geometry rather than as a final
theorem hypothesis:

1. `R_epsilon` is likelihood-a.e. null;
2. `norm residual >= r_epsilon` on `R_epsilon`, with an explicit scale that
   makes its Gaussian integral negligible relative to a proved evidence
   floor; or
3. `R_epsilon` has a derived bounded-multiplicity, section-controlled
   physical refinement whose total literal slice charge is summable.

The finite countermodels are mandatory falsification tests: a proposed result
whose premises accept their positive-volume internal remainder but conclude
one of the three alternatives is false.  A conditional wrapper that assumes
the displayed remainder property is only a wiring lemma and cannot advance
G1-2.

## Reproduction boundary

The exact proved complement statements and their scope are in
`P2NSRSPromotedComplementTail.lean`, notably
`setIntegral_residualGaussianLikelihood_le_promoted_gap_exponential` and
`promotedComplement_posteriorWeight_tendsto_zero_of_evidence_floor`.
The internal obstruction replay remains

```sh
lake env lean Research/NoiseSelectedRectification/P2FiniteLeastIndexAllocationObstruction.lean
lake env lean Research/NoiseSelectedRectification/G1_2_COMMON_PHYSICAL_TUBE_REFINEMENT_COUNTERMODEL_20260915.lean
```

This audit records a scope separation, not a new tail theorem.
