# R7 scalar physical posterior objects — evidence (2026-09-23)

## Registered scope

`R7ScalarPhysicalPosteriorObjects20260923.lean` registers the literal scalar
physical objects needed before the pending R7 product COV theorem can even be
stated:

- `scalarPhysicalRawDensity L beta (x,y)`, exactly the manuscript's two
  standard-Gaussian densities times its likelihood at
  `a_beta(x) = exp(-x^2/2)(1+x^2)^beta` and `epsilon = exp(-L)`;
- `scalarPhysicalCoordinate L beta (x,y) =
  ((x^2, sign x), a_beta(x)y/exp(-L))`;
- `scalarPhysicalReferenceMeasure = volume.prod volume` and its raw-density
  tilt;
- the independent Gaussian prior and the same posterior represented as a
  likelihood tilt of that prior;
- measurability of all displayed densities and the physical coordinate, and
  strict pointwise positivity of the raw density;
- the exact equality between the Gaussian-prior likelihood tilt and the
  `volume.prod volume` raw-density measure.

The public declarations were checked with only Lean's standard logical
foundations (`propext`, `Classical.choice`, `Quot.sound`).

## Registration and focused reproduction

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake env lean Research/NoiseSelectedRectification/R7ScalarPhysicalPosteriorObjects20260923.lean
lake build Research.NoiseSelectedRectification.R7ScalarPhysicalPosteriorObjects20260923
```

Both commands passed; the registered target build completed successfully at
8,768 jobs.  The source is included in `FlowAArchitectureProofs` and
`NSRTrustedBoundary.lean`.

After registration, the full project replay also passed:

```text
lake build FlowAArchitectureProofs     9,665 jobs, exit 0
lake env lean scripts/NSRTrustedBoundary.lean
  13,237 declarations, exit 0
NSRAuditCoverage.py                    531 cited / 1,015 closure, 0 missing, 0 uncovered
```

The trusted-boundary script passed with no `sorry`, custom axiom, or opaque
source; `git diff --check` passed.

## Boundary

This atom proves the two raw-measure presentations equal, but does not yet
define a normalized posterior, prove finite positive mass or its equality to
the existing iterated normalizer, or prove a square/sign/normal weighted
pushforward.  It is therefore progress
on the object-encoding blocker, not a physical R7 TV theorem or submission
result.
