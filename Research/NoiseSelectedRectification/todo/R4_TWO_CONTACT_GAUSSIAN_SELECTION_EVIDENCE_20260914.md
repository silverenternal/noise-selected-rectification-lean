# R4 two-contact Gaussian selection evidence

The Lean module `P2TwoContactGaussianSelection.lean` is intended to combine:

- `P2TwoContactGaussianQuadraticUpper`: Gaussian quadratic-cutoff upper bound;
- `P2TwoContactGaussianCutoffLower`: Gaussian quartic-cutoff lower bound;
- `P2TwoContactExteriorRatio`: exterior/quartic ratio tends to zero;
- `P2TwoContactThreeRegionDecomposition`: exact literal integral partition;
- `P2ThreeRegionSelection`: the ratio-to-normalized-mass algebra.

The result must be accepted by a focused Lean check before this evidence is
treated as established.
