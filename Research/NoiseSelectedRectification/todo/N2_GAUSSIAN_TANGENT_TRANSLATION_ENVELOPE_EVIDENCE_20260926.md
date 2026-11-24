# Actual selected curved image: separable finite-noise Gaussian envelope

`N2GaussianTangentTranslationEnvelope20260926.lean` proves a physical prior
inequality valid in every translated orthogonal tangent frame:

```text
exp(-‖z‖²/2) ≤ exp(‖x‖²/2) · exp(-‖Proj_tan(z-x)‖²/4).
```

It identifies `Proj_tan(z-x)` with the **actual selected chart** tangent
coordinate at every point of that chart's true image. Combining this prior
bound with the already proved exact projected-normal residual Gaussian and
selected inverse-Jacobian determinant floor yields a separable bound for the
**entire off-fibre inverse-COV density**, uniform in positive noise apart
from the normal Gaussian. The final theorem integrates it over the genuine
promoted physical cell, taking the tangent base to be the whole tangent
space and its integrable Gaussian as `G`, with no same-cell zero-section
projection containment premise. It gives the correct `epsilon ^ rank`
factor and an explicit coefficient proportional to
`determinantFloor(n)⁻¹ · prior.normalizingConstant · exp(‖base(n)‖²/2)`.

Focused command:

```sh
lake env lean Research/NoiseSelectedRectification/N2GaussianTangentTranslationEnvelope20260926.lean
```

Passed. All four exported theorems print only `propext`,
`Classical.choice`, and `Quot.sound`. The coefficient depends on the cell;
no summability, same-allocation `G_q` comparison, unconditional affine
canonical nonescape, or generic posterior limit follows from this theorem.
