# N3: uniform physical cemetery second-order negligibility

`N3ProfileCemeteryUniformSecondOrder20260927.lean` proves that for every
periodic simple-root profile, every positive physical root-box radius, and
every tolerance `η>0`, one sufficiently small-noise range works
**simultaneously for all continuous unit-bounded physical tests**:

```text
‖c₂ ∫_{physical cemetery} profileClassDensity ε · test / ε²‖ < η.
```

The proof bounds each weighted integral by the same actual unweighted
cemetery mass and invokes its previously proved `o(ε²)` limit. It keeps the
literal physical region and Gaussian normalization constant. This closes
the cemetery component of a possible uniform profile numerator expansion;
the root-box component and its uniform test control remain open.

Focused `lake env lean` passed. The printed theorem uses only `propext`,
`Classical.choice`, and `Quot.sound`, with no `sorry` or custom axiom.
