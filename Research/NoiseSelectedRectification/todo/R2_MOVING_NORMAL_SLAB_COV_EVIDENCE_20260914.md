# Evidence: R2 common inverse-COV/density-floor radius

`R2MovingNormalSlabCOV.lean` proves
`exists_commonRadius_inverseCOV_densityFloor_likelihoodLower`.

At every literal clean-stratum point with a Gaussian-compatible prior, it
returns one positive radius `r`, a positive constant `c`, and a normal
Lipschitz constant `L`.  On the same F-derived inverse closed ball it
certifies all of:

* membership in the literal rank-selected inverse-chart target and agreement
  with its IFT inverse;
* pointwise `C1` regularity required by the existing square COV theorem;
* a positive lower floor for the live determinant times Gaussian prior density;
* the lower Gaussian likelihood profile controlled by normal displacement.

Lean check:

```text
lake env lean Research/NoiseSelectedRectification/R2MovingNormalSlabCOV.lean
```

passed with only `propext`, `Classical.choice`, and `Quot.sound` in the axiom
printout.

This does not yet prove the moving-slab likelihood mass lower bound.  The
remaining concrete assembly must apply local COV to
`WithLp.toLp '' (closedBall p0.fst epsilon × closedBall p0.snd s)` and transport
the product-ball volume lower bound through the base equivalence.  The new
theorem removes the prior radius mismatch: all density, residual, COV, and
inverse-chart premises now hold on one common cell before that rescaling step.
