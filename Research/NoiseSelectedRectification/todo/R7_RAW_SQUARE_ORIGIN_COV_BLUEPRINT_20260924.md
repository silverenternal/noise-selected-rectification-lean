# R7 raw square origin CoV: atomic blueprint

**Status:** `passed` for the two literal raw branch equalities and their scalar-log compositions.

## Exact obligation

For every real `b`, construct, without a finiteness premise or a conditional transport certificate,

```lean
Measure.map squareMap (source (Ioc 0 b)) = target (Ioc 0 b)
Measure.map squareMap (sourceNeg (Ioc 0 b)) = target (Ioc 0 b).
```

The old `Icc a b`, `a > 0`, proof cannot instantiate this window. A valid atom must handle the
integrable square-Jacobian singularity at the origin directly.

## Implemented route

For each Borel test set `s`, apply Mathlib's one-dimensional monotone Jacobian formula to
`Real.sqrt` on `Ioc 0 b ∩ s`, and its antitone version to `fun t => -Real.sqrt t`. Their images
are exactly the positive and negative raw source restrictions. The derivative is respectively
`1/(2*sqrt t)` and its negative, which is literally `squareCoordinateJacobian t`. Thus the
formula gives measure equality directly; it does not pass through Bochner indicators or an
unproved endpoint limit.

## Composition gate

Compose the resulting target equality with the independently checked
`R7DirectLogWindowCOV20260924.map_escapeScalar_target_Ioc_eq`. This yields checked positive and
negative raw scalar escape-window equalities. It still does not by itself construct the tagged
`Bool × volume` local-reference equality or its global sigma-finite reassembly.
