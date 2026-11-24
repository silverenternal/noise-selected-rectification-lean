# Semantic audit — R4 uniform-constant nonnegativity

`compactPositiveUniformConstant` is exactly
`(∫ compactEnvelope m n α) / compactHFloor n`.  Its proof unfolds the actual
three indicators: the central factor is `3^α ≥ 0`; both tails are products of
`|y|^α ≥ 0` and an exponential.  It therefore does not substitute the kernel
or an absolute-value surrogate for the compact envelope.

`largePositiveUniformConstant` is exactly the sum
`leftProfileConstant / leftRootConstant + rightProfileConstant /
rightRootConstant`.  The imported profile lemmas refer to the same fixed
full-line transformed profiles, and the imported strict facts refer to the
same root coefficients. No scale, separation, numerator, normalizer, measure,
or contact weight is introduced.

The maximum is the exact maximum used by the positive/all-separation assembly.
The module neither consumes nor discharges the Hölder or small-contact
hypotheses needed by display-(14); it only supplies a premise available to
those downstream results.
