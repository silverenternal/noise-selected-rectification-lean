# R7 critical full escape-reference fibre evidence

Module: `R7CriticalFullEscapeReferenceFibreENNReal20260924.lean`.

`fullEscapeReferenceDensity_critical_eq_explicit` unfolds the literal escape
reference density and its `if`-defined inverse factor. Under `r > 0` it
selects the positive branch, invokes the full-`D` fibre theorem at
`unescapeScalar A r`, unfolds this inverse to `exp(A*r)-1`, unfolds the
square/log Jacobian, and associates the `ENNReal` product.

The conclusion is relative to the actual positive escape reference and keeps
both the physical normalizer and scale. It is not a manuscript `q_L`
identification or a limit statement.
