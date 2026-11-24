# Refined Euclidean-to-product measure transport: focused evidence

`G2_2RefinedEuclideanProductMeasureTransport20260923.lean` composes the
existing refined physical-to-Euclidean ENNReal COV identity with the generic
Euclidean-to-normal×tangent product integral interface.  Its conclusion is a
single refined-cell equality between physical Gaussian likelihood mass and a
canonical-coordinate product integral.

The theorem is explicitly conditional on all analytic and geometric COV
window hypotheses, integrability hypotheses, measurability of the coordinate
cell, transport and coordinate weight, equality of the *restricted*
pushforward measure, and equality of the Euclidean Jacobian density with the
transported coordinate weight on that cell.  In particular, the theorem does
not derive `hpushforward` or `hweight` from the coordinate set equality or
from C¹ regularity.

Focused validation on 2026-09-23:

```sh
lake env lean Research/NoiseSelectedRectification/G2_2RefinedEuclideanProductMeasureTransport20260923.lean
```

The printed axiom report contains only `propext`, `Classical.choice`, and
`Quot.sound`.
