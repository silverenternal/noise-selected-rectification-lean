# Semantic audit: affine live-correction realisation

| Item | Checked literal object | Status |
|---|---|---|
| Physical numerator | `affineAlignedPhysicalWeight P prior epsilon` | exact |
| Explicit denominator | fixed-centre weight at `affineAnchoredStratumCenter P.R.A 0` | exact |
| Cell | `P.cell` on both sides of the constancy statement | exact |
| Scalar codomain | real quotient mapped by `ENNReal.ofReal` | exact, positive and finite |
| Live selected density | reached only through the earlier conditional same-cell COV | not identified here |
| Constancy | reduced to a real quotient predicate | open, not asserted |
| Log mismatch | literal ambient norm, residual norm, explicit chart and same centre | exact |

The atom narrows the remaining analytic obligation while preserving the
existing selected-chart/global-chart boundary.
