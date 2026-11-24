# Affine C1-aligned first-cell semantic audit (2026-09-24)

| Object | Before shrink | After shrink | Audit |
|---|---|---|---|
| allocation | `P.R` | `Q.P.R = P.R` | literal equality |
| centre | `P.R.A...center 0` | same expression | unchanged |
| cell map | global affine coordinate at centre | same map | only radius shrinks |
| selected chart | chart at centre | same chart | unchanged |
| local-COV data | `covRadius`, `covShift`, canonical proof | same fields | unchanged |
| canonical child | `(0,0)` | `(0,0)` | unchanged |
| area map/measure | actual zero slice and `H^1` | same objects | certificate restricted |
| strict inverse | selected local inverse at centre | same inverse | certified on owned ball |

The original cell is not asserted to fit the ball.  The result is a smaller
positive-radius cell on which the exact selected-chart image has the required
containment.
