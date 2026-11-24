# Affine C1-aligned determinant-bound semantic audit (2026-09-24)

| Object | Input | Output | Audit |
|---|---|---|---|
| allocation | `Q.P.R` | `Q'.P.R` | literal equality |
| centre | anchored centre `0` | same expression | unchanged |
| physical cell | open affine square | same map, half radius | strict refinement |
| selected inverse | local inverse at centre | same definition | unchanged |
| derivative equivalence | selected `e` at centre | same definition | unchanged |
| child/area | `(0,0)` certificate | restricted certificate | same indices/maps/measures |
| bound domain | normal window × base footprint | exact domain of `Q'.P` | no proxy domain |
| bound | none | finite `H : ENNReal` | `H ≠ ∞` proved |

The compact set is only an envelope used to obtain the bound.  The theorem's
quantified domain remains the exact frozen-Haar product preimage domain.
