# R4 branch-adapted left-halfline majorant semantic audit

Date: 2026-09-24

`R4BranchAdaptedLeftHalflineMajorantAtom20260924.lean` imports the literal
algebraic kernel `h` and the checked Voronoi midpoint identity.

| Declaration | Verified statement |
| --- | --- |
| `twoContactDistance_eq_abs_on_left` | the actual nearest distance on `y ≤ L/2` is `|y|` |
| `half_separation_le_abs_sub_on_left` | the remote displacement is at least `L/2` |
| `half_separation_even_pow_le_remote_even_pow` | that lower bound survives the even remote-contact power |
| `h_le_left_halfline_majorant` | the literal kernel is bounded by the frozen-remote-contact exponential |

The last theorem uses monotonicity of `exp` and nonnegativity of the even
zero-contact power. It is pointwise: it contains no `Measure.map`,
`IntegrableOn`, `integral`, substitution theorem, normalizer, or uniform
moment conclusion. It cannot be read as a left restricted-integral estimate
or as display (13).
