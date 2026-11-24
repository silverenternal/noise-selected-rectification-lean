# Periodic F-side frozen-projection distortion blueprint (2026-09-27)

For a sheet centre `(s₀,0)`, the zero-fibre active residual direction of
the actual map `F(s,h)=(h sin(πs),h(h-1))` is `(sin(πs₀),-1)`.
At a live point `(s,h)`, its vertical derivative is
`(sin(πs),2h-1)`.  The signed frozen-range projection of that derivative,
before division by the positive norm of the centre direction, is

`D = 1 + sin(πs₀) sin(πs) - 2h`.

At the zero point `(s₀,0)` it equals `D₀=1+sin²(πs₀)`.  On the explicit
same-centre window `|h|≤1/8` and
`|sin(πs)-sin(πs₀)|≤1/4`, prove `D≥D₀/2` in Lean.
This supplies a uniform positive normal-projection lower bound and a
factor-two reciprocal bound for the concrete F-side geometry.

This is a **windowed F-side producer**, not yet the exact selected inverse
Jacobian caller: the original canonical selected image must be shown to lie
in this window, the moving tangent/area factor must be compared to the
zero-normal section, and the resulting weighted constants must be summable
over cells.  Do not replace that allocation by a hand-picked atlas.

For the explicit projected-residual coordinate with horizontal tangent
coordinate, test a second scalar identity.  Writing `A` for the horizontal
derivative numerator, `D>0` for the vertical numerator and `G>0` for the
centre normal Gram squared, the tangent factor is
`sqrt(1+(A/D)^2)` and the live projected-residual normal Gram is
`sqrt((A²+D²)/G)`. Their ratio is **exactly** `sqrt(G)/D`.
This cancellation would remove the moving tangent factor once those two
explicit expressions are identified with the *original selected inverse*
coordinates.  Its algebra alone is not such an identification.
