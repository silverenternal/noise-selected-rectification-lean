# Periodic simple-root profile: explicit physical cemetery

For `F_g(s,y)=(y g(s),y(y-1))`, use the literal sheet strip
`|y|<1/2` and boxes `|s-(r+nP)|<ρ`, `|y-1|<ρ`, indexed by the finite
period-root catalogue and `n:ℤ`. Their union is measurable and the cemetery
is its exact complement; this avoids the opaque canonical chart source.

The source-side intermediate hypothesis is a one-dimensional exterior gap:
`η ≤ |g(s)|` whenever every repeated root is at least `ρ` away from `s`,
with `ρ,η>0`. It is a property of the literal profile and root catalogue,
not a posterior or atlas assumption. For periodic continuous `g` with a
complete finite root catalogue, it follows from compactness of one period
for every fixed `ρ>0`. This implication is now proved in Lean as
`exists_profileClassExteriorGap` directly from `PeriodicSimpleRootProfile`.

Outside the sheet and boxes, `|y|≥1/2`. If `|y-1|≥ρ`, then the second
residual contributes at least `ρ²/4`. Otherwise the exterior gap gives
`|g(s)|≥η`, so the first contributes at least `η²/4`. Thus the true residual
energy is at least `Δ=min(ρ²,η²)/4>0`. The Gaussian cemetery mass is bounded
by total Gaussian prior mass times `exp(-Δ/(2ε²))`, hence is `o(ε²)`.

The module proves the measurable region, disjoint sheet/root union for
`ρ≤1/4`, exact full-plane three-piece evidence identity, conditional energy
and Gaussian mass bounds, and the unconditional profile-class conclusion
`exists_profileClass_cemetery_secondOrder_tendsto_zero`. All claims use the
actual Gaussian density. It does not claim full two-term evidence or
posterior laws; root-box overlap and isolated coefficient summation remain
separate tasks.
