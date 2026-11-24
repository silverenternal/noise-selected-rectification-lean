# Profile root boxes: countable physical reassembly

The existing profile theorem supplies `σ>0` separating every two distinct
repeated roots. The derivative-derived coercivity theorem supplies a uniform
radius `δ>0`. Choose `ρ=min(σ/4,δ/2,1/8)`; then `ρ>0`, `ρ<σ/3`, `ρ<δ`,
`ρ<1/4`, and `2ρ≤σ`. This radius works for every integer translate.

Index boxes by `profile.roots × ℤ` and map `(r,n)` to the actual source-space
box centred at `periodicRootPoint r n`. Label injectivity implies distinct
indices have different physical centres. Separation and `2ρ≤σ` then give
pairwise disjoint boxes. Each box is open, hence measurable. For any globally
integrable physical density `f`, `hasSum_integral_iUnion` identifies its
integral over the actual countable union with the sum of its physical box
integrals. This is an exact reassembly identity; coefficient exchange and
profile-specific mass limits remain separate.
