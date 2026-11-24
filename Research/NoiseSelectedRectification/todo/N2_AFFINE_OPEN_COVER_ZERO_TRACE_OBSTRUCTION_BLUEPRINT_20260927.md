# Affine open-cover zero-trace obstruction (2026-09-27)

**State:** passed for the open-cover-field countermodel. This audits exactly the
topological fields used by the certified allocation construction; it is not
a claim that its particular canonical reciprocal-grid source equals the
adversarial open set below.

## Countermodel

Work in the actual affine global normal–tangent product coordinates. Let
`T = Icc (-1) 1` and `E = {0} ×ˢ T`. Take the two open parent windows
`U₀ = Eᶜ`, `U₁ = univ` (and empty later windows). Both are open; `U₀`
contains fibre centres with tangent coordinate outside `T`, and `U₁`
contains every centre. Their least-index disjointification has
`C₁ = U₁ \ U₀ = E`. The cells are Borel, pairwise disjoint and cover the
entire zero fibre. The zero-normal section of `C₁` is exactly `T`, so its
physical Gaussian coefficient is strictly positive. But `C₁` has zero
two-dimensional Lebesgue and Gaussian-prior mass; therefore its actual
likelihood integral is zero for every positive noise parameter.

This is a direct failure of the desired fixed-cell coefficient limit under
the open-cover/disjointification fields alone. It also explains why the
normal-ray trace fails: for `t ∈ T` and `u ≠ 0`, `(εu,t) ∉ E` for every
`ε > 0`, whereas `(0,t) ∈ E`.

## Relation to the certified construction

`N1CertifiedRadiusAnchoredAllocation20260925` obtains open parent windows
as `zeroFibreCanonicalSource center ∩ ball center radius` and disjointifies
them. The canonical source is itself a same-centre metric ball, so the
actual parent windows are balls. The ball-frontier trace theorem and the
provenance constructor now prove the a.e. trace for the specific constructed
affine allocation. The example shows only that the *reported abstract
topological fields* cannot imply it for every inhabitant of the old
certified-allocation structure.

## Lean-facing atoms

Prove `E` is closed, `U₀/U₁` open, `disjointifyCover U 1 = E`, the disjoint
cells cover the zero section, the normalized actual likelihood of the
physical inverse image of `E` is identically zero, and the normalized
tangent Gaussian charge of `E` is positive. A final `¬ Tendsto` compares
the actual zero function with that positive coefficient.

`N2AffineOpenCoverZeroTraceObstruction20260927.lean` proves these claims
for the actual affine likelihood and standard Gaussian prior. Its focused
`lake env lean` check passed; all five `#print axioms` reports contain only
`propext`, `Classical.choice`, and `Quot.sound`.
