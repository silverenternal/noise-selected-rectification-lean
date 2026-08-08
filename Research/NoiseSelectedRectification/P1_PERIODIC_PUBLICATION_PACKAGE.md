# P1 periodic mixed-codimension publication package

Status: **Lean-certified concrete theorem package, not the general P1 theorem.**

The module
[`P1PeriodicMixedCodimensionPublicationTheorem.lean`](P1PeriodicMixedCodimensionPublicationTheorem.lean)
collects the scattered periodic witness results into two stable theorem
entry points.

## Positive theorem package

`periodic_mixed_codimension_positive_package` bundles the following facts for
the smooth forward map

\[
F(x,y)=(y\sin(\pi x),\,y(y-1)).
\]

1. The zero fibre is exactly a noncompact codimension-one sheet plus a
   countable family of codimension-two isolated branches.
2. For every fixed normal width around the sheet, the actual normalized
   finite-noise Gaussian posterior gives vanishing mass to its complement.
3. The full finite-noise posterior laws converge in the collapsed
   normal-rescaled space.
4. The original ambient posterior laws also converge in bounded-Lipschitz
   test topology to the sheet-supported measure with the nonconstant
   `pi/J` Gram coefficient.
5. The finite and limiting measures used in these statements are actual
   probability measures.

This is currently the cleanest independently auditable positive result in the
P1 route. It proves that the nonproper, countably variable-codimension
posterior-law phenomenon is real for one nonlinear model.

## Sharpness package

`escaping_probability_non_tight_sharpness_package` bundles the escaping
posterior witness as a sequence of genuine probability measures and proves
that this sequence is not tight. Its role is sharpness: local branchwise clean
asymptotics alone cannot replace a global tightness or geometric-complexity
condition.

## Boundary

This package deliberately does not prove the general countably clean P1
theorem. It does not derive a measurable nonlinear clean-fibre atlas,
Hausdorff/coarea disintegration, normal traces, or cross-stratum incidence
control for arbitrary `F`. The general route still requires either:

1. a narrowed theorem for a certified physical normal atlas class, or
2. a proof that the required atlas, allocation, trace, incidence, and `G_q`
   fields are produced by a broad intrinsic class of nonlinear maps.
