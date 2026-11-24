# Positive finite actual rectangle coefficient

For the exact radius returned by the full-normal/tangent DCT, shrink only
the lower-bound comparison rectangle so it lies within that radius, the
actual inverse residual upper-control ball, and the positive live density
ball. On this smaller rectangle the true finite-noise raw integrand has a
positive Gaussian lower bound. Integrate it using exact normal ball scaling
and positive tangent volume, then use set-integral monotonicity to bound the
original DCT rectangle from below by c epsilon^rank.

The proved normal-only affine identity turns this into a lower bound on
the same rescaled family in the DCT. Passing the bound through its limit
gives actualRectangleLimit≥c>0 without assuming coefficient positivity or
relying on the physical-mass assembler. Finally, nonintegrability would make
the real Bochner integral zero by integral_undef; strict positivity thus
also proves genuine integrability of the displayed limiting density.

This establishes a positive finite local coefficient. It does not identify
the coefficient with intrinsic Hausdorff/Gram mass or prove countable
summability or a global posterior asymptotic.

## Same-radius physical assembler

Reuse the proved positive raw DCT witness directly in a separate physical
assembler. The existing actual Xi change of variables and the exact linear
Haar plus normal-only affine scaling give the physical mass asymptotic.
Multiply the raw coefficient by the proved strictly positive Haar factor.
No independently chosen existential radius is identified with this one.
