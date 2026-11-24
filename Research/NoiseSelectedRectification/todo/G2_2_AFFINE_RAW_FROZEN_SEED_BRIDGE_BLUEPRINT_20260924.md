# G2-2 affine raw/frozen-Haar density seed bridge

**Stage:** 02 physical-tail middleware. **Status:** `in_progress`.

## Exact atom

For an explicitly supplied continuous linear equivalence
`e : NSRSAmbient 2 ≃L WithLp 2 (ℝ × ℝ)`, define a *synthetic* source density
by multiplying the raw ambient affine density by the reciprocal frozen Haar
factor.  Prove that `frozenHaarPulledProductDensity e seed` evaluated at the
literal frozen coordinate of `w` equals `affineExplicitRawDensity w`.

This is an algebraic calibration of the two definitions, valid pointwise and
therefore on any supplied selected-source cell. It establishes no claim that
the seed equals the live inverse-COV density used by the canonical theorem.

## Dependency / failure gate

The needed missing identification is
`rho_live = reciprocalHaarFactor * affineExplicitRawDensity` on a common
selected-source cell, plus a bridge between its product coordinate and the
explicit raw coordinate.  Existing raw envelope and selected-source ball
facts do not give either equality.  If no live `rho` can be instantiated,
retain this atom as a seed calibration only; do not promote to COV, charge,
tail, coarea, or posterior.
