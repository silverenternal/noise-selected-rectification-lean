# N3 affine cylinder ratio caller (2026-09-26)

## Verified artifact

`P2N3AffineCylinderRatioCaller20260926.lean` compiles with

```text
lake env lean Research/NoiseSelectedRectification/P2N3AffineCylinderRatioCaller20260926.lean
```

The theorem
`tendsto_affine_cylinder_selected_ratio_of_remainder` specializes the
kernel-checked `tendsto_setIntegral_ratio_of_subset` bridge to the literal
affine fixed-centre cylinder.  It proves the selected physical ratio limit
from measurable inclusion, integrability, full-set rescaled numerator and
denominator limits, zero rescaled complement limits, eventual nonzero scale,
and a nonzero denominator limit.

## Boundary / failed promotion

The theorem is intentionally conditional.  The existing N1 exhaustion result
has parameter `R → ∞` and proves only normalized probability of the literal
cylinder tends to one.  It does not produce the small-noise (`ε → 0`)
rescaled real set-integral limits required by this caller.  It also does not
identify a promoted allocation image with the cylinder, nor provide the
complement integrability/remainder estimates.  Therefore this artifact does
not close `N3_FIXED_CELL_PHYSICAL_CALLER`; those obligations remain blocked.

The unused nonnegative-radius premise is retained to make the intended affine
cylinder domain explicit; no claim is made that radius exhaustion supplies
the small-noise hypotheses.

## Verification

The module is registered in `lakefile.lean` and imported by
`scripts/NSRTrustedBoundary.lean`.  No `sorry` or new axiom is introduced by
the caller; its printed dependency boundary is the existing classical/propext
boundary of the imported bridge.
