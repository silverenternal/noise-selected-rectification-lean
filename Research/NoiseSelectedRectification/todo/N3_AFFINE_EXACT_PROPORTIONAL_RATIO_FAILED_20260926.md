# N3 affine exact proportional ratio attempt — failed (2026-09-26)

The temporary candidate `the retired affine proportional-ratio candidate` was
not promoted. Its attempted use of the generic remainder-ratio theorem leaves
the required remainder numerator/denominator limits at the wrong set (`S \ S`)
and cannot typecheck without introducing an invalid proof obligation. The
module was removed from `lakefile.lean`; no theorem from it is part of the
trusted boundary or project coverage.

This is a failed candidate, not evidence for an affine ratio theorem. The
already registered `P2N3AffineCylinderRatioCaller20260926` remains the valid
conditional affine ratio middleware.
