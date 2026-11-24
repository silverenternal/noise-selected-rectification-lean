# Actual linear product transport plus normal-only rescaling

For a continuous linear equivalence e:E≃A×T between finite-dimensional real
inner-product spaces, define its actual Haar push-forward scalar h. Prove
h>0 and map(e,volume_E)=h*(volume_A×volume_T). Then derive for any target C
and real integrand f the exact identity

 integral_(e^-1 C) f(e w) / epsilon^dim A
 = h * integral indicator_(P_epsilon^-1 C) (f∘P_epsilon).

The source domain remains the true preimage of the same C. The tangent
variable is not scaled, and the normal-only power is inherited from the
already checked P2NormalOnlyAffineRescaling theorem. No guessed determinant,
unit factor or independent choice of measure is permitted.

The invertible measure transport works for Lean's total integral; actual
cell/DCT applications must separately establish integrability. This is the
exact change-of-variables interface joining actual ambient COV to the full
normal-times-tangent rescaled integral, not a limit hypothesis.
