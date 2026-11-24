# Cross-pivot constant-rank normal Gram continuity

For a continuous operator family A_t : E →L[R] F on finite-dimensional
inner-product spaces, fix a base a and the actual normal space N_a. Define
C_t : N_a → E by A_t.adjoint composed with the base normal restriction B_a.
This is a fixed-domain continuous family and its range is contained in N_t.
At the base, C_a is injective because ker(A_a* A_a)=ker(A_a) and B_a is
injective. Continuity of normDet(C_t), represented by a Gram determinant
square root, makes it nonzero on an actual neighborhood.

On a constant-rank locus, dim N_t=dim N_a; injectivity of C_t and its range
inclusion then give range C_t=N_t. Mathlib LinearMap.normDet_comp yields
liveGram(A_t)=normDet(A_t ∘ C_t)/normDet(C_t). Both numerator and denominator
are continuous fixed-domain quantities; the latter is nonzero near a.
This proves relative continuity at each base, across canonical pivot changes.

Instantiate A=DF for C1 f and then the NSR-S data.normalGram field using
clean compatibility. No continuous normal frame, kernel equality, or live
Gram continuity is a premise. Rank changes and nonlinear coarea remain
outside scope. Validate all exported declarations with focused Lean and
#print axioms before registering a successful result.
