# G3 fixed-noise bounded-observable continuity atom

At fixed noise, `P3FiniteNoiseProbabilityCurve` establishes weak continuity
against continuous bounded tests. Many finite-noise observables used in a
flow calculation are only measurable. This atom asks for the stronger, local
statement that every bounded, strongly measurable real observable has a
continuous normalized expectation, under the same pointwise-in-time energy
continuity used for the probability curve.

The proof must derive both numerator continuity and denominator positivity:

1. bound the likelihood by one from nonnegative energy;
2. dominate `phi * likelihood` by the supplied uniform bound on `phi`;
3. apply dominated continuity to the numerator and existing compact-time
   module's evidence continuity to the denominator;
4. divide only by the derived positive evidence.

The scope is fixed prior and fixed noise. It supplies no uniformity as noise
tends to zero, no compact-time equicontinuity in a varying observable class,
and no weak PDE or limiting curve.
