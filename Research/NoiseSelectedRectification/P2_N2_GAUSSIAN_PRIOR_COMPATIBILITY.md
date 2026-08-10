# N2 prior compatibility: the missing link from intrinsic $G_q$ to true posterior mass

## Why this is a real theorem hypothesis

The promoted allocation has an exact finite-noise decomposition under every
probability prior.  That fact stays valid without change.  The NSR-S
intrinsic budget, however, is a Hausdorff integral whose integrand contains
the ambient factor

\[
  w(x)=\exp\{-\lVert x\rVert^2/2\}.
\]

After normal-coordinate change of variables, this factor controls a physical
cell integral only when the actual ambient prior is Gaussian weighted (or is
proved to be dominated by such a density).  For an arbitrary probability
measure this implication is false: the measure may concentrate on a thin set
where a Hausdorff-to-Lebesgue calculation has no control.  Therefore N2 must
not claim that a finite $G_q$ budget alone bounds posterior cells for every
probability prior.

## Exact compatible-prior interface

`P2NSRSGaussianPriorCompatibility.lean` keeps this assumption outside
`NSRSFibreSkeleton`.  It takes an actual measure `mu` and a positive constant
`c` satisfying

\[
  \mu(dx)=c\,w(x)\,dx.
\]

It then proves, for every literal measurable allocation cell $A$,

\[
 \int_A L_\varepsilon(x)\,d\mu(x)
   =\int_A c\,w(x)L_\varepsilon(x)\,dx,
\]

and the identical formula with a bounded observable multiplying
$L_\varepsilon$.  These are measure-level withDensity identities, not
assumed “posterior weights”.  The concrete finite-dimensional model is now
closed in `P2NSRSGaussianDensityPrior.lean`: it takes
\(c=(2\pi)^{-d/2}\), proves the exact Gaussian integral in the ambient
Euclidean space, and supplies a genuine probability law.  Thus no
normalization constant remains an N2 hypothesis.

Independently of this Gaussian compatibility, the same Lean module proves
that the genuine evidence is strictly positive at every
$\varepsilon>0$ under **any** probability prior: the likelihood is a
strictly positive exponential and hence its integrable full-space integral is
positive.  This is finite-noise well-definedness, not the small-noise evidence
order needed for selection.

The same module now packages this normalized weight as the actual finite-noise
withDensity posterior measure and proves that it has total mass one for every
positive noise level. This does not assert a limit or choose a selected
component; it simply closes the finite-noise object that N3 will later show
converges.

## N1/N2 proof route (atomic, not a black-box coarea claim)

1. On one compact owned inverse-product cell, use the already formalized
   normal/tangent determinant cancellation.
2. Apply the fixed-slice area formula to the injective compact normal slice.
   This is the appropriate theorem: it is a fixed-level statement, unlike
   coarea which integrates over almost every target value.
3. Combine the prior identity above with the residual Taylor comparison and
   obtain one local bound by the literal closed-grid $G_q$ integrand.
4. Sum only after the existing canonical disjointification; its finite-head
   and compact-core lemmas supply the (N\)-then-\(\varepsilon\) order.
5. Reuse the same local inequality with `test = 1` and with every unit
   bounded-Lipschitz test.  This is what prevents separate evidence and
   numerator envelopes.

The source check is narrow and explicit: Simon's area formula is stated for a
locally Lipschitz map on a measurable subset, with an injective special case;
his coarea formula instead integrates across target values.  That distinction
is why the NSR-S proof uses fixed normal slices rather than asserting a
coarea formula at the distinguished residual value.

## Acceptance gate

The next N2 lemma must consume `GaussianPriorCompatibility` (or prove the
strictly more general density-domination version) and must output an actual
allocated-cell integral bound.  It may not add a `Summable` sequence, a
posterior-tail field, or an unproved “Gaussian prior” slogan.
