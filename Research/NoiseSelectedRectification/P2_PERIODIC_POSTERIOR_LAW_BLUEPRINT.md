# P2: periodic simple-root posterior-law derivation notes

> **Status: completed as a human analytic proof.**
> `P2_PERIODIC_PROFILE_BL_PROOF.md` is the authoritative theorem statement
> and closure. This file remains the derivation-oriented companion.

## Scope and statement boundary

Let `profile : PeriodicSimpleRootProfile`, let
\(F_g(x,y)=(y g(x),y(y-1))\), and let the finite-noise *unnormalised*
posterior density be

\[
 p_\varepsilon(x,y)=\rho(x,y)
 \exp\{-|F_g(x,y)|^2/(2\varepsilon^2)\},\qquad \varepsilon>0,
\]

where \(\rho\) is the fixed standard Gaussian density. This document records
the derivation of the general statement. It does not promote the existing
sine-witness theorem to the whole profile class: the completion uses the P1
profile geometry and literal physical cells.

P1 supplies literal disjoint cells, a uniform simple-root coercivity
constant, and the stated Gaussian tail estimate; consequently the probability laws
\(\mu_\varepsilon=p_\varepsilon/Z_\varepsilon\,dx\,dy\) converge in the
bounded-Lipschitz sense to the measure on \(y=0\) with first-coordinate
density

\[
 q_g(s)=\frac{e^{-s^2/2}/\sqrt{1+g(s)^2}}
 {\int_{\mathbb R}e^{-r^2/2}/\sqrt{1+g(r)^2}\,dr}.
\]

The constant from \(\rho\) cancels.  The square-root factor is the normal
Gaussian integral; it is not an optional score or an assumed coarea weight.

## Exact sheet rescaling and dominated convergence

Fix the physical sheet strip \(|y|\leq 1/2\), set \(y=\varepsilon u\), and
retain the Jacobian \(dy=\varepsilon\,du\).  The exact identity from the
profile energy is

\[
 |F_g(s,\varepsilon u)|^2=
 \varepsilon^2u^2\{g(s)^2+(\varepsilon u-1)^2\}.
\]

Thus the rescaled sheet kernel (with the strip indicator) is

\[
 L_\varepsilon(s,u)=\rho(s,\varepsilon u)
 \exp\{-\tfrac12u^2[g(s)^2+(\varepsilon u-1)^2]\},
\]

and it converges pointwise to

\[
 L_0(s,u)=\rho(s,0)\exp\{-\tfrac12u^2[1+g(s)^2]\}.
\]

On the sheet window, \(|\varepsilon u|\leq1/2\), so
\((\varepsilon u-1)^2\geq1/4\).  Since the Gaussian prior is bounded above
by a fixed multiple of \(e^{-s^2/2}\),

\[
 0\le L_\varepsilon(s,u)\le C e^{-s^2/2}e^{-u^2/8}.
\]

This is integrable on \(\mathbb R^2\), so DCT gives both the evidence limit
\(\varepsilon^{-1}Z_\varepsilon^{\rm sheet}\to A_g=\int L_0>0\) and, for
every bounded continuous \(\varphi\), the observable limit with
\(\varphi(s,\varepsilon u)L_\varepsilon\).  The second use is essential:
the observable depends on \(\varepsilon\), so a fixed-map continuous
mapping theorem is not enough.

Integrating in \(u\) yields exactly
\(\sqrt{2\pi}/\sqrt{1+g(s)^2}\), which gives the displayed \(q_g\).

## Literal complement and scale ledger

P1's physical allocation must prove, rather than assume:

1. every isolated root cell has two normal directions and unnormalised mass
   at most \(C_{r,n}\varepsilon^2\);
2. the Gaussian prior and periodic root geometry yield
   \(\sum_{r,n}C_{r,n}<\infty\);
3. the remaining physical complement is \(o(\varepsilon)\).

Consequently isolated cells contribute \(O(\varepsilon^2)\) unnormalised,
whereas the sheet contributes \(A_g\varepsilon+o(\varepsilon)\).  After
normalisation their total mass is \(O(\varepsilon)\).  This distinction is
mandatory: under the present unnormalised-likelihood convention, calling the
isolated evidence \(O(\varepsilon)\) would be a scale error.

For a bounded continuous \(\varphi\), split its numerator over sheet and
literal complement, divide numerator and denominator by \(\varepsilon\),
and use the rescaling identity proved in
`P2PeriodicPosteriorNormalization.lean`.  The sheet DCT and the complement
estimate then give the quotient limit because \(A_g>0\).

## Bounded-Lipschitz conclusion and completed proof chain

For every test with \(\|\varphi\|_\infty\le1\) and Lipschitz constant at
most one, the preceding result applies because bounded-Lipschitz tests are
bounded continuous.  Rewriting the normalized density as a `withDensity`
probability measure identifies the test integral with \(\int\varphi\,d\mu_\varepsilon\).
This is precisely the project's `BoundedLipschitzConverges` definition, so no
unproved uniform rate over tests is needed.

The analytic P1-to-P2 bridge used by the completed proof is:

- derive a uniform root separation, root-free compact-period gap, and
  local coercivity from the finite periodic catalogue;
- construct the literal countable cells and prove their summable Gaussian
  tail budget;
- prove the residual physical complement is \(o(\varepsilon)\), not merely
  a statement for tagged cells;
- instantiate the DCT/COV argument for arbitrary `profile.g` and package the
  resulting `withDensity` laws.

The completed sine modules
`P1PeriodicMixedCodimensionRescaledSheet.lean`,
`P1PeriodicMixedCodimensionFullRescaledLaw.lean`, and
`P1PeriodicMixedCodimensionAmbientLaw.lean` certify this exact sequence only
for \(g(s)=\sin(\pi s)\). They remain a regression template; the general
closure is in `P2_PERIODIC_PROFILE_BL_PROOF.md`, with its actual
density/COV/DCT portions checked in `P2PeriodicProfileSheetLaw.lean`.
