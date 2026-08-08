# P0 — selected controlled noncompact class

Status: **completed class-selection and witness-embedding milestone; the
profile-uniform posterior-law theorem is not yet claimed.**  This document replaces the rejected phrase “an admissible
countably clean fibre” by one falsifiable class that contains the completed
periodic witness but does not smuggle an atlas or an evidence estimate into
its hypotheses.

## The class

Let `g : R -> R` be `C^3`, `P`-periodic for `P > 0`, and have a finite,
non-empty collection `R ⊂ [0,P)` of roots such that

\[
 g(x)=0 \Longleftrightarrow x=r+nP\quad(r\in R,\ n\in\mathbb Z),
 \qquad |g'(x)|\geq \gamma>0\quad\text{at every root}.
\]

Define

\[
 F_g(x,y)=\bigl(y g(x),\;y(y-1)\bigr).
\]

`P1PeriodicCleanFibreClass.lean` records these as direct data about `g` and
proves the exact fibre identity

\[
 F_g^{-1}(0)=\{(x,0):x\in\mathbb R\}
 \;\cup\;\{(r+nP,1):r\in R,n\in\mathbb Z\}.
\]

Thus the class has one noncompact rank-one sheet and a countably infinite
rank-two family.  It is not compact, not finite-stratified, and not an
abstract certificate for a pre-existing collection of charts.

The completed witness `g(x)=sin(pi*x)` is now a Lean-checked member with
`P=2` and root representatives `{0,1}` in
`P1PeriodicCleanFibreSinWitness.lean`.  Its catalogue, periodicity, `C3`
regularity and uniform derivative lower bound are proved there, together with
exact equality of its family forward map and the existing posterior witness.

## Exact target theorem

For the standard Gaussian prior and likelihood proportional to
`exp(-|F_g(x,y)|^2/(2 eps^2))`, prove, for every bounded Lipschitz `phi`,

\[
 \int\phi\,d\mu_\varepsilon\ \longrightarrow\
 \frac{\int_\mathbb R \phi(x,0)e^{-x^2/2}
       (1+g(x)^2)^{-1/2}\,dx}
      {\int_\mathbb R e^{-x^2/2}(1+g(x)^2)^{-1/2}\,dx}.
\]

Equivalently, the normalized ambient posterior converges in bounded-Lipschitz
topology to the displayed probability measure on the sheet; the total mass
of the isolated rank-two family is `O(eps)`.  The unnormalized evidence is
required to have the same coefficient before normalization.  The theorem is
for this named class, not for all clean fibres.

## What must be derived (not assumed)

Periodicity plus the finite root catalogue must be used to derive all of:

1. uniform separation of distinct roots and a uniform local lower bound
   `|g(x)| >= c dist(x, Z_g)` near them;
2. a positive residual gap away from a fixed neighbourhood of `Z_g` in each
   period cell;
3. literal disjoint root cells, sheet tube, and their Gaussian-weighted
   `N -> infinity` tail; and
4. the tube-complement bound relative to the sheet evidence floor.

These are P1--P2 obligations.  They are intentionally absent from
`PeriodicSimpleRootProfile`; treating any of them as a field would turn the
class back into a certified-atlas interface.

## Boundary and sharpness screen

The profile excludes disappearing simple-root scales, unbounded periods, and
uncontrolled root density.  P3 must align the existing escaping-posterior
construction with one of these *named* failures (most plausibly loss of a
Gaussian-weighted countable-cell bound), while retaining local smoothness.
Until that alignment is proved it is not a sharpness theorem for this class.

This also distinguishes the target from Ievlev's compact finite-stratum
framework: compactness, finite adapted normal cells, and exterior separation
are supplied there; here noncompact countable geometry and its tail must be
constructed from periodic structure.  The distinction is a research target,
not a novelty conclusion.

## P0 disposition

P0 is complete: the direct profile interface, exact fibre algebra, uniform
sheet normal-energy bound, isolated normal-energy identity and sinusoidal
witness embedding are Lean-checked.  Uniform root-separation/gap and the
countable Gaussian tail are deliberately P1, not hidden P0 assumptions.
