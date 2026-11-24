# Profile-class two-term evidence: proof blueprint and status

Consider the **physical** map (F_g(s,y)=(yg(s),y(y-1))) with standard
two-dimensional Gaussian prior. Let (g) be (C^3), periodic with period
(P>0), and have finitely many simple roots (R\subset[0,P)), all roots
being (r+nP). The profile structure in `P1PeriodicCleanFibreClass.lean`
contains precisely these F-side data. Periodicity and (C^3) imply bounded
derivatives through order three. Write (E_g(\varepsilon)) for the complete
physical evidence. The proposed class theorem is

\[
 E_g(\varepsilon)=L_g\varepsilon+A_g\varepsilon^2+o(\varepsilon^2),
 \qquad
 L_g={1\over\sqrt{2\pi}}\int_{\mathbb R}
 {e^{-s^2/2}\over\sqrt{1+g(s)^2}}\,ds,
 \qquad
 A_g=\sum_{r\in R}\sum_{n\in\mathbb Z}
 {e^{-((r+nP)^2+1)/2}\over |g'(r)|}.
\]

The coefficients are strictly positive and finite. In particular, the cubic
profile (g(s)=\sin(\pi s)+\sin^3(\pi s)) has the same root slopes and hence
the same (A_g) as sine, while its sheet coefficient (L_g) differs. This
separates profile-sensitive codimension-one mass from derivative-sensitive
codimension-two mass.

## Geometry already formalized

`N2ProfileClassFGeometry20260927.lean` proves from the profile's derivative
lower bound and `C^3` differentiability that each root has a local coercivity
radius. A finite-root induction gives one radius and slope for every root
representative. Integer-period propagation gives the **same** radius and
slope at all countably many translated physical roots. Combining the exact
energy identity with this F-side estimate gives a uniform two-normal lower
bound in every literal isolated cell, then a common Gaussian envelope for
the rescaled likelihood in all those cells. The same module also proves a
profile-independent, integrable Gaussian majorant for the actual rescaled
sheet kernel and dominated convergence for its integral, uniformly across
the profile class. These are proved Lean statements,
without an assumed atlas or local-coercivity field.

## Remaining class-level proof

1. Choose disjoint horizontal root windows of the uniform radius and a
   symmetric sheet strip (|y|<a). Compactness of one period and the complete
   root catalogue give a positive lower bound for (|g(s)|) outside the root
   windows. This is a residual gap **derived from (g)**; it controls the
   complement when (y) is close to one. The universal factor (y(y-1))
   controls the rest of the complement. Thus cemetery evidence is
   (O(e^{-c/\varepsilon^2})).
2. On the sheet set (y=\varepsilon t). Use the exact energy
   (\varepsilon^2t^2[g(s)^2+(\varepsilon t-1)^2]). The leading normal
   integral yields (L_g). Its DCT is now formalized for the actual
   rescaled kernel; the physical change of variables and closed-form normal
   integral remain to be connected. The derivative of the rescaled integrand
   at zero is odd in (t); a uniform integrable second-derivative envelope
   on the symmetric strip yields a remainder (o(\varepsilon^2)) in unscaled mass.
   Bounding the derivatives of (g) is not needed for this sheet step;
   periodicity bounds (g) itself.
3. In each isolated cell use (s=r+nP+\varepsilon u),
   (y=1+\varepsilon v). The exact normal energy and (g'(r)\ne0) give the
   limiting kernel
   (e^{-((r+nP)^2+1)/2}e^{-(g'(r)^2u^2+v^2)/2}). The newly proved uniform
   F-side coercivity supplies a common Gaussian envelope in ((u,v)).
   On fixed-width physical cells the Gaussian prior is bounded by a
   summable lattice majorant in (n); dominated convergence commutes the
   cell limit with the countable sum. This yields (A_g).

   **Current implementation target.** Index physical cells by
   `(r : profile.roots, n : ℤ)` and choose a common half-width below both
   the derived coercivity radius and half the minimum distance between
   distinct physical roots. Define the rescaled residual via
   `u * dslope g a (a + εu)`, where `a = r+nP`; `sub_smul_dslope` proves this
   equals `g(a+εu)/ε` without a removable singularity. Its limit is
   `g'(a)u = g'(r)u`. The prior on a fixed physical box is bounded by a
   lattice envelope of the form `exp(C - a²/4)`; the normal likelihood is
   bounded by the already proved uniform two-normal Gaussian. Product
   integration gives a finite per-cell majorant, and the integer Gaussian
   series is summable by linear escape of `a` plus finite `R`. The local
   coefficient is then exactly `exp(-(a²+1)/2)/|g'(r)|` after normalization.
   The class-level isolated branch is now Lean-certified in
   `N2ProfileClassIsolatedSeries20260927.lean`: `exists_physicalRootUnion_secondOrder_limit`
   derives a common disjoint physical radius, exact per-cell Jacobian,
   derivative-sensitive local coefficient, a uniform summable Gaussian
   lattice envelope, and the countable limit. Its coefficient is the stated
   (A_g), with (r+nP) and (|g'(r)|) explicit. This is a result about the
   isolated **physical box union**, not the complete evidence. The exact
   same-radius bridge to the full-evidence consumer is proved in
   `N2ProfileClassFullEvidenceFromGeometry20260927.lean`; it reconciles the
   producer's normalized density with the consumer's normalization and
   identifies the two countable union indexings literally.
4. Establish the exact set-integral partition of the actual evidence into
   sheet, isolated union, and cemetery. Then combine the three expansions.
   Finally divide isolated mass by total evidence to obtain posterior rare
   branch probability (\Pi_\varepsilon(I)/\varepsilon\to A_g/L_g).

The complete four-step assembly above remains a **proposed proof**, not yet a
Lean-certified profile-class two-term theorem. The isolated-union second-order
step is proved; the sheet second-order cancellation and matching cemetery
comparison remain open. Existing sine and cubic-perturbed-sine full-evidence
theorems are model instances and do not by themselves certify this class
statement. In particular, the physical cell allocation here must not be
identified with the separate canonical near-level selected allocation.
