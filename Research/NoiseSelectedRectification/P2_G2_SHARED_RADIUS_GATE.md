# P2-G2 shared-radius gate: one literal allocation before normalization

## Why this gate is necessary

The already formalized profile estimates are deliberately independent:

- the selected sheet uses the strict strip `|y| < 1/2`;
- the rank-two root estimate supplies an existential tube radius
  `sigma = min(rho_density, rho_physical)`;
- the complement estimate supplies an existential exterior-gap radius.

Those facts are enough to show that each remainder is small against a full
evidence floor. They are **not** enough to decompose the full evidence or a
signed observable numerator: the two existential radii need not name the same
physical allocation. Treating them as equal would be an invalid exchange of
existentials.

## Exact common-radius construction

Unpack the one `UniformlySeparatedSimpleRootProfile.uniform_geometry` witness:

~~~
(separation, c, rho_phys, eta, root_separation,
 local_coercivity, exterior_gap).
~~~

Let `rho_density` be the window from the actual rank-two density majorant and
set `sigma = min(rho_density, rho_phys)`. The root-tube mass proof already
works at this `sigma`. The missing point is the complement: outside every
`sigma`-root tube, a point near `y = 1` has one of two source-space
certificates.

1. It is at distance at least `rho_phys` from every root, so the exterior gap
   gives `|g(x)| >= eta`.
2. It is within `rho_phys` of a root `r`, while remaining at distance at least
   `sigma` from every root because it is outside the literal tube. The same
   local coercivity witness gives `|g(x)| >= c * sigma`.

Thus `gamma = min(eta, c * sigma) > 0`, and the physical complement of the
*same* allocation obeys

~~~
|F_g(x,y)|^2 >= min(sigma^2/4, gamma^2/4).
~~~

This uses no root enumeration, no posterior-tail premise, and no artificial
cell weight.

## Formal tasks and acceptance

1. `P2ProfileSharedAllocation.lean` now derives the common-radius gap from
   the single F-side geometry witness and the density-majorant radius. **Closed.**
2. The same module now re-exports the countable root-union mass bound at that
   identical `sigma`; its complement energy lower bound is also at that same
   radius. **Closed at the mass/energy level.**
3. `P2ProfileFullPhysicalAssembly.lean` now proves the exact disjoint
   decomposition into strict sheet, countable root union, and complement.
   `P2ProfileSharedRemainders.lean` proves the two nonselected evidence
   remainders are `o(epsilon)`, and `P2ProfileFullEvidence.lean` derives the
   full-evidence first-order limit. **Closed for evidence.**
4. For bounded observables use `|test| <= M` to control signed remainders by
   the common nonnegative mass estimates.
5. Derive scaled full evidence/numerator limits, then quotient and
   bounded-Lipschitz convergence.

Promotion remains forbidden if any subsequent task introduces an existential
radius after this allocation has been fixed.
