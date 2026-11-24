# Closing the periodic simple-root profile-class two-term theorem

The isolated producer `N2ProfileClassIsolatedSeries20260927` supplies one
radius `rho>0`, `rho<1/4`, and the actual Gaussian-normalized likelihood
mass of the **union** of all root boxes divided by `ε²` converging to
`A_g=∑'_{(r,n)} exp(-(a_{r,n}²+1)/2)/|g'(a_{r,n})|`.

The new bridge checks that `rootBoxFamily profile rho (r,n)` is literally
`profileClassRootBox profile rho r n`, including the same radius, and that
the producer's `profilePhysicalDensity` is the Gaussian normalizing
constant times the consumer's `profileClassDensity`. Thus the producer
limit is exactly the consumer's pending `hroot`, with no atlas switch.
The conditional full-evidence theorem then gives
`(E_g(ε)-L_g ε-A_g ε²)/ε²→0` for **every** profile in the class.

For strict positivity, `sheetLimit` is continuous and positive at the
origin, so its integrable nonnegative plane integral is positive. Every
isolated coefficient is positive because simple roots have nonzero
derivative. A uniform derivative lower bound and Gaussian lattice
summability make their series summable; the nonempty root catalogue gives
one positive summand, hence `A_g>0`.

This theorem concerns the explicit physical sheet/root-box allocation.
It does not identify canonical near-level selected cells or establish
historical priority.

## Checked outcome

`N2ProfileClassTwoTermPositivity20260927.lean` consumes the independent
same-physical-union bridge and proves, for every
`PeriodicSimpleRootProfile`, both `L_g>0`, `A_g>0`, and the true full-evidence
two-term remainder limit without extra hypotheses. Focused build passed
(8817 jobs); the transitive trusted boundary checked 20206 VPSP declarations
and all new theorem axioms are standard only.
