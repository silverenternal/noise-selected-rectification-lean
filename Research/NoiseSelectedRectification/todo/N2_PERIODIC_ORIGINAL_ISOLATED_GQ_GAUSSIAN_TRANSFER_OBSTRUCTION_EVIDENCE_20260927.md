# Original isolated labels: root Gq and Gaussian-transfer obstruction

`N2PeriodicOriginalIsolatedGqGaussianTransferObstruction20260927.lean` proves that every **actual original canonical isolated-labelled selected index** has base exactly `pairToPlane (periodicIsolatedPoint k)`. It then instantiates the existing literal closed-grid intrinsic `G_q` root envelope at that actual base, obtaining the uniform bound

\[
G_q(r_k)\le (1+924^q+462^q+3234^q)/\pi.
\]

The file also proves a precise obstruction to the naive pointwise transfer from root Gaussian weight to physical source Gaussian: for every `C≥0`, some nonnegative `x` satisfies

\[
C e^{-(x+1)^2/2}<e^{-x^2/2}.
\]

Thus a radius bound permitting a fixed outward tangential displacement does not, by itself, give a root-to-source Gaussian comparison uniform over escaping roots. **This is not a counterexample on the actual disjointified selected cells**: the theorem does not show that those cells contain its test points. It isolates a missing geometric input, such as root-relative tangential displacement shrinking at the Gaussian scale, or a direct integrated chart comparison that retains residual-likelihood concentration.

The conditional `J` interface in `N2PeriodicOriginalSelectedMixedChargeBridge20260927.lean` therefore remains conditional. The uniform bound on `G_q(r_k)` is insufficient to identify the unweighted actual-chart image integral with the isolated physical likelihood integral, because the latter includes the escaping-root Gaussian prior and the former must transport it through the actual inverse Jacobian. No isolated actual-chart charge producer or full all-label `G_q` theorem is claimed here.

Focused validation: `lake env lean Research/NoiseSelectedRectification/N2PeriodicOriginalIsolatedGqGaussianTransferObstruction20260927.lean` passed. `#print axioms` for all three theorems contains only `propext`, `Classical.choice`, and `Quot.sound`; there is no project `sorry`.
