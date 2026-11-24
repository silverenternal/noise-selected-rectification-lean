# P2 Gaussian-tail and weak-topology atoms (2026-09-18)

The following six modules independently compile without `sorryAx` and are now
registered:

* `P2LinearNormalGaussianMass.lean`: exact linear-normal Gaussian integrals
  and integrability;
* `P2NSRSInverseCellProjectedGaussian.lean`: projected-coordinate and residual
  Gaussian comparison bounds;
* `P2NSRSMovingAmbientWeight.lean`: a conditional rescaled normal-likelihood
  integral limit with ambient weight;
* `P2RectangleGaussianLower.lean`: Gaussian lower bounds on noise rectangles;
* `P2SublevelEvidencePowerLaw.lean`: sublevel/evidence power-law bounds with
  exponential remainder;
* `P2BoundedLipschitzWeakTopology.lean`: probability-measure normalization and
  bounded-Lipschitz convergence equivalences.

These are explicit local or conditional estimates. They do not imply the
global NSR-S allocation, posterior reassembly, or G2/G3 parent gates; those
remain `in_progress`.
