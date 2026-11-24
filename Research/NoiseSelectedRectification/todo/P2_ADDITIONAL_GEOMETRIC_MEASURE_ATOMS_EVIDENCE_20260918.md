# Additional P2 geometric/measure atoms (2026-09-18)

Six independently replayed modules are now registered because their printed
declarations have no `sorryAx`:

* `P2NSRSBaseJointVolume.lean`: reciprocal normal-Gram calibration and
  positivity of the base joint-slice volume under its explicit hypotheses;
* `P2NSRSEuclideanChartTransition.lean`: source/physical membership and
  inverse identities for Euclidean rank-selected chart transitions;
* `P2NSRSInverseDensityFloor.lean`: a positive-radius local inverse-density
  lower bound;
* `P2NSRSLocalEvidenceLower.lean`: local and full-evidence lower bounds with
  the explicit noise power;
* `P2PosteriorProbabilityWrapper.lean`: packaging an explicitly normalized
  family as probability measures and transporting bounded-Lipschitz limits;
* `P2TopologicalMeasureComparison.lean`: local measure comparison and its
  limiting equality statement.

These are conditional/local infrastructure results. They do not prove the
global NSR-S allocation, physical image realization, or G2-1/G2-2 parent
gates; those statuses remain `in_progress`.
