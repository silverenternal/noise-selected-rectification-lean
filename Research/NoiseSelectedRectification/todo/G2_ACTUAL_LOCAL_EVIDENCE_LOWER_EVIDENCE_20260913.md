# Actual rank-order local and full evidence floors

P2NSRSLocalEvidenceLower.lean completes a geometry-derived lower estimate.
At any owned clean stratum point x and Gaussian-compatible prior, it derives
r>0, c>0, epsilon0>0 such that the actual likelihood integral over
Xi(closedBall(p0,r)) is at least c epsilon^(data.normalRank x) for
0<epsilon≤epsilon0. No chart, evidence floor, cell-mass limit or Jacobian
lower bound is added as a hypothesis.

The same radius satisfies actual COV, the inverse residual upper bound and
the live density floor. A normal/tangent rectangle of radius r/2 lies in the
Euclidean target ball. Its positive Haar/Gaussian lower estimate transfers
by integrable nonnegative set-integral comparison, followed by the exact
same Xi/e/C/mu COV identity. Both sides of every comparison are proved
integrable; no totalized-integral shortcut is used.

With a probability prior, setIntegral_le_integral transfers this floor to
the full actual evidence. Finally, on a nonempty literal fibre, well-ordering
of natural derivative ranks derives an attained minimum rank q and the
full-evidence lower bound c epsilon^q. This does not assume a minimum point.
The exponent is the actual derivative rank, not an unproved identification
with arbitrary supplied stratum-dimension labels.

The three endpoints are:
- exists_actualCell_mass_ge_noise_pow_rank
- exists_fullEvidence_ge_noise_pow_rank
- exists_minimumRank_fullEvidence_floor

Focused repository-root command:
```text
lake env lean Research/NoiseSelectedRectification/P2NSRSLocalEvidenceLower.lean -o .lake/build/lib/lean/Research/NoiseSelectedRectification/P2NSRSLocalEvidenceLower.olean
```
Exit 0, no warnings, all three printed axiom lists only propext,
Classical.choice and Quot.sound. Saved output:
`todo/G2_ACTUAL_LOCAL_EVIDENCE_LOWER_CHECK_20260913.log`.

Independent read-only semantic review by the rectangle/DCT agent confirmed
the common radius, Euclidean rectangle containment, exact eRaw=ofLp∘e
measure transport, both integrability obligations and genuine COV identity.
The final full-evidence transfer uses actual probability-prior likelihood
integrability and nonnegativity; the minimum-rank selection is Nat.find on
ranks attained by points of literal strata.

This closes the existence of a positive lower asymptotic order. It does not
prove the matching full evidence upper bound, exact Hausdorff coefficient,
countable physical G_q tail, or full posterior convergence. Those remain
separate mathematical gates.
