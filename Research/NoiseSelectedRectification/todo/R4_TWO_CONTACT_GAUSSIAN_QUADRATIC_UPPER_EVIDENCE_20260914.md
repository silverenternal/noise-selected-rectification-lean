# Evidence: Gaussian weighted quadratic cutoff

The module `P2TwoContactGaussianQuadraticUpper.lean` records the concrete
standard-Gaussian density envelope and transports the already verified
unweighted quadratic cutoff estimate through that envelope.

The resulting theorem is
`gaussian_prior_zero_contact_cutoff_evidence_le`.  Its right hand side is an
explicit constant times `epsilon^(1/2)`.  Its scope remains the quadratic
cutoff `[-1/3,1/3]`; subsequent work must still establish the weighted quartic
lower bound and a valid three-region integral decomposition before asserting
selection.
