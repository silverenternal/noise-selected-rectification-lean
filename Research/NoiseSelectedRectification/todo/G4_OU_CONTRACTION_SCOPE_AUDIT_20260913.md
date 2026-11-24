# G4 OU contraction scope audit

Replay command:
`lake env lean Research/NoiseSelectedRectification/OUContractionFirstOrder.lean -o /tmp/OUContractionFirstOrder.olean`

Exit status 0. The three declarations (`retainedScaleSecant_eq`,
`retainedScaleSecant_tendsto`, `contractedCentreRefreshSecant_tendsto`) use
only `propext`, `Classical.choice`, and `Quot.sound`.

They establish first-order secants for the explicit finite-dimensional OU
contraction when `0<c<1`. They do not establish posterior-law convergence,
state-space vector-field selection, or the zero-refresh weak PDE quotient;
therefore they remain supporting evidence for blocked G4-1.
