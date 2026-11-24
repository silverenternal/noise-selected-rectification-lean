# N3 literal cell local COV comparison (2026-09-26)

`P2N3LiteralCellLocalCOVComparison20260926.lean` is a kernel-checked
comparison for the actual `nearLevelCanonicalAllocatedCell`, actual residual
Gaussian likelihood, Gaussian-compatible prior, and the derivative-derived
Euclidean inverse chart. For any admissible local coordinate cell `C`, it
bounds the likelihood on

`nearLevelCanonicalAllocatedCell n ∩ (Xi '' C)`

by the live-Jacobian COV integral on `e ⁻¹' C`. The proof uses the true
Gaussian likelihood integrability and nonnegativity, monotonicity on the
intersection, and the existing same-image local COV equality. Its trust print
contains only `propext`, `Classical.choice`, and `Quot.sound`; focused
`lake env lean Research/NoiseSelectedRectification/P2N3LiteralCellLocalCOVComparison20260926.lean`
passes.

This closes a **covered portion** of a literal promoted cell without assuming
that the whole cell is one inverse image. It does not yield an
`epsilon ^ rank` bound. The earliest missing typed producer for the whole-cell
raw likelihood inequality is a finite/countable family of inverse-coordinate
images covering the promoted cell up to likelihood-null mass, together with
an epsilon-uniform integrable majorant for their live-Jacobian normal
integrals. Existing zero-fibre area identities do not imply that coverage:
promoted cells contain off-fibre points. The Dirac posterior theorem in
`P2N3LiteralPosteriorPhysicalCellMassBridge20260926.lean` witnesses why an
off-fibre point cannot simply be omitted for arbitrary probability priors.

Status: local positive atom completed; whole-cell physical transport remains
blocked at the stated image-coverage and normal-majorant producers.
