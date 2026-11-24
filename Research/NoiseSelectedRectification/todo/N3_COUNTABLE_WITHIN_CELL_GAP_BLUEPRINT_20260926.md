# Countable within-cell chart gaps: proof blueprint (2026-09-26)

The literal N2 promoted cells are disjoint, but a per-cell bound by the same
Gaussian exponential cannot be summed over infinitely many omitted cells.
Instead form the union of the **exact within-cell** omissions

`⋃ n ∉ head, nearLevelCanonicalAllocatedCell n \ image n`.

Assume every `image n` is measurable and the residual energy is at least a
common `delta` on each omitted within-cell set. The union is measurable and
inherits the same pointwise energy bound. The existing probability-prior
energy-gap integral theorem then bounds the likelihood over the entire union
by **one** `exp(-delta/(2 ε²))`, with no countable multiplicity factor.

Predecessors: `P2NSRSNearLevelPhysicalAllocation` for literal cells and their
measurability; `P1EnergyGapPosteriorTail` for the actual Gaussian gap bound.
This is an aggregation consumer only. Its F-side producer is the common
within-cell energy lower bound; the previous affine full-space-complement
obstruction neither proves nor disproves that narrower premise. If a
within-cell zero-fibre point is found outside its chart image, this route is
retired for that allocation rather than labelled a physical transport proof.
