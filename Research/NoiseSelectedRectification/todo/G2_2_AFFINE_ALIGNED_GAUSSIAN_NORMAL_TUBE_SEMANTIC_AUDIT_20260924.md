# Affine aligned Gaussian normal-tube semantic audit (2026-09-24)

Status: `passed_scoped`; promotable after registry replay.

The theorem performs one typed composition.  Its COV producer and normal-tube
consumer share the same `P`, `P.cell`, anchored centre `P.R.A...center 0`,
derivative-selected equivalence, canonical coordinate subcell, product
Lebesgue measure, physical weight, and live inverse-COV density.  The
consumer also uses the area certificate stored in that same `P`, with indices
`i = 0` and `k = 0`.

No selected/global, live/raw, or canonical/explicit object replacement occurs.
In particular, neither `affineRawFrozenSeed` nor the explicit-global cell is
present.  The result does not prove its local inverse regularity,
integrability, cylinder, envelope, normal bound, or base-weight premises and
does not imply a posterior-tail or general G2 theorem.

Focused replay passed.  `#print axioms` reports only `propext`,
`Classical.choice`, and `Quot.sound`; the file contains no `sorry` or `admit`.
