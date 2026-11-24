# N1 affine C1 live normalized measure-COV composition semantic audit (2026-09-24)

## Same witness

The proof destructs `exists_halfRadius_compactSandwich Q` once.  Every later
producer is instantiated with the resulting `Q'`; coordinate integrability
uses the `S` returned with that same `Q'`.  No proof identifies two separately
chosen refinements.

## Literal objects

- physical cell: `Q'.P.cell`;
- selected map: `affineAlignedPhysicalToSelectedProduct Q'.P`;
- selected cell: `affineAlignedSelectedProductCell Q'.P`;
- corrected physical measure and live selected measure: the exact definitions
  consumed by the final closure;
- centre and child index: inherited through `Q'.P.R = Q.P.R`;
- normalization: `affineNormalizeMeasure` on both exact measures.

The selected-map measurability proof rewrites the chart to its definitionally
equal global rank-selected coordinate and uses its proved global C1
regularity.  It does not substitute a different coordinate map.

## Claim boundary

The theorem removes the displayed analytic and measurability premises from
the final local closure for `epsilon > 0`.  It returns an existential refined
cell and does not promote the identity to the parent cell or a global
countable assembly.  It does not call the normalized measure a probability
measure; that requires a separate positive finite common-mass theorem.

Verification status: focused/registered target build passed with standard
axioms only; trusted-boundary replay is recorded separately.
