# G1-2 affine explicit-tube replacement blueprint (2026-09-24)

## Literal objects

- chart at `q`: `affineExplicitGlobalChart q`;
- chart source: its literal `OpenPartialHomeomorph.source`, proved equal to `univ`;
- physical region: `affineExplicitPhysicalTube 1`, the literal union of unit
  ambient balls centred on the affine zero stratum;
- child `0`: that physical region; all other children: `empty`;
- zero-slice child: the intersection of the same child with the literal
  `affineSheetNSRSSkeleton.zeroFibre`;
- charge: `intrinsicMeasure` of that literal zero-slice child.

These objects form a parallel affine API.  No equality with
`canonicalPhysicalRegion`, `nearLevelCanonicalAllocatedCell`, or canonical
`sliceCharge` is asserted.

## Proof atoms

1. Prove the explicit tube is open and hence Borel.
2. Prove the literal affine zero fibre is contained in the unit tube.
3. Prove the one-child family is measurable, disjoint, and covers exactly the
   explicit tube.
4. Package the actual global chart, source equality, tube, child family, and
   unconditional near-level coverage in one typed certificate.
5. Prove the explicit zero-slice charge agrees termwise with the already
   checked one-cell explicit-global charge.  Reuse its finite total budget.
6. Adapt a real downstream consumer to the new region: exact evidence
   reassembly into the explicit child plus its literal complement, and the
   Gaussian complement bound obtained from the explicit nonescape theorem.

## Semantic stop rule

Failure of an old canonical consumer to accept this certificate is not fixed
by rewriting the explicit tube to the chosen strict-IFT region.  Such a
consumer must either be parameterized over this parallel API or retain the
old `HasCanonicalNearLevelNonescape` premise.

