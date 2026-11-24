# G1-2 affine literal downstream budget: semantic audit (2026-09-24)

## Literal-object table

| Role | Object retained by the theorem |
| --- | --- |
| skeleton | `affineSheetNSRSSkeleton` |
| clean witness | `affineSheetNSRSSkeleton_hasCleanStratumCompatibility` |
| stratum dimension | `affineSheetStratumDim` |
| zero fibre | `affineSheetNSRSSkeleton.zeroFibre` |
| physical centre | caller's identical `qPhysical` |
| physical cell | `affineTangentGaussianPhysicalPairCell qPhysical R A hnonescape hne p` |
| cell index | identical `p : Nat × Nat` |
| physical measure | ambient `volume` |
| physical density | `affineExplicitFibrewisePhysicalWeight qPhysical` |
| tangent base | `affineJointImageTangentBase A hnonescape hne p` |
| tangent measure | real `volume` |
| tangent weight | `affineTangentGaussianEnvelope` |
| intrinsic density | the literal closed-grid `affineGqDensity qIntrinsic` |
| downstream API | `P2UniformCellIntegralBudget.Spec (Nat × Nat)` |

The local inequality is the already checked exact physical COV bound on the
same pair.  The total budget proof applies the pointwise inequality only
after the same-pair `actualZeroSlice` lift has been identified with the
horizontal point.  Pairwise cross-images then reassemble once into the
literal zero-fibre intrinsic measure.  No owner or child coefficient is
repeated.

## Noise-parameter boundary

`P2UniformCellIntegralBudget.Spec` accepts a real noise parameter, but
`affineExplicitFibrewisePhysicalWeight` is the noise-free translated-raw
weight.  Consequently `affineTranslatedRawPairMass` ignores its `epsilon`
argument.  This is a faithful embedding of this exact mass family into the
generic budget API, not a small-noise estimate.

In particular, the declaration proves none of the following identities:

- translated raw = `affineAlignedPhysicalWeight`;
- translated raw = selected inverse-COV product density;
- translated raw = a normalized posterior density;
- explicit pair cell = a generic canonical allocated cell.

Those boundaries prevent this scoped affine implication from closing generic
G1-2, physical posterior tail, G2, G3, or G4.

## Falsification result

If the intended G1-2 target is specifically a noise-scaled live posterior
budget, this module is not that producer: the inert noise parameter is a
machine-visible obstruction.  A later live theorem must retain the actual
noise-dependent density and prove its own same-cell comparison; it cannot
obtain the conclusion by rewriting this translated-raw `Spec`.

