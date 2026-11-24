# G1-2 affine explicit-tube replacement semantic audit (2026-09-24)

## Verdict

`passed_scoped` after focused Lean replay.

The new module supplies a parallel affine replacement API.  It does not prove
the old `HasCanonicalNearLevelNonescape` proposition and does not change the
meaning of any old canonical object.

## Literal-object audit

| Role | Literal object used | Equality/transport status |
|---|---|---|
| chart | `affineExplicitGlobalChart q` | source is definitionally/provably `univ` |
| physical region | `affineExplicitPhysicalTube 1` | membership is exactly `exists q, norm (affineExplicitGlobalChart q z) < 1`; never identified with `canonicalPhysicalRegion` or the full-plane explicit region |
| child family | child `0` is the same explicit tube; other children are `empty` | union is exactly the explicit tube |
| zero-slice child | explicit child intersected with `affineSheetNSRSSkeleton.zeroFibre` | index `0` equals the literal zero fibre; other indices equal `empty` |
| charge | `intrinsicMeasure` of the preceding zero-slice child | termwise equal to the registered explicit-global charge because their zero-slice sets, not their ambient regions, agree |
| tail region | complement of the same explicit tube | residual gap is rederived from the explicit tube nonescape theorem |
| evidence cells | the same explicit tube child family | full evidence is split into their sum plus the same literal complement |

## Boundary against the old API

The old canonical region is a union of sources selected by strict-IFT choice.
The explicit chart source is `univ`, while the new physical region is a union
of unit balls around the affine stratum.  Neither is definitionally the old
selected-source union.  Therefore this module exports
`AffineExplicitTubeCertificate` and adapts allocation/tail consumers directly;
it deliberately exports no coercion to `HasCanonicalNearLevelNonescape`.

The only reused charge theorem crosses an equality of the exact measured
zero-slice sets.  It does not infer an ambient-region equality or a canonical
child label.

## Scope

Proved:

- unconditional explicit affine near-level coverage at `1 / sqrt 2`;
- Borel one-child allocation of the explicit tube;
- literal zero-fibre coverage;
- finite total intrinsic zero-slice charge;
- exact residual-evidence reassembly through that allocation and complement;
- a probability-prior Gaussian complement bound with gap
  `(1 / sqrt 2)^2`.

Still separate:

- compatibility with consumers whose types literally require old canonical
  children or old `sliceCharge`;
- selected strict-IFT source naturality;
- local live-density/COV bounds on the new tube child;
- a normalized posterior conclusion, which still needs an evidence floor.
