# R7 physical source-bind bridge (2026-09-23)

Status: **passed, finite normal-window raw-law identification**.

`R7PhysicalSourceBindBridge20260923.lean` provides the exact missing entry
from the literal physical raw measure to the source bind law used by the
unconditional two-dimensional skew COV.  For every Borel normal window `J`, it
proves

```lean
r7_source_bind_eq_raw_restrict
```

which identifies

```text
(base standard-Gaussian x measure)
  bind (x ↦ map (y ↦ (x,y)) (literal fibre source restricted to u ∈ J))
```

with the restriction of `scalarPhysicalRawMeasure L beta` to the literal set

```text
{(x,y) | r7NormalScale L beta x y ∈ J}.
```

The proof is an ENNReal equality of measures: it first identifies the tagged
bind with a `Measure.compProd`, applies `Measure.compProd_withDensity`, and
then combines the base Gaussian density, literal fibre density, and window
indicator pointwise.  It is therefore a bridge to the actual named physical
raw law, rather than an abstract conditional-law interface.

This does **not** identify the target bind law with a square/sign posterior,
remove the finite normal window, normalize the target, or establish TV.

Verification: the focused source check passed. The module is registered in
`lakefile.lean` and imported by `scripts/NSRTrustedBoundary.lean`.

The same module now composes that identification with the already verified
unconditional skew-bind theorem:

```lean
map_r7_raw_restrict_normal_skew_eq_target_bind
```

This is the finite-window literal-raw-measure COV entry point.  Its target is
still the explicitly named rescaled normal-coordinate bind law; target
square/sign identification remains separate.

Full replay after registration: `lake build FlowAArchitectureProofs` passed
at 9,678 jobs; `NSRTrustedBoundary` checked 13,417 VPSP declarations; the
source trust check passed; coverage found 531 cited / 1,028 local / 0 missing
/ 0 uncovered. Snapshot
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260923_physical_source_bind.json` has SHA-256
`5406c3098da51211c593c25949a36cbed2eda286202a336220422079a1cbf38e`.
