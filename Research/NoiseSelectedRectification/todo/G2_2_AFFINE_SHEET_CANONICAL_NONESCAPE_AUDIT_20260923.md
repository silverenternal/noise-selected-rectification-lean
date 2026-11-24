# G2-2 affine-sheet canonical-near-level nonescape audit (2026-09-23)

## Verdict

**blocked at a genuine missing uniform-chart lemma; no global allocation is
needed by the definition.**  The current affine realization proves a
pointwise owned COV cell at every point of the horizontal sheet, but cannot
prove the uniform positive transverse radius required by
`HasCanonicalNearLevelNonescape` for the *particular canonical region*.
Consequently no `HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton ...`
certificate has been added or claimed.

## Exact target

In `P2NSRSCanonicalPhysicalRegion.lean`, the target is exactly

```lean
∃ level : ℝ, 0 < level ∧ ∀ x : NSRSAmbient 2,
  ‖affineSheetNSRSSkeleton.residual x‖ < level →
    x ∈ canonicalPhysicalRegion affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership
```

It has **no allocation field**.  A Borel global allocation is a later
consequence/consumer in `P2NSRSNearLevelPhysicalAllocation.lean`; it is not
the obstruction at this gate.

## What is established

- `G2_2AffineSheetSkeleton20260923.lean` proves the literal residual
  `F(s,v)=v`, the exact horizontal zero fibre, clean compatibility, and
  global local ownership.
- `G2_2AffineSheetCanonicalCOVCell20260923.lean` proves, for every sheet
  point `q`, `∃ r c, IsCanonicalOwnedCOVCell ... q r c`.
- The canonical physical region is the union of the **selected** balls

```lean
⋃ q : affineSheetPlaneStratum (),
  Metric.ball (q : NSRSAmbient 2)
    (1 / ((reciprocalGridCanonicalOwnedCOVCellIndex ... () q : ℝ) + 1))
```

and each selected radius is positive.  Thus it contains the sheet, and is
open, but these facts alone do not give a uniform strip about a noncompact
sheet.

Focused checks that establish the available interfaces pass:

```text
lake env lean Research/NoiseSelectedRectification/G2_2AffineSheetSkeleton20260923.lean
lake env lean Research/NoiseSelectedRectification/G2_2AffineSheetCanonicalCOVCell20260923.lean
```

Both reports contain no `sorry`/`sorryAx` in their sources and expose only
standard trusted Lean axioms in their printed declarations.

## Precise missing lemma

The sufficient missing atom is a **uniform reciprocal-grid certificate**, for
example

```lean
∃ n : ℕ, ∀ q : affineSheetPlaneStratum (),
  IsReciprocalGridCanonicalOwnedCOVCell affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility () q n
```

The existing generic minimization theorem would then give
`reciprocalGridCanonicalOwnedCOVCellIndex ... () q ≤ n` for every `q`, hence
a common lower bound `1 / (n + 1)` for all selected ball radii.  Combining
that bound with the explicit affine projection `(s,v) ↦ (s,0)` and the
Euclidean coordinate transport yields a positive captured residual level
(up to the already-recorded `sqrt 2` coordinate comparison constant).

No present declaration proves this uniform-grid statement, a uniform lower
bound for `canonicalOwnedCellRadius`, or that the rank-selected IFT partial
chart source contains a fixed-radius ball uniformly in the base point.  The
pointwise theorem cannot supply it: its radius is obtained from local
inverse-function witnesses and then minimized independently at each point.

## Why no inference is valid

`∀ q, ∃ r_q > 0` does not entail `∃ r > 0, ∀ q` on the noncompact horizontal
sheet.  In particular, openness of the canonical physical region plus
containment of the zero fibre only yields pointwise transverse neighborhoods.
It cannot establish a single residual level captured throughout the sheet.
The separate older calibration `affineSheetNonescape` uses the explicitly
chosen physical strip `|v|<1`; it concerns
`ResidualNonescapeData`, not the derived union of canonical selected COV
sources, and cannot be coerced to this target.

## Next proof atom

To remove this block, prove that the actual rank-selected chart constructor
for the literal affine map is translation-equivariant (or directly construct
a uniform `IsCanonicalOwnedCOVCell` certificate with a fixed reciprocal-grid
index).  The proof must address the real chart source, injectivity, and
Jacobian fields in `IsCanonicalOwnedCOVCell`; merely reusing the strip from
`P2AffineSheetGeometry` is insufficient.

## 2026-09-23 bridge update

`G2_2AffineSheetCanonicalNonescapeBridge20260923.lean` now proves the
previously conditional composition in Lean.  In particular it proves the
literal affine residual-to-sheet capture with the recorded `sqrt 2` transport
constant and proves that the displayed uniform reciprocal-grid hypothesis
implies `HasCanonicalNearLevelNonescape` for the actual selected canonical
region.  This narrows the open item to the uniform-grid/chart statement
itself; it does not change the verdict to verified.

See `G2_2_AFFINE_SHEET_CANONICAL_NONESCAPE_BRIDGE_EVIDENCE_20260923.md` for
the focused command and theorem names.

## Constructor/API audit after the uniform-grid proof attempt (2026-09-23)

The attempted direct route was to use affine horizontal-translation invariance
to transport one reciprocal-grid certificate to every base point.  Inspection
shows that this route is not presently expressible through the registered
interfaces.

`rankSelectedOrthogonalProductChart` is defined in
`P1CleanStratumLocalGeometry.lean` by

```lean
orthogonalSubmersionLocalProductChart (derivativeRangeResidual f x) ... x ...
```

and `orthogonalSubmersionLocalProductChart` is a `noncomputable` strict-IFT
`ImplicitFunctionData.toOpenPartialHomeomorph`.  Its public API proves only
that the base point belongs to `.source`, and gives formulas for the two
coordinate values.  It provides no theorem identifying its source with the
whole ambient space in the affine case, no fixed-radius source-ball theorem,
and no translation-equivariance theorem for `.source` or the chosen partial
homeomorphism.

The affine translation modules prove invariance of the forward map,
derivative, ball geometry, horizontal projection, and (separately) the first
rank-chart coordinate.  They do **not** prove either required transport
statement

```text
translation a '' chart(q).source = chart(translation a q).source
translation a '' localCOVCellSource q r = localCOVCellSource (translation a q) r
```

with all accompanying chart/injectivity/determinant obligations.  The second
identity is elementary for metric balls, but it cannot turn a certificate at
`q` into one at `translation q` without the first chart-source and
chart-derivative naturality statement.

Thus this is an API/constructor obstruction, not a counterexample to the
mathematical affine-sheet assertion.  The definition of
`IsReciprocalGridCanonicalOwnedCOVCell` includes source containment,
injectivity, derivative, determinant, and ownership fields for this exact
strict-IFT chart.  Pointwise existence plus coordinate-value equivariance does
not establish their uniform transport.  No Lean theorem claiming the
unconditional uniform-grid or canonical-nonescape certificate was added.

Focused replay completed:

```sh
lake env lean Research/NoiseSelectedRectification/G2_2AffineSheetCanonicalNonescapeBridge20260923.lean
```

Its four exported bridge theorems report no `sorryAx`; they retain the
uniform-grid certificate explicitly as a hypothesis.
