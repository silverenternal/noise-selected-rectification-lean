# Affine canonical nonescape semantic audit (2026-09-26)

The new affine selected-allocation chain is kernel checked on the **literal
canonical selected cells**, but its declarations all take

```text
hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
  affineSheetNSRSSkeleton_hasCleanStratumCompatibility
  affineSheetNSRSSkeleton_hasLocalStratumOwnership
```

as an explicit input. This is not a harmless typeclass or an independently
instantiated affine fact: it supplies the positive near-level set covered by
the canonical source family and is used to construct the selected allocation.

The currently registered affine producers are
`G2_2AffineSheetCanonicalNonescapeBridge20260923.affineSheet_hasCanonicalNearLevelNonescape_of_uniform_grid`
and
`G2_2AffineCanonicalCertificateSourceTransport20260924.affineSheet_hasCanonicalNearLevelNonescape_of_sourceBallTransport`.
The first assumes one uniform reciprocal-grid COV certificate across the
whole sheet; the second assumes selected-source-ball transport. The latter
is recorded elsewhere as an unresolved choice/naturality interface. Neither
file proves `hnonescape` from the literal affine forward map alone.

Thus the selected-cell Jacobian, global-coordinate allocation, exact
cell limits, uniform finite-head tail, countable sum, and promoted-complement
limit are valid **conditional same-allocation theorems**. They do not yet
instantiate an unconditional affine witness for Route A or unrestricted
NSR-S. The exact full ambient affine Gaussian evidence/product-law theorems
are separate and do not need this premise.

`N2AffineOpaqueSourceTransportCountermodel20260926.lean` checks the missing
inference: even for an identity chart, open sources containing their centres
can have radii shrinking along a noncompact sheet, so a fixed source ball at
one centre need not transport to every centre. This refutes derivability
from the currently exported local IFT facts, **not** the proposition for the
actual opaque Mathlib-selected sources. The focused Lean evidence is in
[`N2_AFFINE_CANONICAL_NONESCAPE_SELECTOR_AUDIT_20260926.md`](N2_AFFINE_CANONICAL_NONESCAPE_SELECTOR_AUDIT_20260926.md).

The shortest upstream proof is a direct F-side certificate that all affine
zero-fibre centres admit one common reciprocal-grid index, or an alternative
proof that a positive residual strip lies in the literal canonical physical
region without transporting the opaque selected source. If neither follows
from the present fields, retain `hnonescape` explicitly in the restricted
theorem and do not count it as an instantiated witness. Focused Lean checks
and the trusted-boundary audit certify the conditional implications only;
they cannot discharge an unproved hypothesis.
