# N0 legacy-interface boundary

## Live NSR-S path

The only promoted pointwise complexity entrypoint is
`P2NSRSClosedGridTaylor.closedGridDerivedIntrinsicGqIntegrand`. It uses the
least closed-grid C2 certificate and `gluedPivotDerivativeCramerScale`; its
radius is the named, positive, measurable `closedGridDerivedUsableRadius`.

## Retained but non-promotable helpers

- `NSRSFibreSkeleton.intrinsicGqIntegrand` accepts caller-supplied `reach`
  and `remainder`, so it is a generic algebraic helper only.
- `P2NSRSDerivedLocalGeometry.derivedIntrinsicGqIntegrand` and
  `derivedUsableRadius` use the older inverse-equivalence normal scale. They
  remain comparison objects for the earlier construction, not inputs to the
  exact NSR-S theorem.

No final theorem, witness acceptance statement, or N1/N2 assembly ledger may
cite these helpers as the live NSR-S integrand. They can be deleted only when
their remaining calibration users are separately migrated; until then this
document is the explicit non-promotion boundary, rather than a silent API
deletion.

## Verification

`rg` over Lean sources currently finds no theorem-level user of the generic
two-argument helper. The N1 ledgers name the promoted closed-grid entrypoint.
Any new call to a retained helper must carry an explicit `legacy calibration`
comment and cannot satisfy an N0/N1 acceptance criterion.
