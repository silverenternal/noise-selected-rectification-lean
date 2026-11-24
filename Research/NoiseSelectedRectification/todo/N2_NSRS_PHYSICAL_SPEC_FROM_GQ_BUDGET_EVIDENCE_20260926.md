# N2 physical `Spec` from intrinsic `G_q` budget (2026-09-26)

`N2NSRSPhysicalSpecFromGqBudget20260926.lean` adds
`physicalSpec_of_gq_budget`. It constructs a genuine
`P2NSRSPhysicalMajorant.Spec` on the existing promoted
`nearLevelCanonicalAllocatedStratumSlice` family, with owner budget
`closedGridIntrinsicGqStratumMass`.

The summable majorant field is proved from
`tsum_nearLevelCanonicalAllocatedStratumSlice_gq_lintegral_le_owner_tsum`
and the intrinsic `HasClosedGridIntrinsicGqBudget`; it does not assume label
injectivity or finite fibres. Covers, measurability, and pairwise disjointness
come from the existing canonical slice theorems.

The caller still explicitly supplies the epsilon-window scale fields,
measurability of `g`, physical a.e. domination by the intrinsic `G_q`
integrand, and the per-cell epsilon `cellBound`. Thus this is a strongest
conditional physical caller, not a proof that normal-coordinate DCT or the
intrinsic budget alone yields physical transport.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/N2NSRSPhysicalSpecFromGqBudget20260926.lean
```

The focused build passes. The unresolved N2 obligations are exactly the
`hdominates` and `hcellBound` transport certificates (and any concrete choice
of `g`/scale), which remain visible in the theorem type.
