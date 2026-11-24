# Typed normal-to-physical `Spec` adapter (2026-09-25)

`P2NSRSNormalToPhysicalSpecAdapter20260925.lean` introduces
`TransportCertificate` and its `toSpec` constructor.  The certificate keeps
normal-coordinate compact-head data (`normalCell`, `normalKernel`,
`normalMajorant`, and `normal_dominates`) separate from the physical
`P2NSRSPhysicalMajorant.Spec` fields.

The constructor is kernel-checked and fills `Spec` exactly from the physical
fields.  The crucial independent field is
`physical_dominates`; it has the exact `Spec.dominates` type and represents the
normal-to-physical chart/COV transport obligation.  Therefore compact normal
DCT cannot be silently promoted to a physical `Spec`: an actual transport
proof must supply this field.  The other unresolved physical obligations
remain `covers`, `summable`, and `cellBound` for the chosen allocation.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSNormalToPhysicalSpecAdapter20260925.lean
```

The constructor depends only on `propext`, `Classical.choice`, and
`Quot.sound`.
