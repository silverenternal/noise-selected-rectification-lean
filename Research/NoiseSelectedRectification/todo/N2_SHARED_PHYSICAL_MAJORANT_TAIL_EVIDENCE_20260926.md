# N2 shared physical-majorant tail middleware (2026-09-26)

`N2SharedPhysicalMajorantTail20260926.lean` proves an analytic common-head
statement for two parameter-dependent restricted cell families. Under one
finite doubled envelope, common cell containment, a.e. domination, and the
measurability needed to split the sum integrals, it produces one finite head
whose combined tail is below any positive `δ`, uniformly in the parameter.
`N2SharedPhysicalMajorantBudget20260926.lean` proves the doubled envelope
remains finite under a single finite ENNReal budget and composes the result.

This is a bookkeeping middleware theorem. It does not derive physical image
identification, source-to-physical transport, or the common envelope from
NSR-S geometry; those remain the structured N2 blocked interfaces.

Focused verification:

```text
lake build Research.NoiseSelectedRectification.N2SharedPhysicalMajorantBudget20260926
lake env lean scripts/NSRTrustedBoundary.lean
```
