# G1-2 compact literal-zero-fibre Borel rectangle blocker

Status: **partially resolved.** Same-radius local geometry and compact-core
finite-cover extraction are passed; ambient-head coverage remains open.

Update (2026-09-14):
`P2ActualPhysicalChargePrelude.exists_actualPhysicalRectangle_eventually_mass_le_sliceCharge_with_chartGeometry`
now returns the selected coordinate rectangle's compactness, Borelness,
chart-target containment, inverse agreement, and `C^1` evidence together
with the local charge bound. The existing local-Gaussian-COV lemmas therefore
derive compactness and Borelness of its physical image. See
`G2_ACTUAL_PHYSICAL_CHARGE_RECTANGLE_GEOMETRY_EVIDENCE_20260914.md`.
`P2ActualPhysicalRectangleCoreCover` now exports the open physical
neighborhood and applies compactness to obtain a finite Borel physical
rectangle cover of every compact literal-stratum core. See
`G1_2_COMPACT_CORE_PHYSICAL_RECTANGLE_FINITE_COVER_EVIDENCE_20260914.md`.
The unresolved part of this record is the distinct ambient-allocation
coverage/coarea problem.

The older endpoint
`P2ActualPhysicalChargePrelude.exists_actualPhysicalRectangle_eventually_mass_le_sliceCharge`
returns, for a literal stratum point `x`, a positive `r` and the analytic
bound on the physical set

```lean
Xi '' (WithLp.ofLp ⁻¹'
  (closedBall p0.fst r ×ˢ closedBall p0.snd r))
```

where `Xi` is the strict local inverse. Its historical conclusion does not
return the geometric facts used internally by
`P2ActualPhysicalIntrinsicLimit`:

```lean
C ⊆ (euclideanRankSelectedProductChart data.forward hf x).target
∀ q ∈ C, Xi q = (euclideanRankSelectedProductChart data.forward hf x).symm q
```

The strengthened `with_chartGeometry` endpoint now exports these facts,
coordinate compactness and Borelness, and pointwise `C^1` regularity on the
closed product. On that domain `Xi` agrees with the chart inverse, so its
physical image is compact and Borel by the existing local COV API. The old
missing-Borel endpoint is retained here only to distinguish the historical
API from the current one.

The topology atom is now checked.  For each returned `r > 0`, it takes the
preimage under `WithLp.ofLp` of the product of the open normal and tangent
balls of radius `r`, maps it through the selected chart inverse, and proves
that this is an open physical neighborhood of `x` inside the same closed
physical rectangle. `IsCompact.elim_finite_subcover` then returns finitely
many compact Borel F-derived rectangles covering a compact
`K ⊆ data.stratum alpha`.

That compactness argument covers `K` only.  It cannot cover
`nearLevelAllocatedSourceHead`: the latter is an ambient allocation region
and contains points outside `data.zeroFibre`, while the P2 witness theorem is
quantified only over literal stratum/zero-fibre points.  A theorem claiming a
finite cover of that ambient head requires separate pointwise ambient
rectangle witnesses (and compactness of the ambient target), neither of
which follows from the present hypotheses.

## Remaining API

No global allocation theorem follows from the passed local result. The next
required API is a measurable redistribution from ambient allocated cells to
the finite or countable charge-bearing rectangles, followed by relative
normal-fibre COV/coarea for arbitrary Borel subcells. Ambient-head coverage
cannot be added as a premise without merely hiding that obligation.
