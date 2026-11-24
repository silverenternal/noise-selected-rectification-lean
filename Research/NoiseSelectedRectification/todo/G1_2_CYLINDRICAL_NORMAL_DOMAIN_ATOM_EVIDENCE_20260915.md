# G1-2 cylindrical normal-domain atom

Date: 2026-09-15

Status: **checked local refinement component; it does not discharge the
global physical reassembly gap.**

`P2NSRSCylindricalNormalDomain.lean` introduces the chart-verifiable
condition `IsCylindricalNormalDomain`.  For a selected Borel subcell in one
already fixed canonical COV chart, it asks for a normal window `N`, a tangent
domain `S`, and the direct coordinate membership test

```text
(a,t) belongs to the coordinate subcell  <->  a belongs to N and t belongs to S,
```

with the frozen target normal coordinate in `N`.  The hypothesis names neither
the allocated physical base nor a charge.  Both are derived:

```text
S = canonicalOwnedBaseFootprint,
coordinate subcell = N x canonicalOwnedBaseFootprint.
```

The latter exact coordinate equality gives the product-saturation premise of
the existing local Gaussian-times-slice charge theorem.  Thus
`lintegral_canonicalOwnedCoordinateSubcell_le_normalWindow_baseFootprint_of_cylindrical`
is a direct local charge conclusion from a geometric cylinder certificate,
not a restatement of a mass bound.

This is the section-containment component only.  It supplies no map between
different source charts, no partition of an allocated ambient head, no
ambient a.e. remainder estimate, and no single-use or bounded-multiplicity
base accounting.

The finite common-tube countermodel remains decisive for that limitation.
Its two source domains are themselves literal cylinders
`U0 = T x N0` and `U1 = T x N1`, so each could satisfy a local cylinder
certificate.  Nevertheless
`no_single_use_source_valid_saturated_reassembly` kernel-proves that their
near-level union cannot be reassembled by two source-valid saturated pieces
over disjoint single-use base sets.  Therefore local cylindricality is a
natural sufficient condition for the derived local charge, while any G1-2
successor must additionally derive chart-compatible common pieces, an a.e.
reassembly with a controlled remainder, or an independent off-fibre estimate.

Fresh replay from the repository root:

```sh
lake env lean Research/NoiseSelectedRectification/P2NSRSCylindricalNormalDomain.lean
lake env lean Research/NoiseSelectedRectification/G1_2_COMMON_PHYSICAL_TUBE_REFINEMENT_COUNTERMODEL_20260915.lean
```

Both exit zero.  The new printed declarations use only `propext`,
`Classical.choice`, and `Quot.sound`; this validates the local atom and no
global G1-2/G2 conclusion.
