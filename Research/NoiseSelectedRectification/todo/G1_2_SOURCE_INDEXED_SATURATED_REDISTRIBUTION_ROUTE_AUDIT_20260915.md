# G1-2 source-indexed saturated-redistribution route audit

Date: 2026-09-15

Status: **retired as an unconditional completion route.** Partitioning the
literal zero fibre before saturating in each selected source chart repairs
the empty-own-slice defect locally, but the current NSR-S API does not derive
an exact or a.e. reassembly of the full near-level ambient allocation. This
record adds no premise, theorem, or parent-gate promotion.

## Candidate and reason for testing it

The least-index allocation acts on open ambient sources and can remove an
entire zero trace from a positive-volume remainder. A natural repair is to
reverse the order:

```text
1. choose a Borel, single-use partition of the literal zero-fibre bases;
2. inside each source chart, saturate its selected base part in the normal
   coordinate; and
3. use these saturated pieces as the physical allocation.
```

For one injective chart, this is a valid local mechanism.
`P1SaturatedTubeTrace.mem_saturatedTubeImage_iff` proves that membership in
the image of `T_i x univ` is exactly membership in `T_i`; its trace theorem
makes the physical indicator constant along every normal path. This is the
appropriate replacement for an own-slice estimate **after** a physical piece
has been derived from one chart and one chosen base part.

## What the live interfaces actually supply

The promoted N2 construction chooses a Lindelof cover of the entire
near-level ambient set and disjointifies its open canonical sources:

```text
U_n = nearLevelCanonicalAllocationSource(n),
D_n = U_n \\ union_(j<n) U_j.
```

`P2NSRSNearLevelPhysicalAllocation` derives Borelness, pairwise
disjointness, exact source-union reassembly, near-level coverage, and a
residual gap outside the allocated region. Its zero-fibre slice partition is
also genuine. `P2NSRSFiniteOwnedEuclideanInverseWindows` derives one positive
scalar radius for every member of a finite head, but only in each centre's
own dependent Euclidean range-by-kernel coordinate space. It supplies no
normal-bundle identification, physical common tube, or global chart image.

Thus a source-indexed base partition may be formed only after selecting
additional chart/base incidence data. The existing API proves neither that
the resulting saturated images are pairwise disjoint nor that their union is
the already allocated near-level region, even modulo the likelihood measure.

## Finite falsification of full reassembly

The obstruction already occurs in the kernel-checked model of
`P2FiniteLeastIndexAllocationObstruction`:

```text
U_0 = (-2,2) x (-1,1),
U_1 = (-1,1) x (-3,3),
Z   = R x {0}.
```

After assigning the shared zero-fibre base `(-1,1) x {0}` to the first
source, the second source has no remaining own base. Its source-indexed
saturated piece is consequently empty, while the original ambient part of
the second source contains `(-1,1) x (1,2)`. The checked declarations prove
that this rectangle is contained in `D_1 = U_1 \\ U_0`, that
`D_1 intersect Z = empty`, and that `D_1` has strictly positive volume.

The alternative convention of assigning the shared base to the second source
leaves the analogous part of the first source unrepresented. Therefore a
single-use base partition plus sourcewise normal saturation cannot, from
source membership and local chart data alone, provide both full ambient
near-level reassembly and one literal base charge per saturated piece.

The finite example does not say that every NSR-S instance realizes these
rectangles. It proves the required conclusion is not a formal consequence of
the present generic allocation facts. Any successful route must additionally
derive a common physical-tube refinement, an a.e.-controlled discarded
remainder, or a distinct ambient tail estimate.

## Route decision and next admissible atom

This candidate is retired as a G1-2 closure route. It may still be used for a
deliberately restricted compact chart component, provided its omitted ambient
part is separately bounded. It cannot replace the exact N2 allocation or
silently discard the off-fibre part of a source head.

The remaining non-retired target is unchanged: derive a measurable physical
redistribution with section control, exact/a.e. reassembly or a controlled
residual, and a one-time literal `G_q` charge split. Only then can
`P2ProductSectionDomination.lintegral_sectionControlled_le_productEnvelope`
and the canonical slice-tail transfer be composed.

## Fresh verification

From the repository root on 2026-09-15, all of the following exited zero:

```sh
lake env lean Research/NoiseSelectedRectification/P2FiniteLeastIndexAllocationObstruction.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSNearLevelPhysicalAllocation.lean
lake env lean Research/NoiseSelectedRectification/P2ProductSectionDomination.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSFiniteOwnedEuclideanInverseWindows.lean
```

The printed declarations use only `propext`, `Classical.choice`, and
`Quot.sound`; the empty-base section consequence uses `propext` and
`Quot.sound`. This verifies the local facts and the countermodel boundary,
not G1-2, G2-1, or G2-2.
