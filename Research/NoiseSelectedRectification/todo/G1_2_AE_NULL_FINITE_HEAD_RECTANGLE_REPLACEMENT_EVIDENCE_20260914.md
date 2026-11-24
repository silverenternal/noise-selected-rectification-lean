# G1-2 a.e.-null finite-head rectangle replacement

Date: 2026-09-14

Status: **passed as a conditional measure-theoretic interface only; G1-2
remains in progress.**

## Exact result

`P2NSRSAENullRectangleReplacement.lean` proves for arbitrary measurable
space, measure `mu`, and sets `H`, `R`:

```text
(for mu-a.e. x, x in H -> x in R)  iff  mu (H \\ R) = 0.
```

It then proves, for every Bochner-valued integrand `f`, that the right-hand
condition gives the exact finite-noise replacement

```text
integral_H f dmu = integral_(H inter R) f dmu.
```

The NSR-S specialization sets

```text
H = nearLevelAllocatedSourceHead(data, ..., head)
R = union_(n in Finset.range N) rectangle(n).
```

Thus the precise missing `AE_H,R` route in the allocation-to-rectangle
blueprint is now a kernel-checked interface: a future proof of the omitted
ambient mass being null can be used directly for every finite-noise
likelihood or observable integral, without silently replacing the head by
the rectangle-covered region.

## Boundary

This module does **not** prove

```text
mu (H \\ R) = 0.
```

The passed compact-core cover only covers a literal zero-fibre compact core,
whereas `H` is an ambient near-level allocation.  The existing records give
neither ambient coverage nor nullity of the off-fibre complement.  This atom
therefore supplies no residual gap, rectangle cover, normal-fibre coarea,
section control, charge accounting, `G_q` tail estimate, or G1-2/G2-2 gate
closure.

The condition is measure-specific.  A nullity result for one finite-noise
measure cannot be reused at another noise level without a separately proved
absolute-continuity or uniform-nullity statement.

## Verification

From the Lake root:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSAENullRectangleReplacement.lean
lake build Research.NoiseSelectedRectification.P2NSRSAENullRectangleReplacement
lake env lean scripts/NSRTrustedBoundary.lean
```

The first command passed on 2026-09-14.  The module prints only

```text
propext, Classical.choice, Quot.sound
```

for each exported declaration.  The module is registered in `lakefile.lean`
and the trusted-boundary replay list.  Source SHA-256 before registration
replay:

```text
747913d2579c9573671504b43b5bc527e55379d679c39ead05601077bed2428e
```

The registered trusted-boundary replay passed on 2026-09-14 and checked
11179 VPSP declarations.
