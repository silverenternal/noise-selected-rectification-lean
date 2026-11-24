# Periodic canonical mixed-owner incidence charge (2026-09-27)

**State: passed conditionally on original canonical nonescape.**

`N2PeriodicCanonicalMixedOwnerCharge20260927.lean` partitions each literal
canonical owner trace into its sheet and isolated-root parts without changing
the selected-cell index or introducing another allocation.  It proves that
the mixed incidence tube is contained in the union of the two branchwise
incidence tubes.  Combining the established compact-core sheet charge with
the integer-lattice rank-two isolated charge gives:

```text
for every eta > 0, there are N and delta > 0 such that
  prior(mixed incidence tube after head N at radius r) <= eta * r
  for 0 < r < delta.
```

The isolated contribution is explicitly quadratic in `r` and is absorbed by
the rank-one budget after shrinking `delta`; the sheet contribution is made
smaller than `eta*r/2` by the existing one-time compact-core charge.

This closes the physical mixed-owner incidence-charge premise for the concrete
periodic canonical allocation.  It does **not** prove matching-scale
localization of every low-residual selected-cell point into that incidence
tube, does not prove canonical nonescape, and does not provide the generic
nonlinear owner-`G_q` majorant.

Verification: focused `lake env lean` compilation passes; all three reported
declarations use only `propext`, `Classical.choice`, and `Quot.sound`.

