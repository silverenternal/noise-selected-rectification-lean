# Physical normal-chart transport evidence (2026-09-25)

The module `P2ActualPhysicalNormalChartTransport20260925.lean` adds two
kernel-checked middleware theorems for the exact `eRaw` chart used by the
actual physical rectangle limit:

* `setIntegral_actualPhysicalPreimage_eq_haar_mul_product` transports the
  set integral on `eRaw ⁻¹' C` to the product-coordinate integral on `C`, with
  the derived `linearProductHaarFactor eRaw` retained explicitly.
* `setIntegral_actualPhysicalPreimage_le_haar_mul_product` combines that
  identity with `setIntegral_mono_on`.  Product-measure `IntegrableOn` and
  pointwise domination are explicit hypotheses, so it can consume a compact
  normal-head envelope without introducing an unproved physical density.

The file was checked with:

```text
lake env lean Research/NoiseSelectedRectification/P2ActualPhysicalNormalChartTransport20260925.lean
jq empty Research/NoiseSelectedRectification/todo.json
git diff --check
```

The exported declarations depend only on `propext`, `Classical.choice`, and
`Quot.sound`.  This is a chart-preimage middleware result.  It does not prove
that a general disjointified certified allocation cell is an `eRaw` preimage,
nor does it provide the missing common physical `G_q` tail domination.
