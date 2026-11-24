# Physical-majorant `Spec` adapter (2026-09-25)

`P2NSRSPhysicalMajorantSpecAdapter20260925.lean` adds the minimal typed
adapter from a noise-dependent physical-cell family `E ε i` to the existing
`P2NSRSPhysicalMajorant.Spec`.  Its only geometric field is
`E ε i ⊆ P.cell i`; all analytic requirements remain explicit in `P`, in
particular `cellBound`, `dominates`, and the finite `summable` common-majorant
budget.

Kernel-checked consequences:

* `exists_finset_uniform_normalized_tail_lt_of_adapter`: one finite index head
  controls normalized tails uniformly over the positive noise window;
* `adapter_subcell_majorant_tsum_ne_top`: fixed subcells inherit finite total
  majorant mass by restriction monotonicity.

The module is included in `lakefile.lean` and builds with only the standard
trusted axioms.  No NSR allocation is claimed to instantiate `Spec`; proving
`cellBound`/`dominates` for the actual physical cells remains the typed common
`G_q` majorant gap.
