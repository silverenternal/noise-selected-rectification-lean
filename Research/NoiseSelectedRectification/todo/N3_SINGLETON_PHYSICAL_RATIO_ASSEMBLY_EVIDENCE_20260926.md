# N3 singleton physical ratio assembly evidence (2026-09-26)

Module: `N3SingletonPhysicalRatioAssembly20260926.lean`

The theorem
`VPSP.N3SingletonPhysicalRatioAssembly20260926.tendsto_singleton_pushed_observable_of_eventual_singleton_support`
proves a real finite-support observable assembly.  Under eventual positive-noise
support in which every allocation cell other than `n` is empty, it derives:

* exact numerator reassembly from `fullTubeNumerator_eq_finset_allocated_add_cemetery`;
* exact evidence decomposition using `evidence_eq_integral`, `integral_add_compl`,
  `integral_iUnion`, pairwise disjointness, and singleton support;
* the quotient limit for the pushed posterior observable from the four explicit
  cell/cemetery limits and a nonzero limiting denominator.

No cellwise or cemetery limits, physical transport, coarea estimate, or generic
allocation claim is inferred.  These remain caller premises.  The module is
registered in `lakefile.lean` and was checked by `lake env lean` and full
`lake build` (10201 jobs).
