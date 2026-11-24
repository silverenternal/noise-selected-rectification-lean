# Sharp-rate physical sheet budget blueprint (2026-09-27)

Use the already proved pointwise majorant on the actual periodic sheet tube:
after the exact physical rescaling `h = εu`, the true prior-times-likelihood
density is bounded by `exp(-s²/2) exp(-u²/8)`.  Its normal rate `1/4` in the
residual energy is optimal on the full literal tube, as separately proved in
`N2PeriodicSharpPhysicalNormalRate20260927.lean`.

1. Integrate the majorant with the existing exact sheet COV to obtain a
   noise-uniform whole-sheet bound `mass ≤ ε M`, with `M` the explicit
   product Gaussian integral.
2. Pull the original canonical selected cells back through the physical
   pair/Plane equivalence, intersect with the **same** literal sheet tube,
   and use disjoint countable integral reassembly.  The sum of these actual
   selected-sheet masses is at most `ε M`, without multiplying `M` by the
   number of cells.
3. Do not identify `M` with intrinsic `G_q`; this is a correct likelihood
   budget, not a zero-slice coefficient.  The bound alone does not yield an
   arbitrarily small late-index tail uniformly in ε.  That needs the
   compact-core localization already developed for the periodic allocation.

The generic N2 `G_q` and ε-dependent transport gates remain open unless a
same-cell Jacobian distortion comparison and the selected inverse-image
transport are separately proved.
