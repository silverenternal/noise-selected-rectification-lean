# R7 conventional uniform escape target — stage 02 semantic audit

**Artifact:** `R7UniformEscapeTargetMiddleware20260924.lean`  
**Disposition:** middleware passed; uniform-limit analysis remains open.

The module uses one fixed common reference,
`escapePositiveReference = (count Bool × volume).restrict (univ × (0,∞))`.
Against it, `uniformEscapeTargetDensity` is exactly `1/2` on each Boolean
branch and on `r∈(0,1]`, and zero elsewhere.  Its integral is one because the
counting-sign mass is two and the interval length is one.

The full-posterior side is the literal flattened density
`fullEscapeReferenceDensity L beta A`.  The theorem
`escapeProjected_physicalPosterior_eq_realDensityMeasure` proves that its
real-density measure is the actual physical posterior after the already
registered physical-to-tagged and escape maps.  Therefore
`actualFullToUniformSetwiseTV_eq_densityTV` is an equality for the actual
pushed-forward posterior, not for a proxy candidate.

At a literal scalar root and `A=log(1+T)`, the positive-fibre theorem
`fullEscapeReferenceDensity_toReal_eq_half_sourceQL_of_scalar_root` identifies
this same density with the manuscript scalar density `q_L/2`.  The factor
`1/2` is forced by counting measure on the two signs.

No theorem in this module compares the selected-head candidate `Q` with the
uniform target, and no D–Q convergence is relabelled as posterior-to-uniform
convergence.  No pointwise, almost-everywhere, `L¹`, Scheffé, or limiting
statement is asserted.
