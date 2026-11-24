# Frontier audit — 2026 H2

This is a live research note, not a priority claim. The searches used arXiv
abstract pages and OpenAlex records on 2026-09-12; every candidate must be
rechecked before submission because preprints can change.

## Results that close the obvious routes

### Ievlev, arXiv:2608.02626, *Laplace Asymptotics near Stratified Minimum Sets*

The abstract explicitly allows finite (C^2) stratifications, different fibre
dimensions, measurable base-dependent cells, incident strata, anisotropic
dilations, and cellwise exponential tightness. Its tradeoff is equally clear:
adapted disintegration and limiting models are supplied hypotheses.

**Consequence:** a general stratified Laplace theorem is no longer a viable
four-star target by itself. The current project must either derive those
disintegrations from the literal residual or move to a dynamical theorem.

### Xu–Zeng–Paisley–Zhao, arXiv:2606.04804

This is a coarea-correction theorem for physics-constrained generation and PDE
inverse problems. It closes the regular posterior-measure calibration route.

**Consequence:** another coarea/Fixman formula is not enough.

### Cottom–Olsson, arXiv:2606.09594

This directly compares residual posteriors and graph-lifted targets under
regular graph hypotheses.

**Consequence:** the next theorem must involve non-graph geometry, a singular
limit, or a dynamical selection law.

### Carrillo–Koo–Song, arXiv:2607.26616, *Conditional hypocoercivity for
nonlinear kinetic Fokker–Planck equations*

This is a current hypocoercivity result in a nearby PDE area.

**Consequence:** a generic hypocoercivity theorem is already crowded. A viable
connection must use the posterior-selected geometry or the rectification
operator as a new conditional/degenerate structure.

## Search conclusion

The strongest unclaimed interface found is not static Laplace asymptotics. It
is the **dynamic singular posterior limit**: derive a time-dependent weak
equation for the selected measure, including a geometric normal-Gram weight and
an explicit defect measure for escaping branches. No direct theorem covering
the submitted (F_g)-type posterior, its noncompact branch competition, and a
uniform-in-time measure-valued evolution was found in this audit. This is a
candidate gap, not a priority certificate.
