# Noncompact beta-phase manuscript draft

`main.tex` is the retained literal-beta calibration draft. It assembles the
proved scalar Gaussian-product phase laws in:

* `todo/R2_NONCOMPACT_BETA_PHASE_EVIDENCE_20260914.md`;
* `todo/R2_NONCOMPACT_PHASE_ROBUST_EXTENSION_20260914.md`; and
* `todo/R2_BETA_LOG_TAIL_CRITICAL_PHASE_20260914.md`.

The compiled literal theorem is deliberately limited to that beta model. The
finite-tail refinements and the exact logarithmic-tail family are separately
independently audited, but remain outside this calibration draft. They do not
establish a general noncompact coarea theorem, an NSR-S conclusion, priority,
or submission readiness. Build with `pdflatex main.tex` twice from this
directory.

`log_tail_section_blueprint.tex` is a historical proof blueprint. The active
self-contained section is `log_tail_section.tex`; neither file licenses a
priority claim until the corresponding primary theorem table is complete.

`log_tail_main.tex` is the active separately compiled eleven-page R7
exact-family draft. It includes the self-contained three-regime proof in
`log_tail_section.tex` and the audited supercritical microscopic joint-TV
proposition in `log_tail_supercritical_microscopic_extension.tex`. It also
includes the audited bounded positive normal-coefficient extension in
`log_tail_bounded_coefficient_stability_extension.tex` and the audited
asymmetric-tail critical-coefficient extension in
`log_tail_critical_asymmetric_tails_extension.tex`, together with the
audited exact-family log-power critical-phase extension in
`log_tail_logpower_critical_phase_extension.tex`. It states the unresolved
priority gate explicitly; the log-power calculation is an exact-family
result, not a slowly-varying-theory or priority claim.

It also includes `log_tail_logpower_asymmetric_coefficient_extension.tex`:
for the same log-power family, a fixed bounded positive Borel normal
coefficient with positive one-sided limits produces reciprocal-tail sign
weights in escape phases and a reciprocal-coefficient tight limit in the
integrable phase. This exact-family extension does not clear the priority
gate.

`log_tail_coefficient_oscillation_boundary_extension.tex` supplies an
independently audited sharp boundary: for every fixed `eta <= 1`, a bounded
fixed Borel coefficient without a positive tail limit can force two distinct
limiting sign masses. It is an exact-family counterexample only and does not
establish a necessary-and-sufficient condition, priority, or submission
readiness.

`log_tail_sign_cesaro_criterion_extension.tex` gives the complementary
necessary-and-sufficient criterion for the **sign marginal** in a one-sided
bounded-coefficient construction: convergence is equivalent to convergence
of a reciprocal Cesaro mean. It does not imply a joint escaped TV limit or a
general noncompact-fibre theorem.

Build and inspect it from this directory with:

```sh
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
! rg -n 'Overfull|Undefined|Warning:' log_tail_main.log
```
