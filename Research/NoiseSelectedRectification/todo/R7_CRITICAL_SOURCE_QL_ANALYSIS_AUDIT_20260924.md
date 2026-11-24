# R7 transcribed critical `q_L`: first analytic producer audit

**Artifact:** `R7CriticalSourceQLAnalysis20260924.lean`  
**Disposition:** local positivity and positive-ray measurability passed;
integrability and mass normalization remain open.

The active TeX source (`manuscript/r2_beta_phase/log_tail_section.tex`,
equation (17)) defines the scalar Lebesgue density

\[
q_L(r)=\frac{A\,h(Ar)D(g(Ar)-g(A))}{K_L},\qquad r>0.
\]

`criticalSourceQL L A r` is that exact transcription.  Under `0 < A`,
`0 < r`, and `0 < scalarEquation49K L (1/2)`, the new
`criticalSourceQL_pos` proves `0 < criticalSourceQL L A r`.  The proof uses
the strictly positive base `1-exp(-A*r)` for `h`, together with the positive
soft-cutoff base `1+exp(_)`.

`continuousOn_criticalSourceQL` proves continuity only on `Ioi 0`; therefore
`aestronglyMeasurable_criticalSourceQL_Ioi` proves
`AEStronglyMeasurable (criticalSourceQL L A)` for
`volume.restrict (Ioi 0)`.  This is the scalar reference used by the TeX
formula.  The endpoint is deliberately excluded, since the displayed `h`
factor is singular at zero.

The actual Lean escape reference is instead `escapePositiveReference`, the
restriction of counting measure on `Bool` times Lebesgue measure to both signs
and `r>0`.  `R7FullEscapeQLInterface20260924` identifies each branch with
`ENNReal.ofReal (criticalSourceQL L A r / 2)`, under the explicit positive
scale, positive normalizer, and cutoff/root hypotheses.  The factor `1/2`
is a reference conversion for TeX's independent fair sign; it does not make
the scalar density itself a one-branch density.

No result here proves

\[
\int_{(0,\infty)}q_L(r)\,dr=1,
\]

or even its integrability.  Although `scalarEquation49K` is a normalized
square-coordinate integral, the repository has no proved whole-positive-ray
change of variables carrying that integral to this transcribed `q_L` on the
same scalar reference.  Nor may the pointwise positive-carrier interface be
integrated without an independently supplied a.e. equality and integrability
on the chosen reference.  Consequently this atom makes no Scheffe, TV, or
limit claim.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/R7CriticalSourceQLAnalysis20260924.lean
lake build Research.NoiseSelectedRectification.R7CriticalSourceQLAnalysis20260924
```
