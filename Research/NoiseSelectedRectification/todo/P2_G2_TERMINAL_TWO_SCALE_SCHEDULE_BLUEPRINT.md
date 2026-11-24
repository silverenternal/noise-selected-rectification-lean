# G2 terminal two-scale schedule atom

## Scope

This atom isolates the deterministic scale choice

\[
 R(\varepsilon)=\varepsilon^{-1/2},\qquad \varepsilon>0.
\]

It proves `R(ε) → ∞`, `ε R(ε)=√ε → 0`, and, by composition, that a fixed
positive-exponent planar Gaussian first-moment annulus tail tends to zero along
this schedule.  The statements are independent of the nonlinear
area/coarea map and of the physical-cell allocation.

## Lean target

`TerminalTwoScaleSchedule.lean` proves:

* `terminalTwoScaleRadius_tendsto_atTop`;
* `gap_mul_terminalTwoScaleRadius_tendsto_zero`;
* `planarGaussianFirstMomentTail_twoScale_tendsto_zero`.

The variable-exponent comparison in `VariableGaussianAnnulusSchedule.lean`
is a separate corollary and requires an eventual positive lower exponent.

## Boundary

This is a scale/tail supporting atom only.  It does not provide the uniform
physical-cell estimate required by G2-2, nor any generalized posterior BL
limit.  Therefore it cannot promote G2-2 or G2-3 to `passed`.
