# Terminal Two-Scale Schedule

`TerminalTwoScaleSchedule.lean` isolates the parameter choice needed by the
core-annulus proof.  It defines

\[
R(\varepsilon)=\varepsilon^{-1/2}
\]

for `epsilon > 0` and proves both

\[
R(\varepsilon)\to\infty,
\qquad
\varepsilon R(\varepsilon)=\sqrt\varepsilon\to0.
\]

Thus the rescaled source box can exhaust the plane while its physical radius
remains inside any fixed positive core-margin budget.  The file also proves
that every fixed positive-exponent planar Gaussian first-moment tail vanishes
along this schedule.

This closes the schedule algebra, not the whole core remainder: the radial
tail parameters vary with terminal time, so their uniform comparison must be
proved before composing the normalized annulus bound.
