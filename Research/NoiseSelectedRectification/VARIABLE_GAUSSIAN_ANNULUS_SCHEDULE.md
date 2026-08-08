# Variable Gaussian Annulus Schedule

`VariableGaussianAnnulusSchedule.lean` supplies the uniformity step omitted by
a fixed-parameter tail limit.  Gaussian first-moment weights are monotone in
their positive exponent, so if `a(epsilon)` is eventually bounded below by a
fixed `a0 > 0`, then

\[
\operator{Tail}(a(\varepsilon),A,B,R(\varepsilon))
\le
\operator{Tail}(a_0,A,B,R(\varepsilon))\to0
\]

along the certified terminal two-scale radius.  This is the precise bridge
needed for the time-varying radial core-annulus exponent; no unjustified
interchange of two separate limits is used.
