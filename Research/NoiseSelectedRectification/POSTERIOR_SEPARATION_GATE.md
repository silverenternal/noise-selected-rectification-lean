# Posterior Separation Gate

`PosteriorSeparationGate.lean` formalizes the two estimates needed to control
the concrete branch quotient.

- A measurable local source set inside the radial core, with kernel lower
  bound `L`, contributes at least `L * gamma(local_set)` to the core
  denominator.
- If outside contracted centres have squared separation at least `delta`
  almost everywhere, the entire outside denominator is at most the Gaussian
  kernel evaluated at `delta`.

The second theorem is intentionally conditional. At the midpoint caustic the
required separation is false in the relevant small-noise scale. Near terminal
time, fixed distinct branches are separated, but a theorem for the whole
unbounded outside continuum still requires uniform separation or a compact
part plus Gaussian tightness decomposition.

This gate prevents source-tail probability from being used as a substitute
for posterior likelihood control.

