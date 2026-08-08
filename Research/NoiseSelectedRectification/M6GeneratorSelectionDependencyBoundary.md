# M6 generator and selection dependency boundary

Status: calibrated boundary, 2026-08-04.  This note records what is proved on
the planar Gaussian witness, what that witness rules out, and the exact
dependencies that prevent a nonlinear generator or Brenier-selection theorem
from being claimed now.

## Certified planar content

`RadialTwistGeneratorSelectionBoundary.lean` proves, without added axioms,
three separate facts for the explicit planar Gaussian rotation orbit:

1. the derivative at zero physical refresh of the **actual posterior ODE
   endpoint** quadratic cost is the displayed strictly negative scalar;
2. every finite refresh `0 < c < 1` has strict cost descent on that same
   orbit; and
3. the existing persistent-schedule result selects the polar identity on the
   planar matrix orbit.

It also proves the finite-update identity
`actualPosteriorEndpointCost_orbit_step_eq_next_cost` and the resulting
`persistent_actualPosteriorEndpointCost_tendsto_zero`: the cost of the
**actual ODE endpoint at each scheduled step** tends to zero under the same
persistent positive-noise hypothesis.  Thus the reported cost limit, endpoint
matrix limit, strict finite-step descent, and nonattainment at every finite
step refer to one and the same explicit orbit.  The Lean record separately
checks that the limiting identity matrix is in the linear-potential class and
has zero planar cost; uniqueness is only the already stated principal-arc
rotation statement, not a nonlinear Brenier uniqueness theorem.

The derivative at `c = 0` has a deliberately narrower meaning.  For every
physical `0 < c < 1` the displayed expression is the exact posterior-ODE
endpoint cost; its value and derivative at zero use the real analytic
continuation of that formula.  They calibrate the small-noise finite-map
formula but do **not** construct a zero-refresh ODE, a zero-refresh dynamic
plan, or a nonlinear conditional-velocity limit.

The same Lean file also gives an explicit countermodel: two energies can have
the same strictly negative derivative at zero while one increases at unit
refresh.  A formal infinitesimal generator therefore cannot replace a
finite-update remainder estimate or a schedule argument.

These statements calibrate one finite-dimensional Gaussian witness only.
They do not define an update on a nonlinear map/law state space, identify its
operator, or establish any non-Gaussian selection result.

## Exact dependency before promotion

Let `V_c(T)` denote the claimed nonlinear rectification update on a named
class of transport maps or laws.  No theorem may use this notation as a
generator update until M4 supplies the required zero-refresh field and
law/path limit.  In particular, a promotion must first provide all of:

- an explicit state space and tangent domain on which `V_c` is defined;
- a named topology and a proved graph-limit
  `(V_c(T) - T) / c -> A(T)`, including a quantitative remainder on an
  invariant class;
- proof that the limiting evolution preserves the fixed-pushforward fibre;
- the complete operator comparison (domain, pressure/mobility, null and skew
  components) against AHT and Modin; and
- a finite-update/stability argument plus a strict zero-set theorem before
  any Brenier or annealing selection wording.

M5 is an independent gate for deterministic trajectory language: its global
Gaussian derivative, divergence, and compression hypotheses must be proved
for the *same* selected field, or such language remains prohibited.  The
fixed-positive-refresh dynamic-plan theorem is not a replacement for either
gate.

## Consequence for the current programme

The verified M6 deliverable is a positive planar calibration paired with a
negative logical result.  The nonlinear radial generator, nonlinear
dissipation identity, and Brenier-selection claim are presently
**blocked on M4 and M5**, rather than incomplete claims whose conclusion may
be assumed.  `FLOW_THEORY_OPERATOR_IDENTITY.md` records the checked prior-art
collision: known constrained descent, polar geometry, Gaussian vertical-flow
convergence, and abstract semigroup machinery cannot supply the missing OU
graph limit or a nonlinear variable-step selection theorem.

Accordingly, the first manuscript may cite the planar certificate as a
calibration/counterexample boundary only.  It must not advertise it as a
nonlinear generator theorem or as evidence of general Brenier selection.
