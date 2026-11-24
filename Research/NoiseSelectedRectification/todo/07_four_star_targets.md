# Four-star target selection

The following targets are ranked by mathematical depth and fit with the
submitted JMAA result.

## Target A — dynamic stratified posterior limit (recommended)

For a (C^1) path (t\mapsto(F_t,y_t)), define the exact finite-noise
posterior
\[
\mu_{t,\varepsilon}(dx)\propto
\rho(x)\exp[-|F_t(x)-y_t|^2/(2\varepsilon^2)]dx.
\]
Prove convergence in (C([0,T];\mathcal P_1)) or a metrised BL topology and
identify the limiting distributional equation. The equation should separate:

- tangential transport on the selected stratum;
- the derivative of the normal-Gram/coarea weight;
- a nonnegative defect or cemetery measure for mass that escapes along
  noncompact branches.

**Why it can be major:** it turns the static theorem into a singular-limit
PDE and gives a selection principle for a time-dependent measure.

**Minimal model:** (F_{g_t}(x,y)=(y g_t(x),y(y-1))), with uniform profile
constants on (t\in[0,T]).

## Target B — path-dependent selection/nonuniqueness

Construct two regularisations (F_{t,\varepsilon}^{(1)}) and
(F_{t,\varepsilon}^{(2)}) with the same zero fibre but different limiting
transport of mass between strata. Prove that static BL convergence does not
determine the dynamic limit.

**Why it can be major:** a rigorous nonuniqueness/selection theorem can be as
valuable as a uniqueness theorem and would expose the exact missing hypothesis
for dynamic posterior PDEs.

## Target C — residual-derived stratified gradient flow

Define a posterior energy or entropy on the selected measure and prove that the
normal-Gram weight induces a mobility tensor. Establish an EDI/EVI or a
well-posed weak gradient flow on the selected stratum.

**Risk:** this may collapse to existing Wasserstein gradient-flow theory unless
the mobility and defect measure are genuinely new.

## Target D — OU rectification operator theorem

Prove existence and closure of the zero-refresh difference quotient on a
nonlinear fibre, then identify a gradient-plus-skew decomposition and a sharp
finite-noise selection rate.

**Risk:** AHT/Modin/polar-flow comparisons and the current planar calculations
make a purely static or constant-time-rescaled theorem unlikely to be new.

## Promotion rule

Target A is the only route to start immediately. Target B is the fallback if
the dynamic derivative cannot be closed. Targets C and D remain locked until a
written operator-level novelty argument exists.
