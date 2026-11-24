# Sublevel mass and Gaussian evidence: power-law bridge

## Scope and main endpoints

The module is independent of the current chart and cover constructions. It assumes a probability measure mu and a measurable nonnegative real residual size rho; use rho(x)=norm(R(x)) for a vector-valued residual. Define V(t)=mu.real {rho<=t} and Z(epsilon)=integral exp(-rho^2/(2epsilon^2)).

1. `sublevelMass_le_exp_half_mul_evidence`: for every epsilon>0, `V(epsilon) <= exp(1/2) * Z(epsilon)`.
2. `sublevel_power_of_evidence_power`: an evidence upper bound `Z(epsilon) <= K*epsilon^q` on a positive-noise interval necessarily implies `V(t) <= (exp(1/2)*K)*t^q` on that interval.
3. `evidence_le_power_add_exponential`: for delta>0 and natural q, the sole local volume premise `forall 0<t<=delta, V(t)<=C*t^q` implies, for every epsilon>0,
   `Z(epsilon) <= powerShellConstant(q)*C*epsilon^q + exp(-delta^2/(2epsilon^2))`.
   The sign C>=0 is derived from the volume premise at delta; it is not an extra premise.
4. `powerShellConstant_pos` proves strict positivity of the explicit constant
   `K_q = exp(3/2) * sum_n ((n+1)^q * exp(-1)^(n+1))`.
   `summable_power_shellWeight` proves this defining series summable, so its use does not rely on the totalized zero value of a divergent tsum.

Additional exact atoms include fixed-noise likelihood integrability, the general lower bound `V(t)*exp(-t^2/(2epsilon^2)) <= Z(epsilon)`, the single-threshold upper bound `Z(epsilon)<=V(t)+exp(-t^2/(2epsilon^2))`, and integrability plus termwise integration for summable nonnegative weighted indicators under the probability measure.

## Proof audit

Likelihood is measurable and between zero and one, so its Bochner integral is genuinely integrable before integral comparisons. The necessary estimate compares it against a constant on the measurable sublevel set and then uses nonnegative set-integral monotonicity.

For sufficiency let n=floor(rho/epsilon). Completing the square gives `exp(-(rho/epsilon)^2/2) <= exp(3/2)*exp(-(n+1))`. On the head rho<=delta, the point belongs to the nested sublevel set at `min((n+1)*epsilon,delta)`. Thus an explicit sum of nonnegative weighted sublevel indicators majorizes the actual head likelihood. Each indicator term is bounded by its geometric weight, yielding both summability and integrability without a caller-supplied integral budget. Dominated convergence for series justifies termwise integration. The local volume premise bounds the nth integral by `C*epsilon^q*(n+1)^q*exp(-(n+1))`. The polynomial-times-geometric series is summable by a shifted standard Mathlib theorem. The complementary set rho>delta contributes at most the displayed exponential because the prior has total mass one.

The estimate covers q=0, signed C syntactically (its nonnegativity follows from consistency of the premise), and every positive epsilon without requiring epsilon<=delta. It uses only the local sublevel condition up to delta; no geometric condition on the exterior or global integrability budget is assumed.

## Limits and interpretation

This is a formal classical sublevel/Laplace comparison, not a claim of a new Tauberian theorem. The first interface uses natural exponents, appropriate for the project's normal ranks. It does not establish exact asymptotic constants, converse asymptotic equivalences, intrinsic G_q bounds, or Hausdorff volume estimates. Those require separate geometric or regular-variation inputs.

## Validation

All main endpoints pass focused Lean checks with only `propext`, `Classical.choice`, and `Quot.sound`. No sorry or user axiom is added. Normal build-path `.olean` and `.ilean` files are emitted. Log: `G2_SUBLEVEL_EVIDENCE_POWER_LAW_CHECK_20260913.log`. `git diff --check` passes. No integration or ledger file is modified.
