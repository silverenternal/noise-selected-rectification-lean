# R7 normal-marginal to escape (L^1) contraction — blueprint

**Stage:** 02 coordinate/reference middleware.  
**State:** passed as named R7 base/escape-reference density middleware; conventional-coordinate alignment and TV/Scheffé gates remain open.

Let `ρ, η : ((ℝ × ℝ) × ℝ) → ENNReal` be measurable, integrable tagged
normal densities.  Put
\[
 Mρ(b)=\int ρ(b,z)\,dz,\qquad Mη(b)=\int η(b,z)\,dz.
\]
The completed first atom is the one-sided contraction
\[
 \int |(Mρ)(b)-(Mη)(b)|\,d\mu_{sqsign}(b)
 \leq \int |ρ(b,z)-η(b,z)|\,d(\mu_{sqsign}\otimes dz)(b,z).
\]
The second atom transports the left hand side through the already checked
`R7TaggedLocalEscapeCOV20260924.global` using the a.e. inverse/weighted
transport API.  Only their composition can yield escape-density convergence
from the existing full tagged-coordinate (L^1) convergence.

## Predecessors

- `R7TaggedNaturalReferenceL1Partition20260923`: full tagged D/Q half-real
  (L^1) identity and critical decay;
- `R7EscapeNormalMarginalFubini20260924`: definition and measurable
  pushforward representation of `taggedNormalMarginal`;
- `R7TaggedLocalEscapeCOV20260924` and `R7AEInverseFactor20260924`: exact
  base-reference escape coordinate transport.

## Atomic Lean proof plan

1. **Passed generically:** `integral_norm_normalMarginal_sub_le` uses
   fibrewise `norm_integral_le_integral_norm`, `integral_mono_ae`, and
   `integral_prod`; its only hypotheses are product integrability of two
   real-valued densities.
2. **Passed for R7 D/Q:** finite full mass yields a.e. equality between
   `toReal (taggedNormalMarginal ρ)` and `normalMarginal ρ.toReal`.
3. **Passed for R7 D/Q:** compose that equality with the generic contraction
   and the existing product-reference identification.
4. **Passed for measurable base densities:** the checked base CoV plus the
   a.e. inverse preserves the real `L¹` discrepancy of two
   `escapeInverseDensity` representatives. of that base integral under the explicit
   square/sign-to-escape measure equality and inverse density representatives.
5. Instantiate only after the selected-head positive-mass hypothesis is
   supplied; separately retain the existing critical-root positivity theorem.

## Falsification gate

Equality is false without a common normal conditional profile.  On a singleton
base and two-point normal fibre with counting reference, take `ρ=(1,0)` and
`η=(0,1)`: both marginals equal one, so marginal (L^1=0), while joint
(L^1=2).  Thus this task must prove a **contraction**, not identify the two
functionals or reverse the inequality.  The result, if completed, remains a
common-reference density estimate; it is not Mathlib signed-measure/setwise TV
or a manuscript claim.
