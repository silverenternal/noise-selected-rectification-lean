# Minea Theorem 3: variable-correct majorant comparison

## Source and exact quantifiers

Primary source: `output/pdf/minea_paltanea_2015.pdf`, SHA-256
`2bce802a24c2a5846c574aa0d09080495867fe99b60f24091428b45660dcf785`.
Printed pages 86, 88–89, formulas (2.2), (2.3), Theorem 3.
Assume C0 and C1 exactly as transcribed in
`G1_MINEA_PALTANEA_PRIMARY_RECOVERY_20260913.md`.
There is ONE `m > 0`, inverse charts `tau_k : [-m,m] → [u_k,v_k]`,
`R(tau_k(s)) = -s²`, and positive continuous `tau'_k`.
The sufficient majorant clause is

    exists A : N_{>=1} → (0,infinity), sum_k A_k < infinity,
      forall k, forall s in [-m,m], tau'_k(s) <= A_k.

It implies `a_k = sqrt(pi) tau'_k(0) <= sqrt(pi) A_k`, hence coefficient
summability. The leading part of Theorem 3 only assumes continuity at zero
of `g(s)=sum_k tau'_k(s)` (and coefficient summability). The summable
supremum condition is a sufficient special case, not an equivalent reformulation
of the whole theorem.

## Correct noise and domain translation

For the paper's convention put `epsilon = lambda^(-1/2)` and
`profileScale epsilon = epsilon`. Then

    epsilon^(-1) integral_[u_k,v_k] exp(R(t)/epsilon²) f(t) dt
      = integral_R 1_{|epsilon v|<=m} exp(-v²)
          f(tau_k(epsilon v)) tau'_k(epsilon v) dv.

Boundary interval overlaps are endpoints of Lebesgue measure zero; use
half-open physical cells if exact disjointness is needed. For `|f| <= B`,
the integrand on the RIGHT has the fixed envelope

    H(k,v) = B A_k exp(-v²),
    sum_k integral_R H(k,v) dv = B sqrt(pi) sum_k A_k < infinity.

This is a fixed domain `N_{>=1} × R` with counting-times-Lebesgue measure,
a rescaled normal variable `v`, and a noise-dependent pullback/Jacobian.
It yields, on the original physical cells,

    integral_[u_k,v_k] exp(R(t)/epsilon²) |f(t)| dt
      <= epsilon B sqrt(pi) A_k.

Thus the cell-INTEGRAL budget and uniform finite-index tail follow, with
`ownerMass k = B sqrt(pi) A_k`, from one summable sequence. No extra
chart-overlap factor is needed. C1 additionally bounds the complement by
`B (b-a) exp(-m²/epsilon²)`, which is o(epsilon).
For the project's likelihood `exp(-E/(2epsilon²))` and `E=-R`, instead
`lambda=1/(2epsilon²)`: use `s=sqrt(2) epsilon v`, normal scale
`sqrt(2) epsilon`, or absorb sqrt(2) into the common budget constant.

## The present fixed-physical-domain Spec is stronger and can fail

`P2NSRSPhysicalMajorant.Spec.dominates` asks, for every small epsilon,

    g_epsilon(t) / profileScale(epsilon) <= majorant_k(t)
      almost everywhere on a FIXED physical cell.

This is NOT the right-hand-side rescaled-normal envelope above. Even one
regular quadratic maximum has no such integrable fixed physical envelope:
for `g_epsilon(t)=exp(-t²/epsilon²)` and `scale=epsilon`, a hypothetical
`M` integrable on `(0,b)` and dominating every `0<epsilon<epsilonMax`
would dominate a positive constant times `1/t` near zero.

The almost-everywhere quantifier matters. One cannot directly substitute
`epsilon=t`, because the null set may depend on epsilon. A valid proof first
intersects the conull sets for positive RATIONAL epsilon. For each
`0<t<min(b,epsilonMax)/2`, choose rational `r` with `t<r<2t`.
Then `r<epsilonMax`, `t²/r²<1`, and

    M(t) >= exp(-t²/r²)/r >= exp(-1)/(2t).

This contradicts nonintegrability of `1/t` at zero. This is a LOCAL
obstruction; extending or refining physical cells cannot cure the existence
of a finite assembled physical envelope over a neighbourhood of the peak.
A smooth strictly positive prior only multiplies this bound by a local
positive constant, so the same issue persists for the Gaussian prior.

Implemented Lean scope: `P2GaussianPhysicalEnvelopeObstruction.lean` proves
the rational-noise a.e. obstruction for a real integrable majorant on `(0,b)`,
using countability, rational density and `integrableOn_Ioo_rpow_iff`. It also
proves the ENNReal normalized-ratio version by finite-lintegral `toReal`
conversion, and directly proves that a `P2NSRSPhysicalMajorant.Spec` for the
quadratic likelihood and scale epsilon cannot have a physical cell containing
`(0,b)` for any b>0. No literal NSRS skeleton or G_q instance is constructed.
The stronger statement for an arbitrary partition assembled across cells and
the positive-prior variant above are analytic consequences, not separately
formalized declarations. See the companion evidence document for checks.

## Relation to the live G_q field and retirement scope

The live field in `P2NSRSClosedGridTaylor.lean` is

    exp(-norm(s)²/2) / J(s) *
      [1 + u(s)^(-q) + ((K(s)+1)/sigma(s))^q
         + ((K(s)+1)/sigma(s)^2)^q],

integrated against the literal stratum Hausdorff measure and summed over
strata. `u,K,sigma` are selected from the literal forward map; no chartwise
supremum is an input to this definition. Minea's `A_k` bounds Jacobians over
a WHOLE common normal interval, whereas its `a_k` is a value at a maximum.
There is no proved implication from the literal G_q integral to such A_k,
or a converse identifying their total with G_q. The missing obligation is
the actual derived chart/normal domination or cell-integral budget from G_q,
with common noise window, allocated ownership, and physical coverage.

Minea ALREADY supplies the conditional countable-chart Gaussian DCT and
weighted integral limit. A claim whose entire content is this assumed
summable chart bound is not distinctive. The fixed physical pointwise Spec
route should be retired as a required bridge for the intended normalized
Gaussian likelihood: its obstruction occurs at an ordinary regular peak.
This does not retire the existing conditional Lean lemmas, which are valid
for data satisfying their premises, or the NSR-S target. The target's
intrinsic-G_q-to-derived-integral-budget edge remains open. No dimension-only
non-implication argument or full G1/G2 promotion follows from this document.

## Posterior consequence in the source's own compact setting

The source conclusion is stronger than a scalar unweighted asymptotic. Let
`rho >= 0` be continuous on `[a,b]`, and `Z0=sum_k a_k rho(t_k)>0`. Apply
Theorem 3 to `f=rho` and `f=rho*phi`. Dividing by the positive denominator gives

    integral phi dPi_epsilon ->
      (sum_k a_k rho(t_k) phi(t_k)) / Z0

for every continuous phi. These are the genuine normalized likelihood
posteriors on the compact interval, and weak convergence on a compact metric
space implies convergence in the bounded-Lipschitz metric. With Theorem 1's
B term, include `B rho(b)` in the denominator and `B rho(b) phi(b)` in the
numerator. Consequently, an assertion that Minea's weighted integral law
*cannot yield any posterior BL law* is false. This deduction does not prove
subsumption of the project's entire F-derived NSR-S statement: the exact
intrinsic G_q / geometry implication remains unproved.
