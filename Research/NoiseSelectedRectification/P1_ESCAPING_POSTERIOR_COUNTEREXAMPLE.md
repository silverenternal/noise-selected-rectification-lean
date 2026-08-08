# P1 sharpness candidate: a smooth Gaussian posterior with escaping branches

**Status: analytic sharpness witness; normalized compact-mass escape Lean-certified.** Unlike
the existing diagonal-spike lemma, this is an actual smooth Bayesian inverse
problem. Its purpose is to show that local clean-fibre asymptotics do not give
posterior tightness on a noncompact countable fibre. The companion Lean module
`P1EscapingPosteriorCounterexample.lean` certifies the explicit map at integer
roots, its derivative formula, cancellation in the local coefficient, and
non-summability. The interval/kernel estimates below remain to be formalized.
`P1EscapingPosteriorModel.lean` separately defines the actual normalized
Gaussian-prior/Gaussian-likelihood object and proves positive-noise
integrability and strict evidence positivity, so the later estimates target a
real posterior rather than a formal branch series. The follow-on
`P1EscapingPosteriorWindows.lean` now proves the explicit branch-window
geometry, pointwise density lower bounds, exact local cancellations, and a
linear lower bound for the real evidence. `P1CompactGeometry.lean` proves the
finite nearest-integer compact-cell cover and a true lower residual slope for
the nonlinear map on every cell. `P1EscapingPosteriorNonTightness.lean` then
divides the resulting compact numerator bound by the real evidence bound.
Thus the escaped posterior conclusion below is now certified for the declared
model. This is a sharpness witness, not yet the general P1 posterior-law
theorem proposed in `todo.json`.

## The model

Take the standard one-dimensional Gaussian prior

    pi(x) = (2 pi)^(-1/2) exp(-x^2/2)

and the smooth forward map

    F(x) = exp(-x^2/2) sin(pi x).

Observe y=0 with unit Gaussian noise of standard deviation epsilon:

    mu_epsilon(dx) = pi(x) K_epsilon(F(x)) dx / Z_epsilon,
    K_epsilon(u) = (2 pi epsilon^2)^(-1/2) exp(-u^2/(2 epsilon^2)).

The exact zero fibre is the noncompact countable set of integers. Every
integer n is a clean regular zero because

    F'(n) = pi (-1)^n exp(-n^2/2).

The one-dimensional local Laplace coefficient is therefore

    pi(n) / |F'(n)| = 1 / (pi sqrt(2 pi)),

independent of n. Thus the natural coefficient series diverges. This is
precisely a failure of Gaussian-weighted global branch complexity, not a
failure of any local chart.

## Quantitative escape claim

Let

    epsilon_N = exp(-N^2/2) / N^2,  N >= 2.

The target estimate is

    Z_(epsilon_N) >= c N

for an absolute c>0, while every fixed compact K satisfies

    integral_K pi(x) K_(epsilon_N)(F(x)) dx <= C_K.

Consequently,

    mu_(epsilon_N)(K) <= C_K/(cN) -> 0.

No subsequence of these posteriors is tight on R. In particular, branchwise
clean limits at every fixed integer do not identify a normalized posterior
limit.

## Proof architecture

For each 1 <= n <= N, choose the source interval

    I_(n,N) = [n-a epsilon_N/|F'(n)|, n+a epsilon_N/|F'(n)|]

with fixed sufficiently small a. Since

    epsilon_N/|F'(n)| <= 1/(pi N^2),

these intervals are disjoint and lie in uniformly controlled local charts.
Taylor's theorem on I_(n,N) gives, for all sufficiently large N,

    |F(x)| <= 2 |F'(n)| |x-n| <= 2a epsilon_N.

The Gaussian prior changes by a uniform bounded factor on the intervals:
the logarithmic derivative is -x and

    n * epsilon_N/|F'(n)| <= 1/(pi N).

Hence each local likelihood integral has a scale-free lower bound

    integral_(I_(n,N)) pi(x) K_(epsilon_N)(F(x)) dx
    >= c_0 pi(n)/|F'(n)| >= c_1.

For the formal proof we fix \(a=\pi/8\), prove the windows pairwise disjoint,
and obtain \(Z_{\epsilon_N}\ge N c_{\pi/8}\) with an explicit positive Lean
constant. This completes the denominator lower-bound half for the actual
posterior object, not merely for its formal local coefficients.

For a fixed symmetric compact interval, the formal proof instead uses the
finite half-open cells centered at the nearest integers. On every such cell,
the quantitative sine inequality and the exact Gaussian factor imply

    |F(x)| >= 2 exp(-M^2/2) |x-n|.

The globally bounded prior and translation-invariant normalized Gaussian
kernel then bound each restricted cell integral uniformly in positive noise.
The finite disjoint cell sum controls the entire compact numerator. An
arbitrary compact subset of `R` is contained in one symmetric interval, so
the same normalized-posterior conclusion applies to every compact set.

## What this proves if closed

This is a geometric posterior counterexample:

- F is globally C-infinity and the declared fibre is exact;
- every branch is an ordinary nondegenerate one-dimensional clean chart;
- every individual local coefficient is finite and the branchwise Laplace
  limit exists;
- the normalized posterior nevertheless sends all mass to increasingly remote
  branches.

It therefore refutes any P1 variant that replaces the intrinsic
Gaussian-weighted tube-complexity condition by pointwise clean charts,
branchwise convergence, or finite-scale summability alone.

## Remaining proof obligations

1. Extract the counterexample as the sharpness half of an intrinsic
   tube-complexity theorem; it does not by itself establish the positive
   posterior-law side of P1.
2. Prove the higher-dimensional/nonlinear fibre certificate from Euclidean
   tubular radius, normal Jacobian, Gaussian-weighted growth, and overlap
   rather than an assumed chart envelope.
3. Compare the escaped mass with the endpoint residual term in
   Minea--Paltanea, rather than claiming that the phenomenon is new.

The fixed choices of interval radius and all numerical lower-bound constants
are recorded in [P1_ESCAPE_ANALYTIC_CONSTANTS.md](P1_ESCAPE_ANALYTIC_CONSTANTS.md).
