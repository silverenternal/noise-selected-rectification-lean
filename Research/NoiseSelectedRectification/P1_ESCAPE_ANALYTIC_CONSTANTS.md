# P1 escaping-posterior proof: quantitative constants

**Status: mixed formal/nonformal analytic proof ledger.** The explicit
branch-window lower-bound chain through the true evidence is Lean checked in
`P1EscapingPosteriorWindows.lean`. `P1CompactGeometry.lean` and
`P1EscapingPosteriorNonTightness.lean` now also certify the compact numerator
bound and normalized escape for the declared one-dimensional posterior. This
does not claim the general intrinsic P1 theorem or publication novelty.

Let

\[
 p(x)=(2\pi)^{-1/2}e^{-x^2/2},\qquad
 F(x)=e^{-x^2/2}\sin(\pi x),\qquad
 \epsilon_N=e^{-N^2/2}/N^2.
\]

For the simplified hand calculation, fix \(a\in(0,1/8]\) and set

\[
 w_{n,N}=\frac{a\epsilon_N}{\pi e^{-n^2/2}},\qquad
 I_{n,N}=[n-w_{n,N},n+w_{n,N}],\quad 1\le n\le N.
\]

The trusted Lean lemma `escapingNoise_over_integerBranchSlope_le` gives
\(w_{n,N}\le a/(\pi N^2)\). The formal development instead fixes
\(a=\pi/8\) and retains its exact exponential distortion factors:
`pi_div_eight_windows_disjoint` proves that the windows through index \(N\)
are pairwise disjoint, rather than leaving separation as a handwritten
estimate.

For \(x=n+\delta\in I_{n,N}\),

\[
 |F(x)|\le \pi e^{-n^2/2}e^{n|\delta|}|\delta|
 \le a\epsilon_N\exp\!\bigl(a/(\pi N)\bigr)
 \le 2a\epsilon_N.
\]

Here we used \(|\sin(\pi\delta)|\le\pi|\delta|\),
\(n w_{n,N}\le a/(\pi N)\), and \(e^{1/(8\pi)}<2\).  The prior obeys

\[
 p(n+\delta)=p(n)e^{-n\delta-\delta^2/2}
 \ge p(n)e^{-a/\pi-1/(128\pi^2)}\ge \tfrac12p(n).
\]

Writing \(K_\epsilon(u)=(\sqrt{2\pi}\epsilon)^{-1}
e^{-u^2/(2\epsilon^2)}\), every such interval therefore has lower mass

\[
 \int_{I_{n,N}}p(x)K_{\epsilon_N}(F(x))\,dx
 \ge \frac{a}{\pi\sqrt{2\pi}}e^{-2a^2}.
\]

The cancellation is exact: \(p(n)/(\pi e^{-n^2/2})=1/(\pi\sqrt{2\pi})\).
The Lean chain `escapingWindowDensityLower_pointwise`,
`escapingWindow_integral_lower`, `escapingWindowLower_times_length_eq`, and
`escapingEvidence_linear_lower` now proves

\[
 Z_{\epsilon_N}\ge N\,c_{\pi/8},
\]

where `escapingUniformWindowMass (pi / 8)` is an explicit strictly positive
constant. This is a lower bound for the actual Lebesgue evidence integral,
not for an auxiliary branch series. The simplified hand constant below remains
a useful analytic comparison, but is not the literal formal constant.

The corresponding simplified ledger reads

\[
 Z_{\epsilon_N}\ge c_0N,
 \quad c_0=\frac{a}{\pi\sqrt{2\pi}}e^{-2a^2}>0.
\]

For a fixed symmetric compact interval \([-M,M]\), the trusted proof uses a
finite, disjoint nearest-integer `Ico` cell cover. On each compact-restricted
cell it derives the exact lower residual slope

\[
 |F(x)|\ge2e^{-M^2/2}|x-n|,
\]

then bounds the actual posterior density by a translated normalized Gaussian
kernel. Translation invariance integrates each cell kernel to the reciprocal
slope, so the finite compact numerator has a positive-noise-uniform bound

\[
 \int_{[-M,M]}p(x)K_{\epsilon}(F(x))\,dx\le C_M.
\]

Every compact \(K\subset\mathbb R\) lies in such an interval. Hence

\[
 \int_Kp(x)K_{\epsilon_N}(F(x))\,dx\le C_K.
\]

Consequently \(\mu_{\epsilon_N}(K)\le C_K/(c_{\pi/8}N)\to0\) is Lean checked
for the actual normalized posterior. Completed formal tasks include interval
measurability/disjointness, exact forward-residual control, prior transport,
Gaussian-kernel lower and upper bounds, finite compact-cell decomposition,
both cancellation identities, the linear real-evidence lower bound, and the
normalized compact escape. Remaining work is the positive intrinsic
geometric-envelope theorem and its literature-level sharpness comparison;
no later task may replace those with a generic non-tightness assertion.
