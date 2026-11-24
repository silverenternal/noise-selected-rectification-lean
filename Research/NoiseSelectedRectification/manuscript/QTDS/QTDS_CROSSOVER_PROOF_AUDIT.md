# QTDS joint time--noise crossover: internal proof audit

Status: internally checked on 2026-09-26. This is **not** an independent
human mathematical review. It uses only the first-stage map and estimates
already present in the QTDS manuscript; no Lean or second-stage result is used.

## Dependency and constants

| Claim | Existing input | New argument |
| --- | --- | --- |
| Joint normal-coordinate law (H_g) | Sheet-tube domination, (Z_{g,\epsilon}/\epsilon\to A_g), (O(\epsilon^2)) root cells, exterior (o(\epsilon)) | Apply the same dominated-convergence argument to tests of ((s,u)), with (y=\epsilon u). |
| Deterministic crossover | (p^2(z)=z-2z^3+z^4), bounded (g) | Uniform Euler approximation for (W_j=y_{2j}/\epsilon) on (j\epsilon^2\le T). |
| Selected-law crossover | Previous two claims | Varying-map weak convergence by compact truncation and tightness. |
| Shrinking-target time | Uniform scalar crossover | First-passage continuity at a strict crossing; (U=\pm a) has zero mass. |

The rescaled tube density before normalizing is
\[
 (2\pi)^{-1}e^{-s^2/2-\epsilon^2u^2/2}
 e^{-u^2[g(s)^2+(\epsilon u-1)^2]/2}
 \mathbf1_{|\epsilon u|\le1/2}.
\]
Its absolute value times any bounded test is dominated by
\(\|\Phi\|_\infty(2\pi)^{-1}e^{-s^2/2-u^2/8}\).
After division by (A_g), the limiting joint density integrates to
one because the (u)-integral is
\(\sqrt{2\pi}/\sqrt{1+g(s)^2}\). This is stronger than weak
convergence of ((X_0,Y_0)), which alone would lose the normal coordinate.

For (|u|\le R), (W_{j+1}=W_j-2\epsilon^2W_j^3+
\epsilon^3W_j^4), and (|W_j|\le R) for small enough
\(\epsilon\). The limiting ODE in two-step time (t=j\epsilon^2)
is (V'=-2V^3), giving (V(t)=u/\sqrt{1+4tu^2}).
Since (n\epsilon^2\to\tau\) and (n\simeq2j), the one-step-time
denominator is \(\sqrt{1+2\tau u^2}\), not
\(\sqrt{1+4\tau u^2}\). The local quartic error is
\(O_R(\epsilon^3)\), accumulated over \(O(\epsilon^{-2})\)
steps to (O_{R,T}(\epsilon)). Odd iterates satisfy
\(y_{2j+1}/\epsilon=-W_j+\epsilon W_j^2\).

The fibre comparison is division-free:
\[
 (x_n+g(0)y_n)/\epsilon
 =(y_{n-1}/\epsilon)[g(x_{n-1})-g(0)]
 +g(0)y_{n-1}^2/\epsilon.
\]
For $n\ge2$, global boundedness of $g$ gives
$|x_{n-1}|\le\|g\|_\infty\epsilon R(1+\epsilon R)$,
even when $x_0$ is unbounded. The extra factor accounts for a
possible one-step magnitude increase when the base coordinate is
negative. Thus both terms vanish uniformly on bounded $u$,
including (u=0) and (g(0)=0). The proof does not divide by (y_n)
and so does not falsely exclude finite-capture coordinates.

For (a>0), the limiting base amplitude is
\(m_u(t)=|u|/\sqrt{1+2tu^2}\). It crosses level (a) at
\(h_a(u)=(a^{-2}-u^{-2})/2\) if (|u|>a); otherwise
the first entrance is at time zero. Uniform scalar approximation over
bounded time windows puts the discrete first crossing in every
neighbourhood of (h_a(u)). Alternating one-step signs do not change
the limit because the amplitude error is uniform over *all* steps.
The limiting law has an atom of mass (H_g(|U|\le a)>0) at zero
and support contained in ([0,(2a^2)^{-1}]).

## Deliberate boundaries and reviewer checks

- The selected-law joint crossover is proved only when
  (n\epsilon^2\to\tau<\infty) and (n\to\infty). The
  “large-\(\tau\)” atomic statement is an additional limit of the
  already defined crossover family, not an arbitrary diagonal theorem.
- The unconditioned simultaneous small-noise law is legitimate because
  the basin-exterior mass tends to zero. This does **not** imply a
  fixed-positive-noise unconditional long-time scaled law.
- The two parity marginals of the joint crossover are equal by symmetry
  of (U); the signed map or joint coupling with the initial (U)
  still alternates. Do not advertise different parity marginals at finite
  τ.
- The probability statements concern deterministic iterates of an
  observation-weighted initial law, not a random dynamical system.
- Ask an independent reader to verify the normalizer, the factor (2)
  in the crossover, uniformity at (u=0), the varying-map weak limit,
  and the first-passage argument. Until then the external-review gate
  remains pending.
