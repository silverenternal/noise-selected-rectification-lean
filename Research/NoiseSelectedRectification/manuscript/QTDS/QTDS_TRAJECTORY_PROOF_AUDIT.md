# Trajectory and supercritical proof audit for the QTDS manuscript

Status: internal proof preflight, 2026-09-26. This record is **not** an
independent human mathematical review. It uses the first-stage map and the
already proved QTDS selection and finite-scale estimates only.

## Dependencies and exact indices

| New claim | Existing input | New step |
| --- | --- | --- |
| Even/odd path-space limit | Normal-coordinate law $H_g$ and the uniform two-step Euler estimate in `thm:parabolic-crossover` | Uniform interpolation on compact normal-data sets; compact truncation in probability. |
| Direct supercritical diagonal law | $p^2(z)=z(1-2z^2+z^3)$, exact basin, bounded-profile fibre recurrence, $H_g$ | Reciprocal-square increments uniformly on $delta\le |u|\le R$, followed by removal of the annulus restriction in probability. |

For a finite physical-time window $[0,T]$, the even mesh uses iterates
$2+2j$ and the odd mesh uses $3+2j$ at $t_j=2j\varepsilon^2$.
The initial index $2$ is necessary: $x_0/\varepsilon$ is generally
not tight under the selected law. For $|y_0|\le\varepsilon R$,
even base iterates have magnitude at most $\varepsilon R$, whereas
odd ones have magnitude at most
$\varepsilon B_\varepsilon$ with
$B_\varepsilon=R(1+\varepsilon R)$. Hence for $n\ge2$ the
bounded profile gives
$|x_{n-1}|\le\|g\|_\infty\varepsilon B_\varepsilon$.
The existing estimate uniformly controls
$y_n/\varepsilon$ by
$(-1)^n\Phi_{n\varepsilon^2}(u)$, where
$\Phi_t(u)=u/\sqrt{1+2tu^2}$. Its derivative is
$-\Phi_t(u)^3$, so $\Phi$ is the flow of $\dot u=-u^3$.
The initial two-step shift changes physical time by only
$2\varepsilon^2$; linear interpolation adds a vanishing mesh error.
The division-free fibre comparison in `thm:parabolic-crossover` is
uniform on bounded $u$ for every $n\ge2$, including $u=0$ and all
$x_0\in\mathbb R$. Consequently both paths converge in the
supremum norm, not merely at each fixed time. The convergence of
$(X_0,Y_0/\varepsilon)$ to $H_g$ supplies tightness for compact
truncation in $\mathbb R^2\times C([0,T],\mathbb R^2)^2$.

For the direct supercritical argument, write
$z_j=p^{2j}(\varepsilon u)$ and restrict to
$\delta\le |u|\le R$. For sufficiently small $\varepsilon$,
$z_j$ never vanishes, retains the sign of $u$, and
$|z_j|\le\varepsilon R$. Analytic expansion of the exact map gives
\[
 z_{j+1}^{-2}-z_j^{-2}
 =z_j^{-2}\big[(1-2z_j^2+z_j^3)^{-2}-1\big]
 =4+O_R(\varepsilon)
\]
uniformly for every $j$. If $N_\varepsilon=2k$ and
$N_\varepsilon\varepsilon^2\to\infty$, then
\[
 \frac{z_k^{-2}}{N_\varepsilon}
 =\frac{1}{N_\varepsilon\varepsilon^2u^2}
  +\frac{k}{N_\varepsilon}\bigl(4+O_R(\varepsilon)\bigr)
 \longrightarrow 2
\]
uniformly on the annulus. For odd $N_\varepsilon=2k+1$,
$p(z_k)=-z_k(1-z_k)$ gives the same squared limit and the
opposite sign. Thus the vector limit is
$(-1)^{N_\varepsilon}\operatorname{sgn}(u)v_g$,
$v_g=(-g(0),1)/\sqrt2$, uniformly on the annulus; the fibre
ratio tends uniformly to $-g(0)$ by boundedness of $g$.

The limiting normal variable $U$ has a continuous, even density.
Therefore $H_g(|U|<\delta)$ can be made arbitrarily small and
$H_g(|U|>R)$ can be made arbitrarily small. The same holds
asymptotically for the prelimit normal laws at continuity endpoints.
This permits annulus truncation for bounded continuous tests.
Each fixed parity gives the symmetric law
$(\delta_{v_g}+\delta_{-v_g})/2$. Since **both** parity
subsequences have this same marginal limit, the marginal result can
be stated for arbitrary integer sequences $N_\varepsilon$ meeting
$N_\varepsilon\varepsilon^2\to\infty$; the signed joint law
with the initial $U$ still requires a parity choice.

## Boundaries to retain in the manuscript

- The path theorem is on each fixed finite $T$, not on an unbounded
  time interval with a single uniform norm.
- The direct supercritical asymptotic is uniform only away from
  $u=0$; its probability-law conclusion uses the vanishing mass of
  a shrinking small-normal neighbourhood, not a false uniform estimate.
- Unconditioning is legitimate only in the simultaneous
  $\varepsilon\downarrow0$ regimes because $\mu_{g,\varepsilon}(A^c)\to0$.
  At each fixed positive noise level, $A^c$ has positive mass.
- The paths are deterministic orbits with a random initial state,
  not a stochastic flow or invariant-measure theorem.
- Independent human review remains pending for these new proofs and
  the earlier global normalization and finite-$\tau$ claims.
