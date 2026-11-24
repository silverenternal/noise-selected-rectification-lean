# V7 dynamical proof and human-review packet

Status: internal mathematical check, 2026-09-26. **No independent human
mathematical review has occurred.** This file is a review packet, not an
endorsement of correctness by an outside reader. No post-2026-08-24
second-stage proof or Lean result is used.

## Dependency map

| V7 claim | Earlier source input | New argument |
| --- | --- | --- |
| `thm:supercritical-paths` | `thm:normal-coordinate-law`, `thm:supercritical-diagonal`, exact identity $p^2(z)=z(1-2z^2+z^3)$, bounded-profile fibre estimate | Make the reciprocal-square estimate uniform over all mesh times $t\in[a,b]$; invert away from $t=0$ and interpolate both parities. |
| `thm:subnoise-entrance` | Same reciprocal-square identity, `thm:normal-coordinate-law`, exact basin | Sandwich the first crossing between $(1/2\pm\eta)h_\epsilon^{-2}$; control every earlier odd and even step, then truncate the normal coordinate. |
| Presentation and regime table | `cor:finite-time-forward-selection`, `thm:selected-flow-paths`, and the two V7 claims | Compare three **different** time scales and vector normalizations without treating them as a single raw-orbit convergence. |

## Uniform supercritical path calculation

Fix $0<a<b<\infty$ and $0<\delta<R$. For $y_0=\epsilon u$ with
$\delta\le |u|\le R$, set $z_j=p^{2j}(\epsilon u)$. The two-step
multiplier stays positive and at most one, so $z_j$ retains the sign
of $u$ and $|z_j|\le\epsilon R$. The exact reciprocal-square identity
gives

\[
 z_j^{-2}=\epsilon^{-2}u^{-2}+4j+O_R(j\epsilon).
\]

For $t_j=2j/N_\epsilon\in[a/2,2b]$ and
$N_\epsilon\epsilon^2\to\infty$,

\[
 \left|N_\epsilon^{-1}z_j^{-2}-2t_j\right|
 \le (N_\epsilon\epsilon^2\delta^2)^{-1}
      +O_{R,b}(\epsilon),
\]

uniformly over all such $j$ and $u$. Since $t_j$ stays away from zero,
inversion gives $\sqrt{N_\epsilon}z_j\to
\operatorname{sgn}(u)/\sqrt{2t_j}$ uniformly. The odd step is
$p(z_j)=-z_j(1-z_j)$, and the fibre ratio is
$x_n/y_n=g(x_{n-1})/(y_{n-1}-1)\to-g(0)$ uniformly for both late
parities. The limit vectors are therefore
$\pm\operatorname{sgn}(u)v_g/\sqrt t$, where
$v_g=(-g(0),1)/\sqrt2$. Their uniform continuity on $[a/2,2b]$
and mesh width $2/N_\epsilon$ control linear interpolation. The
initial $x_0$ causes no issue because all relevant times tend to
infinity and the bounded profile gives $|x_{n-1}|=O_R(\epsilon)$
for $n\ge2$.

The limiting $U$ has continuous even density, so its mass near zero
and outside a large compact set can be made small. Weak convergence of
$Y_0/\epsilon$ transfers the truncation to the finite-noise laws.
Compact truncation gives joint weak convergence with $(S,U)$ in
$\mathbb R^2\times C([a,b],\mathbb R^2)^2$. The entire pair of
paths removes the need to fix the parity of $N_\epsilon$; the paths
are separately parity-indexed. This does **not** imply a continuous
limit for the raw path $\sqrt{N_\epsilon}F_g^{\lfloor N_\epsilon t\rfloor}$.
Vanishing basin-exterior mass permits unconditioning only in the
simultaneous small-noise limit.

## Sub-noise first entrance

Let $h_\epsilon/\epsilon\to0$ and $h_\epsilon>0$. On the same
annulus, take $m_\epsilon^\pm\sim(1/2\pm\eta)h_\epsilon^{-2}$.
These times are supercritical since
$m_\epsilon^\pm\epsilon^2\to\infty$. The reciprocal-square
estimate implies
$|p^{m_\epsilon^\pm}(\epsilon u)|/h_\epsilon
\to(1\pm2\eta)^{-1/2}$ uniformly. The upper time has entered.
The even magnitudes decrease; every odd magnitude is the adjacent
even magnitude multiplied by $|1-z_j|\ge1-\epsilon R$.
The lower time and its adjacent even iterate are still uniformly
above the target, so no earlier iterate entered. Thus

\[
 (1/2-\eta)+o(1)
 \le h_\epsilon^2T_{\epsilon,h_\epsilon}
 \le (1/2+\eta)+o(1)
\]

uniformly on the annulus. Let $\eta\downarrow0$ and use normal-law
truncation. The extension of the entrance time outside the basin is
irrelevant only because its probability tends to zero. This
sub-noise result is distinct from the existing $a\epsilon$ target,
whose limiting first-entrance law depends on $U$.

## Questions for an independent mathematical reader

1. Does the earlier global noncompact normalizer proof control both the
   sheet tail and the countable root-cell sum before normalization, with
   no hidden compactness assumption?
2. Are the initial two-step burn-in, parity signs, path interpolation,
   and tightness argument in `thm:selected-flow-paths` correct?
3. Is the reciprocal-square $O_R(\epsilon)$ increment uniform for all
   steps up to arbitrary supercritical $N_\epsilon$, including negative
   normal coordinates and the first-crossing bracket in V7?
4. Are the conditional and simultaneous unconditioned claims stated
   at exactly the quantifiers supported by the proofs?
5. Does the two-scale orbit-process contribution justify the claimed
   QTDS positioning, or should the paper be framed more narrowly?

The authors must send the final source/PDF and this question list to a
real external reader and resolve the response. Preparing this packet
does not satisfy that gate.

## Targeted internal recheck (2026-09-27)

This recheck used only the QTDS manuscript's displayed identities and its
first-stage inputs, not Lean or second-stage proofs. It is not independent
human review.

- The noncompact normalization is based on a literal physical partition:
  the sheet tube has a dominated $\epsilon$-scale integral; each disjoint
  root cell has a uniform $C e^{-z^2/4}\epsilon^2$ bound; separated roots
  yield a summable Gaussian packing series; the remaining region has a
  positive residual gap. These are unnormalised estimates before division
  by $Z_{g,\epsilon}\sim A_g\epsilon$. No compact tangential atlas is used.
- For either sign of $z$, the factor in
  $p^2(z)=z(1-2z^2+z^3)$ lies in $(0,1)$ when $|z|<1/2$.
  Thus even iterates retain sign and decrease in magnitude. The reciprocal-
  square increment is $4+O_R(\epsilon)$ for *every* iterate while
  $|z|\leq\epsilon R$, independently of how large the terminal time is.
  On $t\in[a,b]$ the initial reciprocal-square term vanishes after
  division by $N_\epsilon$; inversion is valid because $a>0$.
- The finite-window paths start at iterates 2 and 3, so the unrestricted
  initial tangential coordinate does not need to be $O(\epsilon)$. On a
  normal-coordinate compact set, the Euler estimate and fibre estimate are
  uniform in the initial tangential coordinate. Mesh interpolation adds a
  vanishing error; tightness of $(X_0,Y_0/\epsilon)$ then transfers the
  compact-uniform statement to joint path-space convergence.
- The sub-noise entrance proof now explicitly takes the first even index
  $q_\epsilon\geq m_\epsilon^-$ and uses even-magnitude monotonicity plus
  the odd factor $|1-z|\geq1-\epsilon R$. This proves that *all* earlier
  steps, not merely the step $m_\epsilon^-$, remain above the target.
- In the scalar sharpness example the integer roots stay uniformly
  separated; what fails is uniform coercivity and the exterior gap. The
  concluding sentence and fixed-compact numerator argument were corrected
  to reflect that distinction.

No contradiction to the stated QTDS theorems was found in this targeted
pass. That is a limited internal result, not a proof certificate or a
replacement for an external reader's line-by-line verification.
